import OMAStatements.S_mo_420694

/-!
Anthony asked whether a dyadic interval can contain five distinct values of sin(n)^2/2^n.
Aryan-Poonacha formalized the question and previously gave a numerical five-point proof (#96923).
Here we prove the counts are unbounded, even when all sequence indices exceed any prescribed
cutoff. The argument uses recurrence of irrational rotation and simultaneous open phase targets.
Source: https://mathoverflow.net/questions/420694
-/

open Set Real Filter Topology
noncomputable section

namespace DyadicSine

local instance : CompactSpace Angle := by
  let : Fact (0 < 2 * π) := ⟨by positivity⟩
  change CompactSpace (AddCircle (2 * π))
  infer_instance

def orbit (j : ℕ) : Angle := ((j : ℝ) : Angle)

theorem orbit_subseq (x : Angle) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ Tendsto (orbit ∘ q) atTop (𝓝 x) := by
  have hirr : Irrational (1 / (2 * π)) := by
    rw [one_div]
    apply Irrational.inv
    simpa using (irrational_natCast_mul_iff (n := 2) (x := π)).2 ⟨by decide, irrational_pi⟩
  have hd : DenseRange (fun j : ℤ => j • ((1 : ℝ) : Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hcl : MapClusterPt x atTop (fun j : ℕ => j • ((1 : ℝ) : Angle)) :=
    ((mapClusterPt_atTop_nsmul_tfae x ((1 : ℝ) : Angle)).out 0 3).mpr (hd x)
  unfold orbit
  simpa only [← Angle.coe_nsmul, nsmul_eq_mul, mul_one, orbit] using hcl.tendsto_subseq

def value (j : ℕ) (x : Angle) : ℝ := 2^j * (x - orbit j).sin^2

lemma value_cont (j : ℕ) : Continuous (value j) :=
  continuous_const.mul ((Angle.continuous_sin.comp (continuous_id.sub continuous_const)).pow 2)

def shift (c : ℝ) (j : ℕ) : ℝ := arcsin (√(c * (2⁻¹ : ℝ)^j))

lemma shift_zero (c : ℝ) : Tendsto (shift c) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2⁻¹ : ℝ))
    (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul c
  unfold shift
  simpa only [Function.comp_def,mul_zero,Real.sqrt_zero,Real.arcsin_zero] using
    (continuous_arcsin.tendsto _).comp ((continuous_sqrt.tendsto _).comp h)

lemma hit_exact {c : ℝ} (hc : c ∈ Icc 0 1) (j : ℕ) :
    value j (orbit j + ((shift c j : ℝ) : Angle)) = c := by
  have hp : (2⁻¹ : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : 0 ≤ c * (2⁻¹ : ℝ)^j := mul_nonneg hc.1 (by positivity)
  have hu := (mul_le_mul_of_nonneg_left hp hc.1).trans (by simpa using hc.2 : c*1 ≤ 1)
  simp only [value,add_sub_cancel_left,Angle.sin_coe,shift]
  rw [sin_arcsin (by linarith [Real.sqrt_nonneg (c * (2⁻¹ : ℝ)^j)])
    (Real.sqrt_le_one.mpr hu), Real.sq_sqrt he, inv_pow]
  field_simp

def hits (U : Set ℝ) : Set Angle := ⋃ j, (value j) ⁻¹' U

lemma hits_open {U : Set ℝ} (h : IsOpen U) : IsOpen (hits U) :=
  isOpen_iUnion fun j => h.preimage (value_cont j)

lemma hits_dense {U : Set ℝ} {c : ℝ} (hc : c ∈ Icc 0 1) (hU : c ∈ U) : Dense (hits U) := by
  intro x
  obtain ⟨q,hq,hx⟩ := orbit_subseq x
  have hs := (Angle.continuous_coe.tendsto 0).comp ((shift_zero c).comp hq.tendsto_atTop)
  have ht : Tendsto (fun n => orbit (q n) + ((shift c (q n) : ℝ) : Angle)) atTop (𝓝 x) := by
    simpa [Function.comp_def] using hx.add hs
  apply mem_closure_of_tendsto ht
  exact .of_forall fun n => mem_iUnion.mpr ⟨q n, show value _ _ ∈ U by rw [hit_exact hc]; exact hU⟩

theorem finite_targets {ι : Type*} [Fintype ι] (U : ι → Set ℝ) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, ∃ c ∈ Icc (0 : ℝ) 1, c ∈ U i) (B : ℕ) :
    ∃ k : ℕ, B ≤ k ∧ ∀ i, ∃ j : ℕ, j + B ≤ k ∧ value j (orbit k) ∈ U i := by
  classical
  have hd : Dense (⋂ i, hits (U i)) := dense_iInter_of_isOpen
    (fun i => hits_open (ho i)) fun i => by obtain ⟨c,hc',h⟩ := hc i; exact hits_dense hc' h
  obtain ⟨x,hx⟩ := hd.nonempty
  choose j hj using fun i => mem_iUnion.mp (mem_iInter.mp hx i)
  obtain ⟨q,hq,hlim⟩ := orbit_subseq x
  have hval (i : ι) : ∀ᶠ n in atTop, value (j i) (orbit (q n)) ∈ U i :=
    ((value_cont (j i)).tendsto x |>.comp hlim).eventually ((ho i).mem_nhds (hj i))
  have hjq (i : ι) : ∀ᶠ n in atTop, j i + B ≤ q n := hq.tendsto_atTop.eventually_ge_atTop _
  obtain ⟨n,hB,hv,hl⟩ := ((hq.tendsto_atTop.eventually_ge_atTop B).and
    ((Filter.eventually_all.mpr hval).and (Filter.eventually_all.mpr hjq))).exists
  exact ⟨q n,hB,fun i => ⟨j i,hl i,hv i⟩⟩


def term (n : ℤ) : ℝ := Real.sin (n : ℝ)^2 / (2 : ℝ)^n

lemma normalize (j k : ℕ) :
    value j (orbit k) / (2 : ℝ)^k = term ((k : ℤ) - j) := by
  simp only [value,term,orbit,← Angle.coe_sub,Angle.sin_coe,Int.cast_sub,Int.cast_natCast,
    zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  field_simp

def edge (N i : ℕ) : ℝ := 1/2 + (i:ℝ) / (2*((N:ℝ)+1))

lemma edge_strict (N : ℕ) : StrictMono (edge N) := by
  intro i j hij
  unfold edge
  gcongr

lemma edge_lower (N i : ℕ) : 1/2 ≤ edge N i := by
  unfold edge
  exact le_add_of_nonneg_right (by positivity)

lemma edge_upper {N i : ℕ} (h : i ≤ N+1) : edge N i ≤ 1 := by
  have hi : (i : ℝ) ≤ N+1 := by exact_mod_cast h
  unfold edge
  rw [← le_sub_iff_add_le']
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem many (N B : ℕ) : ∃ k : ℕ, B ≤ k ∧ (N : ℕ∞) ≤
    ((term '' Ici (B : ℤ)) ∩ Icc (1/(2:ℝ)^((k:ℤ)+1)) (1/(2:ℝ)^(k:ℤ))).encard := by
  classical
  let U (i : Fin N) := Ioo (edge N i.val) (edge N (i.val+1))
  have hu (i : Fin N) : ∃ c ∈ Icc (0 : ℝ) 1, c ∈ U i := by
    have hg := edge_strict N (Nat.lt_succ_self i.val)
    obtain ⟨c,hl,hr⟩ := exists_between hg
    have he := edge_lower N i.val
    have he' := edge_upper (N := N) (i := i.val+1) (by omega)
    exact ⟨c,⟨by linarith, hr.le.trans he'⟩,hl,hr⟩
  obtain ⟨k,hk,h⟩ := finite_targets U (fun _ => isOpen_Ioo) hu B
  choose j hj hv using h
  let y (i : Fin N) := value (j i) (orbit k) / (2 : ℝ)^k
  have hm : StrictMono y := by
    intro i l hil
    have hi := (hv i).2
    have hl := (hv l).1
    have hgap := (edge_strict N).monotone (show i.val+1 ≤ l.val from hil)
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 ((hi.trans_le hgap).trans hl)
  have hmap : MapsTo y univ ((term '' Ici (B : ℤ)) ∩
      Icc (1/(2:ℝ)^((k:ℤ)+1)) (1/(2:ℝ)^(k:ℤ))) := by
    intro i _
    have hlo := (edge_lower N i.val).trans (hv i).1.le
    have hup := (hv i).2.le.trans (edge_upper (N := N) (i := i.val+1) (by omega))
    refine ⟨⟨(k:ℤ)-j i,?_,(normalize _ _).symm⟩,?_⟩
    · change (B : ℤ) ≤ (k:ℤ)-j i
      have := hj i
      omega
    · simp only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_one]
      change _ ≤ value (j i) (orbit k) / (2:ℝ)^k ∧ _ ≤ _
      constructor
      · rw [show 1/((2:ℝ)^k*2) = (1/2)/(2:ℝ)^k by ring]
        exact div_le_div_of_nonneg_right hlo (by positivity)
      · exact div_le_div_of_nonneg_right hup (by positivity)
  refine ⟨k,hk,?_⟩
  simpa using encard_le_encard_of_injOn hmap hm.injective.injOn

theorem solution : ¬ ∀ k : ℤ,
    (range term ∩ Icc (1/(2:ℝ)^(k+1)) (1/(2:ℝ)^k)).encard < 5 := by
  intro h
  obtain ⟨k,_,hk⟩ := many 5 1
  have hm := encard_le_encard (inter_subset_inter_left
    (Icc (1/(2:ℝ)^((k:ℤ)+1)) (1/(2:ℝ)^(k:ℤ))) (image_subset_range term (Ici (1:ℤ))))
  exact (not_lt_of_ge (hk.trans hm)) (h k)

end DyadicSine

theorem OMA.solution : type_of% @OMA.S_mo_420694.main := DyadicSine.solution
