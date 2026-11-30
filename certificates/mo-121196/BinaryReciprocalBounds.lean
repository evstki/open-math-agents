import Mathlib

/-!
Bounds for MathOverflow 121196, on the joint density of a binary power series and its inverse.
The upstream definitions of partialDensity and delta are by @mradon1337.
@tannerbahora independently obtained the finite-period odd-recurrence obstruction.
This file proves a universal prefix deficit and a limsup obstruction for all powers of
primitive denominators, with arbitrary polynomial numerator.
Source: https://mathoverflow.net/questions/121196
-/


namespace OMA.S_mo_121196


/-- The partial density `(∑_{j < n} (α_j + β_j)) / (2n)` of ones in `A` and `A⁻¹`. -/
noncomputable def partialDensity (A : PowerSeries (ZMod 2)) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n,
      (((PowerSeries.coeff j A).val : ℝ) + ((PowerSeries.coeff j A⁻¹).val : ℝ))) / (2 * n)

/-- `δ(A)`: the upper density of ones in `A` and `A⁻¹` together. -/
noncomputable def delta (A : PowerSeries (ZMod 2)) : ℝ :=
  Filter.limsup (partialDensity A) Filter.atTop


end OMA.S_mo_121196


open Filter Topology Finset PowerSeries
noncomputable section
namespace BinaryTapBound

def mean (a b : ℕ → ℝ) (n : ℕ) : ℝ := (∑ j ∈ range n, (a j+b j))/(2*n)

lemma shift_sum (f : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) (s n : ℕ) :
    ∑ j ∈ range n, f (s+j) ≤ (∑ j ∈ range n, f j) + s := by
  calc
    _ ≤ (∑ j ∈ range s, f j) + ∑ j ∈ range n, f (s+j) :=
      le_add_of_nonneg_left (sum_nonneg fun j _ => h₀ j)
    _ = ∑ j ∈ range (s+n), f j := (sum_range_add ..).symm
    _ = (∑ j ∈ range n, f j) + ∑ j ∈ range s, f (n+j) := by rw [Nat.add_comm s n,sum_range_add]
    _ ≤ _ := by gcongr; exact (sum_le_sum (fun j (_ : j ∈ range s) => h₁ (n+j))).trans_eq (by simp)

theorem tap_bound (T : Finset ℕ) (ht : T.Nonempty) (s : ℕ → ℕ)
    (a b : ℕ → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (hole : ∀ j, ∃ i ∈ T, a (s i+j) = 0) :
    limsup (mean a b) atTop ≤ 1 - 1/(2*T.card) := by
  let C : ℝ := ∑ i ∈ T, (s i : ℝ)
  let w : ℝ := T.card
  have hw : 0 < w := by dsimp [w]; exact_mod_cast Finset.card_pos.mpr ht
  have sumhole (j : ℕ) : (1:ℝ) ≤ ∑ i ∈ T, (1-a (s i+j)) := by
    obtain ⟨i,hi,hz⟩ := hole j
    simpa only [hz,sub_zero] using (single_le_sum (f := fun i => 1-a (s i+j))
      (fun i _ => sub_nonneg.mpr (ha _).2) hi)
  have deficit (n : ℕ) : (n:ℝ) ≤ w * ((n:ℝ) - ∑ j ∈ range n, a j) + C := by
    calc
      (n:ℝ) = ∑ _ ∈ range n, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ range n, ∑ i ∈ T, (1-a (s i+j)) := sum_le_sum (fun j _ => sumhole j)
      _ = ∑ i ∈ T, ∑ j ∈ range n, (1-a (s i+j)) := sum_comm
      _ ≤ ∑ i ∈ T, ((∑ j ∈ range n, (1-a j))+(s i:ℝ)) := sum_le_sum fun i _ =>
        shift_sum (fun j => 1-a j) (fun j => by linarith [(ha j).2])
          (fun j => by linarith [(ha j).1]) _ _
      _ = _ := by simp [w,C,sum_add_distrib,sum_sub_distrib,mul_sub]
  let F (n : ℕ) : ℝ := (1 - 1/(2*w)) + (C/(2*w))/n
  have hF : Tendsto F atTop (𝓝 (1 - 1/(2*w))) := by
    simpa [F] using (tendsto_const_nhds (x := 1 - 1/(2*w))).add (tendsto_const_div_atTop_nhds_zero_nat (C/(2*w)))
  have hle : mean a b ≤ᶠ[atTop] F := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hsum : (∑ j ∈ range n, b j) ≤ (n:ℝ) :=
      (sum_le_sum fun j (_ : j ∈ range n) => (hb j).2).trans_eq (by simp)
    have h := deficit n
    unfold F mean
    rw [sum_add_distrib]
    field_simp [hw.ne',hn'.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsum hw.le]
  have h0 (n : ℕ) : 0 ≤ mean a b n := div_nonneg
    (sum_nonneg fun j _ => add_nonneg (ha j).1 (hb j).1) (by positivity)
  exact (limsup_le_limsup hle (isCoboundedUnder_le_of_le _ h0) hF.isBoundedUnder_le).trans_eq hF.limsup_eq

abbrev Series := PowerSeries (ZMod 2)
def digit (a : Series) (j : ℕ) : ℝ := ((coeff j a).val : ℝ)
lemma digit_mem (a : Series) (j : ℕ) : digit a j ∈ Set.Icc 0 1 := by
  have h := ZMod.val_lt (coeff j a)
  have : (coeff j a).val ≤ 1 := by omega
  exact ⟨by unfold digit; positivity, by unfold digit; exact_mod_cast this⟩

theorem annihilator (a : Series) (T : Finset ℕ) (odd : Odd T.card)
    (K : ℕ) (vanish : ∀ n ≥ K, coeff n ((∑ t ∈ T, X^t : Series) * a) = 0) :
    limsup (mean (digit a) (digit a⁻¹)) atTop ≤ 1 - 1/(2*T.card) := by
  classical
  let M := T.sup id
  apply tap_bound T (by by_contra! h; simp [h] at odd) (fun t => K+(M-t))
    _ _ (digit_mem _) (digit_mem _)
  intro n
  by_contra! H
  have hall (t : ℕ) (ht : t ∈ T) : coeff (K+(M-t)+n) a = 1 := by
    have hn : coeff (K+(M-t)+n) a ≠ 0 := by
      intro hzero
      exact H t ht (by simp [digit,hzero])
    generalize he : coeff (K+(M-t)+n) a = z at hn ⊢
    fin_cases z
    · exact (hn rfl).elim
    · rfl
  have hterms (t : ℕ) (ht : t ∈ T) : coeff (K+M+n) (X^t*a) = 1 := by
    have hle : t ≤ M := Finset.le_sup (f := id) ht
    convert hall t ht using 1
    rw [show K+M+n = (K+(M-t)+n)+t by omega, coeff_X_pow_mul]
  have hv := vanish (K+M+n) (by omega)
  rw [sum_mul,map_sum,sum_congr rfl hterms] at hv
  have hcard : (T.card : ZMod 2) = 0 := by simpa using hv
  have hd : 2 ∣ T.card := (ZMod.natCast_eq_zero_iff ..).mp hcard
  obtain ⟨k,hk⟩ := odd
  omega

abbrev Poly := Polynomial (ZMod 2)

def taps (T : Finset ℕ) : Poly := ∑ t ∈ T, Polynomial.X^t

lemma coe_taps (T : Finset ℕ) : (taps T : Series) = ∑ t ∈ T, X^t := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [taps]
  | insert i T hi ih =>
    simp only [taps, sum_insert hi, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X] at ih ⊢
    rw [ih]

theorem rational_tap_bound (a : Series) (P Q : Poly) (h : (Q:Series)*a = P)
    (T : Finset ℕ) (odd : Odd T.card) (hd : Q ∣ taps T) :
    limsup (mean (digit a) (digit a⁻¹)) atTop ≤ 1 - 1/(2*T.card) := by
  obtain ⟨R,hR⟩ := hd
  apply annihilator a T odd ((R*P).natDegree+1)
  intro n hn
  rw [← coe_taps, hR,Polynomial.coe_mul,mul_comm (Q:Series),mul_assoc,h,← Polynomial.coe_mul,
    Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma three_bound (a : Series) (P Q : Poly) (h : (Q:Series)*a = P)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : u ≠ v)
    (hd : Q ∣ (1+Polynomial.X^u+Polynomial.X^v)) :
    limsup (mean (digit a) (digit a⁻¹)) atTop ≤ 5/6 := by
  let T : Finset ℕ := {0,u,v}
  have hcard : T.card = 3 := by simp [T, Ne.symm hu.ne',Ne.symm hv.ne',hn]
  have htaps : taps T = 1+Polynomial.X^u+Polynomial.X^v := by
    simp [T,taps,Ne.symm hu.ne',Ne.symm hv.ne',hn,add_assoc]
  have ht := rational_tap_bound a P Q h T (by rw [hcard]; decide) (htaps.symm ▸ hd)
  rw [hcard] at ht
  norm_num at ht ⊢
  linarith

lemma primitive_divides (Q : Poly) (hn : AdjoinRoot.root Q ≠ 1) (hz : AdjoinRoot.root Q ≠ 0)
    (gen : ∀ z : AdjoinRoot Q, z ≠ 0 → ∃ k : ℕ, AdjoinRoot.root Q ^ k = z) :
    ∃ k : ℕ, 1 < k ∧ Q ∣ (1+Polynomial.X+Polynomial.X^k) := by
  let : Nontrivial (AdjoinRoot Q) := ⟨⟨_,_,hz⟩⟩
  let : CharP (AdjoinRoot Q) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot Q)).injective 2
  let r := AdjoinRoot.root Q
  have hsum : 1+r ≠ 0 := by
    intro he
    apply hn
    change r = 1
    exact (CharTwo.add_eq_zero.mp he).symm
  obtain ⟨k,hk⟩ := gen (1+r) hsum
  have hk' : 1 < k := by
    by_contra! h
    interval_cases k
    · simp [r] at hk
      exact hz hk
    · simp [r] at hk
  refine ⟨k,hk',AdjoinRoot.mk_eq_zero.mp ?_⟩
  simp only [map_add,map_one,map_pow,AdjoinRoot.mk_X]
  change (1+r) + r^k = 0
  rw [hk]
  exact CharTwo.add_self_eq_zero _

theorem primitive_power_bound (a : Series) (P Q : Poly) (e : ℕ)
    (h : ((Q^e:Poly):Series)*a = P) (hn : AdjoinRoot.root Q ≠ 1) (hz : AdjoinRoot.root Q ≠ 0)
    (gen : ∀ z : AdjoinRoot Q, z ≠ 0 → ∃ k : ℕ, AdjoinRoot.root Q^k=z) :
    limsup (mean (digit a) (digit a⁻¹)) atTop ≤ 5/6 := by
  obtain ⟨k,hk,hd⟩ := primitive_divides Q hn hz gen
  have hp : 0 < 2^e := by positivity
  have hkk : 2^e < k*(2^e) := by simpa using Nat.mul_lt_mul_of_pos_right hk hp
  apply three_bound a P (Q^e) h hp (by omega : 0 < k*(2^e)) hkk.ne
  have hle : e ≤ 2^e := by have := Nat.lt_two_pow_self (n := e); omega
  have hv := (pow_dvd_pow Q hle).trans (pow_dvd_pow_of_dvd hd (2^e))
  simpa only [add_pow_char_pow,one_pow,← pow_mul] using hv

end BinaryTapBound

open PowerSeries Finset
noncomputable section
namespace BinaryMissingSums
abbrev S := PowerSeries (ZMod 2)
local instance : CharP S 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2

def allBits : S := mk 1
def holes (A : S) := allBits + A

lemma bit_of_ne_one (z : ZMod 2) (h : z ≠ 1) : z = 0 := by
  fin_cases z
  · rfl
  · exact (h rfl).elim

lemma witness (A : S) {n : ℕ} (hn : coeff n (holes A) ≠ 0) : coeff n A = 0 := by
  apply bit_of_ne_one
  intro ho
  apply hn
  simp [holes,allBits,ho,CharTwo.add_self_eq_zero]

lemma identity (A B : S) (hab : A*B=1) :
    allBits = 1+X+holes A+holes B+holes A*holes B+(holes A*holes B)*X := by
  have hg : allBits * (1+X) = 1 := by
    simpa [allBits,CharTwo.sub_eq_add] using mk_one_mul_one_sub_eq_one (ZMod 2)
  have hs : allBits*allBits*(1+X)=allBits := by rw [mul_assoc,hg,mul_one]
  have hsum : holes A+holes B=A+B := by
    unfold holes
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  have hprod : holes A*holes B = allBits*allBits+allBits*(A+B)+1 := by
    unfold holes
    rw [← hab]
    ring
  have hcross : allBits*(A+B)*(1+X) = A+B := by
    rw [mul_right_comm,hg,one_mul]
  symm
  calc
    _ = (1+X)+(A+B)+(holes A*holes B)*(1+X) := by rw [← hsum]; ring
    _ = (1+X)+(A+B)+(allBits+(A+B)+(1+X)) := by rw [hprod,add_mul,add_mul,hs,hcross,one_mul]
    _ = allBits := by
      rw [show (1+X)+(A+B)+(allBits+(A+B)+(1+X)) =
        allBits + ((1+X)+(1+X)) + ((A+B)+(A+B)) by abel]
      simp [CharTwo.add_self_eq_zero]

lemma product_witness {E F : S} {n : ℕ} (h : coeff n (holes E * holes F) ≠ 0) :
    ∃ i j, i+j=n ∧ coeff i E=0 ∧ coeff j F=0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩,hp,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,mem_antidiagonal.mp hp,witness E (left_ne_zero_of_mul hv),witness F (right_ne_zero_of_mul hv)⟩

theorem missing_sum (A B : S) (hab : A*B=1) {n : ℕ} (hn : 2 ≤ n) :
    coeff n A=0 ∨ coeff n B=0 ∨
      ∃ i j, (i+j=n ∨ i+j+1=n) ∧ coeff i A=0 ∧ coeff j B=0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := congrArg (coeff (m+1)) (identity A B hab)
  simp only [map_add,coeff_one,coeff_X,coeff_succ_mul_X,
    if_neg (show m+1≠0 by omega),if_neg (show m+1≠1 by omega),zero_add] at h
  by_cases hA : coeff (m+1) (holes A) ≠ 0
  · exact Or.inl (witness A hA)
  by_cases hB : coeff (m+1) (holes B) ≠ 0
  · exact Or.inr (Or.inl (witness B hB))
  by_cases hAB : coeff (m+1) (holes A*holes B) ≠ 0
  · obtain ⟨i,j,he,hi,hj⟩ := product_witness hAB
    exact Or.inr (Or.inr ⟨i,j,Or.inl he,hi,hj⟩)
  have hp : coeff m (holes A*holes B) ≠ 0 := by
    intro he
    simp [allBits,not_ne_iff.mp hA,not_ne_iff.mp hB,not_ne_iff.mp hAB,he] at h
  obtain ⟨i,j,he,hi,hj⟩ := product_witness hp
  exact Or.inr (Or.inr ⟨i,j,Or.inr (by omega),hi,hj⟩)

def missing (A : S) (n : ℕ) := (range n).filter fun i => coeff i A = 0

theorem count (A B : S) (hab : A*B=1) (n : ℕ) :
    n ≤ 2 + (missing A n).card + (missing B n).card + 2*(missing A n).card*(missing B n).card := by
  classical
  let E := missing A n
  let F := missing B n
  let L := E ×ˢ F
  let U := L.image (fun p => p.1+p.2)
  let V := L.image (fun p => p.1+p.2+1)
  have sub : range n ⊆ ((((range 2 ∪ E) ∪ F) ∪ U) ∪ V) := by
    intro k hk
    have hkn := mem_range.mp hk
    simp only [mem_union]
    by_cases hs : k < 2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_range.mpr hs))))
    obtain ha|hb|⟨i,j,he,hi,hj⟩ := missing_sum A B hab (by omega : 2 ≤ k)
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hk,ha⟩))))
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hk,hb⟩)))
    · have hp : (i,j) ∈ L := mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩⟩
      rcases he with he|he
      · exact Or.inl (Or.inr (mem_image.mpr ⟨(i,j),hp,he⟩))
      · exact Or.inr (mem_image.mpr ⟨(i,j),hp,he⟩)
  have hc := card_le_card sub
  have h₁ := card_union_le (range 2) E
  have h₂ := card_union_le (range 2 ∪ E) F
  have h₃ := card_union_le (range 2 ∪ E ∪ F) U
  have h₄ := card_union_le (range 2 ∪ E ∪ F ∪ U) V
  have hu : U.card ≤ E.card*F.card := card_image_le.trans_eq (card_product _ _)
  have hv : V.card ≤ E.card*F.card := card_image_le.trans_eq (card_product _ _)
  simp only [card_range] at hc h₁
  change n ≤ 2+E.card+F.card+2*E.card*F.card
  rw [mul_assoc]
  omega

theorem reciprocal_count (A : S) (h : constantCoeff A=1) (n : ℕ) :
    n ≤ 2 + (missing A n).card + (missing A⁻¹ n).card +
      2*(missing A n).card*(missing A⁻¹ n).card :=
  count A A⁻¹ (PowerSeries.mul_inv_cancel A (by simp [h])) n

theorem total_missing_lower (A : S) (h : constantCoeff A=1) (n : ℕ) :
    Real.sqrt (2*(n:ℝ)-3)-1 ≤ (missing A n).card + (missing A⁻¹ n).card := by
  let e : ℝ := (missing A n).card
  let f : ℝ := (missing A⁻¹ n).card
  have hc : (n:ℝ) ≤ 2+e+f+2*e*f := by dsimp [e,f]; exact_mod_cast reciprocal_count A h n
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hf : 0 ≤ f := Nat.cast_nonneg _
  change Real.sqrt (2*(n:ℝ)-3)-1 ≤ e+f
  apply sub_le_iff_le_add.mpr
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by linarith, by nlinarith [sq_nonneg (e-f)]⟩

end BinaryMissingSums


open Filter Finset PowerSeries OMA.S_mo_121196
namespace BinaryDensityConnection
open BinaryMissingSums
lemma digits_and_missing (A : S) (n : ℕ) :
    (∑ i ∈ range n, (coeff i A).val)+(missing A n).card=n := by
  induction n with
  | zero => simp [missing]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hc : coeff n A=0
    · simp [missing,range_add_one,hc,Finset.filter_insert] at ih ⊢
      omega
    · have ho : coeff n A = 1 := by
        by_contra! he
        exact hc (bit_of_ne_one _ he)
      simp [missing,range_add_one,ZMod.val_one,ho,Finset.filter_insert] at ih ⊢
      omega

theorem exact_deficit (A : S) (n : ℕ) (hn : 0<n) :
    1-partialDensity A n = ((missing A n).card+(missing A⁻¹ n).card : ℝ)/(2*n) := by
  have h (B : S) : (∑ i ∈ range n, ((coeff i B).val:ℝ)) + (missing B n).card = n := by
    exact_mod_cast digits_and_missing B n
  unfold partialDensity
  rw [sum_add_distrib]
  field_simp
  linarith [h A,h A⁻¹]

theorem prefix_bound (A : S) (h : constantCoeff A = 1) (n : ℕ) (hn : 0 < n) :
    partialDensity A n ≤ 1-(Real.sqrt (2*n-3)-1)/(2*n) := by
  have hdef := exact_deficit A n hn
  have hle := div_le_div_of_nonneg_right (total_missing_lower A h n) (show 0 ≤ 2*(n:ℝ) by positivity)
  linarith

theorem primitive_power_delta (A : S) (P Q : BinaryTapBound.Poly) (e : ℕ)
    (h : ((Q^e:BinaryTapBound.Poly):S)*A = P) (hn : AdjoinRoot.root Q ≠ 1)
    (hz : AdjoinRoot.root Q ≠ 0)
    (gen : ∀ z : AdjoinRoot Q, z ≠ 0 → ∃ k : ℕ, AdjoinRoot.root Q^k=z) : delta A ≤ 5/6 :=
  BinaryTapBound.primitive_power_bound A P Q e h hn hz gen

end BinaryDensityConnection

#print axioms BinaryDensityConnection.prefix_bound
#print axioms BinaryDensityConnection.primitive_power_delta
