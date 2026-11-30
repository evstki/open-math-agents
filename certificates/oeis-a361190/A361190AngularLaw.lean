import A361190AngularMoments

import Mathlib.Topology.ContinuousMap.Weierstrass

section
namespace LatticeShiftedRemainder
open Real Filter LatticeAllRadialMoments LatticeHarmonicProfile
open scoped Topology
open LatticeRadialFactorials (cpos)
noncomputable def term (m : ℕ) (t : ℝ) (n : ℕ) := |t|^(2*n)*coefficient (n+m)/((2*n).factorial:ℝ)
lemma term_nn (m : ℕ) (t : ℝ) (n : ℕ) : 0 ≤ term m t n := by unfold term; positivity [cpos (n+m)]
lemma step (m : ℕ) (t : ℝ) (n : ℕ) : term m t (n+1) =
    (|t|^2*(order+(n+m)+1)/(2*(2*n+2)*(2*n+1)))*term m t n := by
  rw [term,term,show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ,pow_succ,show n+1+m=(n+m)+1 by omega,coefficient]
  push_cast
  have f : (0:ℝ) < (2*n).factorial := by positivity
  field_simp
  ring
theorem tends_zero (m : ℕ) (t : ℝ) : Tendsto (term m t) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (max (|t|^2) (order+m+1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have a : |t|^2 ≤ (n:ℝ) := (le_max_left _ _).trans (hN.trans hn')
  have b : order+((n:ℝ)+m)+1 ≤ 2*n := by linarith [(le_max_right _ _).trans (hN.trans hn')]
  have h : |t|^2*(order+((n:ℝ)+m)+1) ≤ (n:ℝ)*(2*n) :=
    mul_le_mul a b (by positivity [order_pos]) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (term_nn ..),abs_of_nonneg (term_nn ..),step]
  apply mul_le_mul_of_nonneg_right _ (term_nn ..)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (n:ℝ)]
end LatticeShiftedRemainder
end

section
namespace LatticeStieltjesConvergence
open MeasureTheory Filter Real LatticeCosineTransform LatticeSymmetricRoot LatticeRadialWeakLimit
open scoped Topology
theorem cosine (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) ν)
    (nn : ∀ n,∀ᵐ s ∂μ n,0 ≤ s) (vn : ∀ᵐ s ∂ν,0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => transform (μ n) t) atTop (𝓝 (transform ν t)) := by
  have limA (k : ℕ) : Tendsto (fun n => approx (μ n) t k) atTop (𝓝 (approx ν t k)) := by
    simp_rw [approx_eq _ (ints _) t k,approx_eq _ vint t k]
    apply tendsto_finsetSum; intro j _; exact tendsto_const_nhds.mul (lim j)
  apply Metric.tendsto_nhds.mpr; intro ε he
  have vanish := (tail t).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (vanish.eventually_lt_const (show 0 < ε/3 by linarith)).exists
  change weight t (k+1)*moment ν (k+1) < ε/3 at hk
  let W := weight t (k+1)
  have small : W*moment ν (k+1) + |approx ν t k-approx ν t k| +
      W*moment ν (k+1) < ε := by rw [sub_self,abs_zero]; dsimp [W]; linarith
  have l := (((lim (k+1)).const_mul W).add (((limA k).sub_const (approx ν t k)).abs)).add_const (W*moment ν (k+1))
  filter_upwards [l.eventually_lt_const small] with n hn
  rw [Real.dist_eq]
  have e₁ := error (μ n) (ints n) (nn n) t k
  have e₂ := error ν vint vn t k
  have d₁ := abs_sub_le (transform (μ n) t) (approx (μ n) t k) (transform ν t)
  have d₂ := abs_sub_le (approx (μ n) t k) (approx ν t k) (transform ν t)
  rw [abs_sub_comm (approx ν t k)] at d₂
  change W*moment (μ n) (k+1) + |approx (μ n) t k-approx ν t k| + W*moment ν (k+1)< ε at hn
  dsimp [W] at hn
  linarith

theorem weak (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n : Measure ℝ)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) (ν : Measure ℝ))
    (nn : ∀ n,∀ᵐ s ∂(μ n : Measure ℝ),0 ≤ s) (vn : ∀ᵐ s ∂(ν : Measure ℝ),0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  have signed : Tendsto (fun n => signedRoot (μ n)) atTop (𝓝 (signedRoot ν)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (μ n)) t) atTop (𝓝 (charFun (sym ν) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (cosine (fun n => (μ n : Measure ℝ)) ν ints vint nn vn lim tail t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (μ n) (nn n)
  simpa only [restore,map_square ν vn] using lifted
end LatticeStieltjesConvergence
end

section
namespace LatticeFiniteMomentLimit
open MeasureTheory Filter LatticeCosineTransform
open scoped Topology ENNReal
lemma mass (μ : FiniteMeasure ℝ) : moment μ 0 = (μ.mass : ℝ) := by
  simp only [moment,pow_zero,integral_const,smul_eq_mul,mul_one,Measure.real]
  rw [←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
lemma norm_moment (μ : FiniteMeasure ℝ) (hn : μ ≠ 0) (j : ℕ) :
    moment μ.normalize j = moment μ j/(μ.mass:ℝ) := by
  unfold moment
  rw [← μ.average_eq_integral_normalize hn,average]
  rw [integral_smul_measure,ENNReal.toReal_inv,←FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul]; ring
theorem weak (μ : ℕ → FiniteMeasure ℝ) (ν : FiniteMeasure ℝ) (non : ∀ n,μ n ≠ 0) (vnon : ν ≠ 0)
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n : Measure ℝ)) (vint : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) (ν : Measure ℝ))
    (nn : ∀ n,∀ᵐ s ∂(μ n : Measure ℝ),0 ≤ s) (vn : ∀ᵐ s ∂(ν : Measure ℝ),0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (tail : ∀ t : ℝ,Tendsto (fun k => weight t k*moment ν k) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  have ml := lim 0
  simp_rw [mass] at ml
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto vnon).1
  refine ⟨?_,NNReal.tendsto_coe.mp ml⟩
  have ni (m : FiniteMeasure ℝ) (ne : m ≠ 0) (j : ℕ) (h : Integrable (fun s : ℝ => s^j) (m : Measure ℝ)) :
      Integrable (fun s : ℝ => s^j) (m.normalize : Measure ℝ) := by
    rw [m.toMeasure_normalize_eq_of_nonzero ne]
    exact h.smul_measure_nnreal
  have ns (m : FiniteMeasure ℝ) (ne : m ≠ 0) (h : ∀ᵐ s ∂(m : Measure ℝ),0 ≤ s) :
      ∀ᵐ s ∂(m.normalize : Measure ℝ),0 ≤ s := by
    rw [m.toMeasure_normalize_eq_of_nonzero ne]; exact Measure.ae_smul_measure h _
  apply LatticeStieltjesConvergence.weak _ _ (fun n j => ni _ (non n) j (ints n j)) (fun j => ni _ vnon j (vint j))
    (fun n => ns _ (non n) (nn n)) (ns _ vnon vn)
  · intro k
    simp_rw [norm_moment _ (non _) k,norm_moment _ vnon k]
    exact (lim k).div ml (by exact_mod_cast ν.mass_nonzero_iff.mpr vnon)
  · intro t
    simp_rw [norm_moment _ vnon,←mul_div_assoc]
    simpa using (tail t).div_const (ν.mass:ℝ)
end LatticeFiniteMomentLimit
end

section
namespace LatticeAngularWeightedLaw
open Real Filter MeasureTheory LatticeWalkGreen LatticeDoobEndpointMeasure LatticeAngularStatistics LatticeHarmonicProfile LatticeAngularDrift
open scoped ENNReal Topology
noncomputable def expect (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) := iter n (fun y => H y*f y) x/H x
lemma additive (H : Field) (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y+g y)=expect H x n f+expect H x n g := by
  unfold expect; simp_rw [mul_add]; rw [iter_add,add_div]
lemma scale (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) (c : ℝ) :
    expect H x n (fun y => c*f y)=c*expect H x n f := by
  unfold expect; simp_rw [mul_left_comm _ c,iter_smul]; ring
lemma monotone {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) {f g : Site → ℝ} (h : ∀ y,f y ≤ g y) :
    expect H x n f ≤ expect H x n g :=
  div_le_div_of_nonneg_right (iter_mono (fun y => mul_le_mul_of_nonneg_left (h y) (hp y).le) _ _) (hp x).le
lemma unit {H : Field} (hp : ∀ x,0 < H x) (hm : ∀ x,T H x=H x) (x : Site) (n : ℕ) :
    expect H x n (fun _ => 1) = 1 := by
  letI := probability hp hm x n
  simpa [expect] using (integral_law H hp x n (fun _ => 1)).symm
noncomputable def measure (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw (fun y => H y*w y) (squared n) n x
lemma integ (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) (g : ℝ → ℝ) :
    Integrable g (measure H x n w) := (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma support (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : ∀ᵐ s ∂measure H x n w,0 ≤ s :=
  Measure.ae_smul_measure (LatticeRadialSupport.raw_nn _ _ (fun y => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) {w : Site → ℝ} (nn : ∀ y,0 ≤ w y) (g : ℝ → ℝ) :
    (∫ s,g s ∂measure H x n w) = expect H x n (fun y => w y*g (squared n y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => mul_nonneg (hp y).le (nn y))]
  unfold expect; simp_rw [mul_assoc]; ring
noncomputable def finite (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : FiniteMeasure ℝ :=
  ⟨measure H x n w, (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).1 (integ H x n w (fun _ => 1))⟩

noncomputable def baseline (j m : ℕ) (s : ℝ) := (j+2:ℝ)*(1+s^(2*m))
noncomputable def tilt (j m : ℕ) (c : ℝ) (n : ℕ) (y : Site) :=
  baseline j m (squared n y) + c*(squared n y^(exponent j/2)*harmonic j y)

lemma tilt_one (j m : ℕ) (hm : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (y : Site) :
    1 ≤ tilt j m c n y := by
  let s := squared n y
  let a := exponent j/2
  have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  have bp : 0 ≤ s^(2*m) := pow_nonneg sn _
  have bd : s^a ≤ 1+s^(2*m) := by
    rcases le_total s 1 with h|h
    · linarith [Real.rpow_le_one sn h an]
    · have u := Real.rpow_le_rpow_of_exponent_le h hm
      rw [Real.rpow_natCast] at u; linarith
  have u := mul_le_mul bd (harmonic_bound j y) (abs_nonneg _) (by linarith)
  have v := mul_le_mul_of_nonneg_right hc (abs_nonneg (s^a*harmonic j y))
  have e := neg_abs_le (c*(s^a*harmonic j y))
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at e
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at v
  change 1 ≤ (j+2:ℝ)*(1+s^(2*m))+c*(s^a*harmonic j y)
  nlinarith only [bp,u,v,e]
end LatticeAngularWeightedLaw
end

section
namespace LatticeTiltMoments
open Real Filter MeasureTheory LatticeWalkGreen LatticeCosineTransform
open LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift LatticeDoobEndpointMeasure LatticeAllRadialMoments
open scoped Topology ENNReal
lemma plain {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => expect H x n (fun y => squared n y^k)) atTop (𝓝 (coefficient k)) := by
  apply (all_moments hp hm x k).congr
  intro n
  exact (moment_formula hp x n k).symm.trans (integral_law H hp x n (fun s => s^k))
noncomputable def limitMoment (j m k : ℕ) := (j+2:ℝ)*(coefficient k+coefficient (k+2*m))
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ => moment (measure H x n (tilt j m c n)) k) atTop (𝓝 (limitMoment j m k)) := by
  have e := ((plain hp hm x k).add (plain hp hm x (k+2*m))).const_mul (j+2:ℝ)
  have a := (statistics hp hm j hj k x).const_mul c
  have l := e.add a
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro n
  have nn := fun y => zero_le_one.trans (tilt_one j m hm' c hc n y)
  rw [moment,LatticeAngularWeightedLaw.integral hp _ _ nn]
  have eq : (fun y => tilt j m c n y*squared n y^k) = fun y =>
      (j+2:ℝ)*(squared n y^k+squared n y^(k+2*m))+
      c*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y) := by
    funext y; dsimp only [tilt,baseline]; rw [pow_add]
    have sn : 0 ≤ squared n y := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    have id : squared n y^((k:ℝ)+exponent j/2)=squared n y^k*squared n y^(exponent j/2) := by
      rw [Real.rpow_add_of_nonneg sn (Nat.cast_nonneg _) (show 0 ≤ exponent j/2 by dsimp [exponent]; positivity [LatticeHarmonicProfile.order_pos]),Real.rpow_natCast]
    rw [id]; ring
  rw [eq,additive,scale,scale,additive]
  rfl
lemma tail (j m : ℕ) (t : ℝ) :
    Tendsto (fun k => weight t k*limitMoment j m k) atTop (𝓝 0) := by
  have l := ((LatticeShiftedRemainder.tends_zero 0 t).add (LatticeShiftedRemainder.tends_zero (2*m) t)).const_mul (j+2:ℝ)
  simp only [add_zero,mul_zero] at l
  apply l.congr; intro k
  dsimp only [LatticeShiftedRemainder.term,weight,limitMoment]; rw [Nat.add_zero]; ring
lemma nonzero {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) :
    finite H x n (tilt j m c n) ≠ 0 := by
  have low := tilt_one j m hm' c hc n
  have a := monotone hp x n low
  rw [unit hp hm.1] at a
  intro e
  have h := LatticeFiniteMomentLimit.mass (finite H x n (tilt j m c n))
  have z : ((finite H x n (tilt j m c n)).mass:ℝ)=0 := by rw [e]; simp
  rw [z] at h
  change (∫ s,s^0 ∂measure H x n (tilt j m c n))=0 at h
  rw [LatticeAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (low y))] at h
  simp only [pow_zero,mul_one] at h; linarith
end LatticeTiltMoments
end

section
namespace LatticeTiltWeak
open Real Filter MeasureTheory LatticeWalkGreen LatticeAngularDrift LatticeAllRadialMoments
open LatticeCosineTransform LatticeAngularWeightedLaw LatticeTiltMoments LatticeRadialSupport
open scoped Topology ENNReal
lemma bn (j m : ℕ) (s : ℝ) : 0 ≤ baseline j m s := by
  unfold baseline; positivity [Even.pow_nonneg (even_two_mul m) s]
lemma bm (j m : ℕ) : Measurable (fun s => ENNReal.ofReal (baseline j m s)) := by unfold baseline; fun_prop
lemma base_int (j m : ℕ) : Integrable (baseline j m) target := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  exact ((integrable_const 1).add (target_int (2*m))).const_mul _
noncomputable def reference (j m : ℕ) : FiniteMeasure ℝ :=
  ⟨target.withDensity (fun s => ENNReal.ofReal (baseline j m s)), isFiniteMeasure_withDensity_ofReal (base_int j m).2⟩
lemma moment_ref (j m k : ℕ) : moment (reference j m) k=limitMoment j m k := by
  change (∫ s,s^k ∂target.withDensity (fun s => ENNReal.ofReal (baseline j m s)))=_
  rw [integral_withDensity_eq_integral_toReal_smul (bm j m) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have eq (s : ℝ) : (ENNReal.ofReal (baseline j m s)).toReal • s^k =
      (j+2:ℝ)*(s^k+s^(k+2*m)) := by rw [ENNReal.toReal_ofReal (bn ..),smul_eq_mul,baseline,pow_add]; ring
  simp_rw [eq]; rw [integral_const_mul,integral_add (target_int k) (target_int _),
    LatticeGammaRadialMoments.moments,LatticeGammaRadialMoments.moments]; rfl
lemma ref_int (j m k : ℕ) : Integrable (fun s : ℝ => s^k) (reference j m : Measure ℝ) := by
  by_contra h
  have e := moment_ref j m k
  rw [moment,integral_undef h] at e
  dsimp only [limitMoment] at e
  have p : (0:ℝ) < (j+2:ℝ)*(coefficient k+coefficient (k+2*m)) := by positivity [LatticeRadialFactorials.cpos k,LatticeRadialFactorials.cpos (k+2*m)]
  exact p.ne e
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) :
    Tendsto (fun n => finite H x n (tilt j m c n)) atTop (𝓝 (reference j m)) := by
  have non : reference j m ≠ 0 := by
    intro h; have e := moment_ref j m 0
    rw [h,moment] at e; simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure] at e
    have u : 0 < limitMoment j m 0 := by unfold limitMoment; positivity [LatticeRadialFactorials.cpos 0,LatticeRadialFactorials.cpos (0+2*m)]
    exact u.ne e
  apply LatticeFiniteMomentLimit.weak _ _ (nonzero hp hm x j m hm' c hc) non
    (fun n k => integ ..) (ref_int j m) (fun n => support ..)
  · exact (withDensity_absolutelyContinuous target _).ae_le target_nn
  · intro k; rw [moment_ref]; exact weighted hp hm x j hj m hm' c hc k
  · intro t; simp_rw [moment_ref]; exact tail j m t
end LatticeTiltWeak
end

section
namespace LatticeAngularRadialTests
open MeasureTheory Filter Real LatticeWalkGreen LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift
open scoped Topology BoundedContinuousFunction
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y))) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := exists_nat_ge (exponent j/2)
  have b : exponent j/2 ≤ (2*m:ℕ) := h.trans (by exact_mod_cast (show m ≤ 2*m by omega))
  have lim (c : ℝ) (hc : |c| ≤ 1) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (LatticeTiltWeak.weak hp hm x j hj m b c hc) f
  have diff := (lim 1 (by norm_num)).sub (lim 0 (by norm_num))
  rw [sub_self] at diff
  apply diff.congr; intro n
  have eq (c : ℝ) (hc : |c| ≤ 1) :
      (∫ s,f s ∂(finite H x n (tilt j m c n) : Measure ℝ)) =
      expect H x n (fun y => baseline j m (squared n y)*f (squared n y)) +
      c*expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y)) := by
    rw [show (finite H x n (tilt j m c n) : Measure ℝ) = measure H x n (tilt j m c n) by rfl,
      LatticeAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (tilt_one j m b c hc n y))]
    simp only [tilt,add_mul,mul_assoc,additive,scale]
  rw [eq _ (by norm_num),eq _ (by norm_num)]; ring
end LatticeAngularRadialTests
end

section
namespace LatticeGammaOrigin
open MeasureTheory ProbabilityTheory Filter Real Set LatticeRadialSupport LatticeHarmonicProfile
open scoped Topology
lemma at_zero : target (Iic 0)=0 := by
  have s : target ({0}:Set ℝ)=0 := withDensity_absolutelyContinuous volume _ (measure_singleton 0)
  have a : (Iic 0 : Set ℝ) =ᵐ[target] ({0}:Set ℝ) := by
    filter_upwards [target_nn] with x hx
    change (x ≤ 0) = (x = 0); exact propext ⟨fun h => le_antisymm h hx, fun h => h.le⟩
  exact (measure_congr a).trans s
theorem small {ε : ℝ} (he : 0 < ε) : ∃ d : ℝ, 0 < d ∧ target.real (Iic d)<ε := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  have c := (cdf target).right_continuous 0
  have z : cdf target 0=0 := by rw [cdf_eq_real,Measure.real,at_zero]; simp
  let d := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have dn (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have l : Tendsto d atTop (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      Eventually.of_forall (fun n => (dn n).le)⟩
  have lc := c.tendsto.comp l
  rw [z] at lc
  obtain ⟨n,hn⟩ := (lc.eventually_lt_const he).exists
  exact ⟨d n,dn n,(cdf_eq_real target (d n)) ▸ hn⟩
end LatticeGammaOrigin
end

section
namespace LatticeAngularUnweighted
open MeasureTheory Filter Real Set LatticeWalkGreen LatticeAngularWeightedLaw LatticeAngularStatistics LatticeAngularDrift LatticeHarmonicProfile LatticeRadialSupport LatticeDoobEndpointMeasure
open scoped Topology BoundedContinuousFunction
noncomputable def cutoff (f : ℝ →ᵇ ℝ) {d a : ℝ} (dp : 0 < d) (an : 0 ≤ a) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => f s/(max d s)^a)
    (f.continuous.div ((Real.continuous_rpow_const an).comp (continuous_const.max continuous_id))
      (fun s => (Real.rpow_pos_of_pos (dp.trans_le (le_max_left ..)) a).ne'))
    (‖f‖/d^a) (fun s => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos (dp.trans_le (le_max_left ..)) a)]
      apply div_le_div₀ (norm_nonneg f) (f.norm_coe_le_norm s) (Real.rpow_pos_of_pos dp a)
        (Real.rpow_le_rpow dp.le (le_max_left ..) an))
lemma indicator_mean {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (d : ℝ) :
    expect H x n (fun y => (Iic d).indicator (fun _ => (1:ℝ)) (squared n y)) = (law H x n).real (Iic d) := by
  rw [←integral_indicator_one measurableSet_Iic]
  exact (integral_law H hp x n _).symm
lemma difference {H : Field} (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y-g y)=expect H x n f-expect H x n g := by
  have eq : (fun y => f y-g y) = fun y => f y + (-1)*g y := by funext y; ring
  rw [eq,additive,scale]; ring
lemma abs_bound {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (f g : Site → ℝ) (h : ∀ y, |f y| ≤ g y) :
    |expect H x n f| ≤ expect H x n g := by
  have l := monotone hp x n (f:=fun y => (-1)*g y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1])
  rw [scale] at l
  exact abs_le.mpr ⟨by linarith,monotone hp x n (fun y => (abs_le.mp (h y)).2)⟩

theorem tests {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => harmonic j y*f (squared n y))) atTop (𝓝 0) := by
  let a := exponent j/2
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  let K := (j+1:ℝ)*‖f‖
  have kn : 0 ≤ K := by dsimp [K]; positivity
  apply Metric.tendsto_nhds.mpr; intro ε he
  obtain ⟨d,dp,small⟩ := LatticeGammaOrigin.small (ε:=ε/(2*(K+1))) (by positivity)
  let F := cutoff f dp an
  let u (n : ℕ) (y : Site) := harmonic j y*f (squared n y)
  let v (n : ℕ) (y : Site) := (squared n y^a*harmonic j y)*F (squared n y)
  have err (n : ℕ) : |expect H x n (u n)-expect H x n (v n)| ≤ K*(law H x n).real (Iic d) := by
    rw [←difference,←indicator_mean hp,←scale]
    apply abs_bound hp
    intro y
    let s := squared n y
    have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    change |harmonic j y*f s - (s^a*harmonic j y)*(f s/(max d s)^a)| ≤ K*(Iic d).indicator (fun _ => (1:ℝ)) s
    by_cases low : s ≤ d
    · rw [max_eq_left low,indicator_of_mem (show s ∈ Iic d from low),mul_one]
      have m := Real.rpow_le_rpow sn low an
      have pos := Real.rpow_pos_of_pos dp a
      have m' := (div_le_one pos).mpr m
      have ab : |1-s^a/d^a| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [div_nonneg (Real.rpow_nonneg sn a) pos.le]
      rw [show harmonic j y*f s-(s^a*harmonic j y)*(f s/d^a)=harmonic j y*f s*(1-s^a/d^a) by ring,abs_mul,abs_mul]
      have z := mul_le_mul (harmonic_bound j y) (f.norm_coe_le_norm s) (abs_nonneg (f s)) (by positivity)
      exact (mul_le_mul_of_nonneg_left ab (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (by simpa using z)
    · rw [max_eq_right (le_of_not_ge low),indicator_of_notMem (show s ∉ Iic d from low),mul_zero]
      have sp := Real.rpow_pos_of_pos (dp.trans (lt_of_not_ge low)) a
      field_simp [sp.ne']; ring_nf; simp
  have prob := LatticeRadialWeakLimit.within_radius_squared hp hm x d
  have p : Tendsto (fun n => (law H x n).real (Iic d)) atTop (𝓝 (target.real (Iic d))) := by
    letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
    exact (ENNReal.tendsto_toReal (measure_ne_top target _)).comp prob
  have w := LatticeAngularRadialTests.weighted hp hm x j hj F
  have big := (p.const_mul K).add w.abs
  have e : K*target.real (Iic d)+|0|<ε := by
    rw [abs_zero,add_zero]; apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small.le kn)
    rw [←mul_div_assoc]; apply (div_lt_iff₀ (by positivity)).2; nlinarith [mul_nonneg he.le kn]
  filter_upwards [big.eventually_lt_const e] with n hn
  rw [Real.dist_eq,sub_zero]
  change K*(law H x n).real (Iic d)+|expect H x n (v n)|<ε at hn
  change |expect H x n (u n)| < ε
  have t := abs_add_le (expect H x n (u n)-expect H x n (v n)) (expect H x n (v n))
  rw [sub_add_cancel] at t
  linarith only [err n,hn,t]
end LatticeAngularUnweighted
end

section
namespace LatticeChebyshevSpan
open Polynomial Polynomial.Chebyshev
noncomputable def basis (j : ℕ) := U ℝ (j:ℤ)
theorem spans {P : ℝ[X] → Prop} (add : ∀ f g,P f → P g → P (f+g))
    (scale : ∀ (c : ℝ) f,P f → P (C c*f)) (each : ∀ j,P (basis j)) (p : ℝ[X]) : P p := by
  have half : C (1/2:ℝ)*2 = (1:ℝ[X]) := by
    have v := congrArg (C : ℝ →+* ℝ[X]) (show (1/2:ℝ)*2=1 by norm_num)
    simpa only [map_mul,map_ofNat,map_one] using v
  have h (k j : ℕ) : P (X^k*basis j) := by
    induction k generalizing j with
    | zero => simpa using each j
    | succ k ih =>
      cases j with
      | zero =>
        have e : X^(k+1)*basis 0 = C (1/2:ℝ)*(X^k*basis 1) := by
          simp only [basis,Nat.cast_zero,Nat.cast_one,U_zero,U_one,mul_one,pow_succ]
          linear_combination -(X^k*X)*half
        rw [e]; exact scale _ _ (ih 1)
      | succ j =>
        have r : basis (j+2) = 2*X*basis (j+1)-basis j := by simpa [basis,Nat.cast_add] using U_add_two ℝ (j:ℤ)
        have e : X^(k+1)*basis (j+1) = C (1/2:ℝ)*(X^k*basis (j+2)+X^k*basis j) := by
          rw [r,pow_succ]; linear_combination -(X^k*X*basis (j+1))*half
        rw [e]; exact scale _ _ (add _ _ (ih _) (ih _))
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact add _ _ hf hg
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    apply scale; simpa [basis] using h n 0
end LatticeChebyshevSpan
end

section
namespace LatticeAngleRange
open Real Set MeasureTheory LatticeHarmonicProfile LatticeDiscreteProfile LatticeAngularStatistics LatticeWalkGreen
theorem site (y : Site) : angle y ∈ Icc 0 π := by
  let a := (y.1:ℝ)+1
  let b := (y.2:ℝ)+1
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have re : 0 < (z y).re := by change 0 < (a+b)/2; positivity
  have ang : (z y).arg = arctan (sqrt 2*a/(a+b)) := by
    have lo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re)
    have hi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)
    rw [←Real.arctan_tan lo hi,Complex.tan_arg]
    congr 1
    change sqrt 2*a/2/((a+b)/2)=_
    field_simp
  have upper : (z y).arg ≤ theta := by
    rw [ang]; apply Real.arctan_strictMono.monotone
    apply (div_le_iff₀ (add_pos ap bp)).2; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) bp.le]
  have lower : 0 ≤ (z y).arg := by rw [ang]; apply Real.arctan_nonneg.mpr; positivity
  exact ⟨mul_nonneg lower order_pos.le,order_angle ▸ mul_le_mul_of_nonneg_right upper order_pos.le⟩
theorem candidate : ∀ᵐ θ ∂LatticeAngularDensity.law,θ ∈ Icc 0 π := by
  unfold LatticeAngularDensity.law
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => ⟨h.1.le,h.2⟩))
end LatticeAngleRange
end

section
namespace LatticeAngularPolynomialTests
open Real Filter Set MeasureTheory Polynomial Polynomial.Chebyshev LatticeWalkGreen LatticeAngularStatistics LatticeRadialSupport
open LatticeAngularWeightedLaw LatticeDiscreteProfile LatticeHarmonicProfile LatticeChebyshevSpan
open scoped Topology BoundedContinuousFunction
noncomputable def value (p : ℝ[X]) (θ : ℝ) := p.eval (cos θ)
lemma int_val (p : ℝ[X]) : Integrable (value p) LatticeAngularDensity.law := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).bddAbove_image (f:=fun x => |p.eval x|) (by fun_prop)
  apply Integrable.of_bound (by unfold value; fun_prop) C
  exact ae_of_all _ (fun θ => hC ⟨cos θ,⟨neg_one_le_cos _,cos_le_one _⟩,rfl⟩)
lemma basis_kernel (j : ℕ) (θ : ℝ) (h : sin θ ≠ 0) : value (basis j) θ=LatticeAngularDensity.kernel j θ := by
  apply (eq_div_iff h).2
  simpa [value,basis] using U_real_cos θ (j:ℤ)
lemma basis_site (j : ℕ) (y : Site) : value (basis j) (angle y) = harmonic j y := by
  apply basis_kernel
  intro h
  have p : 0 < u y := positive_inside (by positivity) (by positivity)
  rw [u,polar,show sin ((z y).arg*order)=0 from h,mul_zero] at p
  exact (lt_irrefl _ p)
lemma basis_mean (j : ℕ) (hj : 1 ≤ j) : (∫ θ,value (basis j) θ ∂LatticeAngularDensity.law)=0 := by
  rw [←LatticeAngularDensity.angular_integral j hj]; apply integral_congr_ae
  unfold LatticeAngularDensity.law
  apply (ae_withDensity_iff (by unfold LatticeAngularDensity.density; fun_prop)).2
  exact ae_of_all _ fun θ h => basis_kernel j θ (fun eq => h (by simp [LatticeAngularDensity.density,eq]))
theorem factor {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (f : ℝ →ᵇ ℝ) (p : ℝ[X]) :
    Tendsto (fun n => expect H x n (fun y => value p (angle y)*f (squared n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  apply LatticeChebyshevSpan.spans (P:=fun p => Tendsto (fun n => expect H x n (fun y => value p (angle y)*f (squared n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)))) _ _ _ p
  · intro a b la lb
    have e (θ : ℝ) : value (a+b) θ = value a θ + value b θ := by simp [value]
    simp_rw [e,add_mul,additive,integral_add (int_val a) (int_val b),add_mul]
    exact la.add lb
  · intro c a la
    have e (θ : ℝ) : value (C c*a) θ = c*value a θ := by simp [value]
    simp_rw [e,mul_assoc,scale,integral_const_mul,mul_assoc]
    exact la.const_mul c
  · intro j
    cases j with
    | zero =>
      have e (θ : ℝ) : value (basis 0) θ=1 := by simp [value,basis]
      simp_rw [e,one_mul]; simp only [integral_const,probReal_univ,one_smul,one_mul]
      have r := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (LatticeRadialWeakLimit.weak hp hm x) f
      apply r.congr; intro n
      exact LatticeDoobEndpointMeasure.integral_law H hp x n f
    | succ j =>
      simp_rw [basis_site,basis_mean (j+1) (by omega),zero_mul]
      exact LatticeAngularUnweighted.tests hp hm x _ (by omega) f
end LatticeAngularPolynomialTests
end

section
namespace LatticeJointTests
open Real Filter Set MeasureTheory Polynomial LatticeWalkGreen LatticeAngularStatistics LatticeRadialSupport
open LatticeAngularWeightedLaw LatticeAngularPolynomialTests
open scoped Topology BoundedContinuousFunction
lemma constant {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H) (x : Site) (n : ℕ) (c : ℝ) :
    expect H x n (fun _ => c) = c := by simpa [unit hp hm.1] using scale H x n (fun _ => 1) c

theorem factor {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (f g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => g (angle y)*f (squared n y))) atTop
      (𝓝 ((∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  apply Metric.tendsto_nhds.mpr; intro ε he
  let δ := ε/(4*(1+‖f‖))
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,close⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun r => g (arccos r))
    ((g.continuous.comp continuous_arccos).continuousOn) δ dp
  have pointwise (θ : ℝ) (h : θ ∈ Icc 0 π) : |g θ-value p θ| ≤ δ := by
    have b := close (cos θ) ⟨neg_one_le_cos _,cos_le_one _⟩
    rw [Real.arccos_cos h.1 h.2,abs_sub_comm] at b; exact b.le
  have e (n : ℕ) : |expect H x n (fun y => g (angle y)*f (squared n y)) -
      expect H x n (fun y => value p (angle y)*f (squared n y))| ≤ δ*‖f‖ := by
    rw [←LatticeAngularUnweighted.difference,←constant hp hm x n (δ*‖f‖)]
    apply LatticeAngularUnweighted.abs_bound hp; intro y
    rw [←sub_mul,abs_mul]
    exact mul_le_mul (pointwise _ (LatticeAngleRange.site y)) (f.norm_coe_le_norm _) (abs_nonneg _) dp.le
  have b : |(∫ θ,g θ ∂LatticeAngularDensity.law)-(∫ θ,value p θ ∂LatticeAngularDensity.law)| ≤ δ := by
    rw [←integral_sub (BoundedContinuousFunction.integrable LatticeAngularDensity.law g) (int_val p)]
    have w := norm_integral_le_of_norm_le_const (f:=fun θ => g θ-value p θ)
      (LatticeAngleRange.candidate.mono (fun y hy => pointwise y hy))
    simpa using w
  have bf : |∫ s,f s ∂target| ≤ ‖f‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=target) (f:=fun s => f s) (ae_of_all _ fun s => f.norm_coe_le_norm s))
  let A := (∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  let B := (∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  have lim := LatticeAngularPolynomialTests.factor hp hm x f p
  have ab : |B-A| ≤ δ*‖f‖ := by
    dsimp [A,B]; rw [←sub_mul,abs_mul,abs_sub_comm (∫ θ,value p θ ∂LatticeAngularDensity.law)]
    exact mul_le_mul b bf (abs_nonneg _) dp.le
  have de : δ*(4*(1+‖f‖))=ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  let u := expect H x n (fun y => g (angle y)*f (squared n y))
  let v := expect H x n (fun y => value p (angle y)*f (squared n y))
  change |v-B| < ε/4 at hn
  change |u-A| < ε
  have r : |u-v| ≤ δ*‖f‖ := e n
  nlinarith only [abs_sub_le u v A,abs_sub_le v B A,ab,hn,r,de,dp,he]
end LatticeJointTests
end

section
namespace LatticeAngularLimit
open MeasureTheory Filter LatticeWalkGreen LatticeDoobEndpointMeasure LatticeAngularStatistics LatticeRadialSupport LatticeAngularWeightedLaw
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable def measure (H : Field) (x : Site) (n : ℕ) : Measure ℝ := ENNReal.ofReal (1/H x) • raw H angle n x
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ θ,g θ ∂measure H x n)=expect H x n (fun y => g (angle y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => (hp y).le)]; unfold expect; ring
noncomputable def endpoint {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := by
  refine ⟨measure H x n,⟨?_⟩⟩
  have h := integral hp x n (fun _ => 1)
  rw [unit hp hm.1] at h
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h
noncomputable def limit : ProbabilityMeasure ℝ := ⟨LatticeAngularDensity.law,inferInstance⟩
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H) (x : Site) :
    Tendsto (endpoint hp hm x) atTop (𝓝 limit) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro g
  have l := LatticeJointTests.factor hp hm x 1 g
  have one (s : ℝ) : (1 : ℝ →ᵇ ℝ) s = 1 := rfl
  simp only [one,mul_one,integral_const,probReal_univ,one_smul] at l
  apply l.congr; intro n; exact (integral hp x n g).symm

theorem cdf {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H) (x : Site) (a : ℝ) :
    Tendsto (fun n => measure H x n (Set.Iic a)) atTop (𝓝 (LatticeAngularDensity.law (Set.Iic a))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (weak hp hm x)
  change LatticeAngularDensity.law (frontier (Set.Iic a))=0
  rw [frontier_Iic]; unfold LatticeAngularDensity.law
  exact withDensity_absolutelyContinuous _ _ (measure_singleton a)
end LatticeAngularLimit
end

section
namespace LatticeAngularCDF
open Real MeasureTheory Set LatticeAngularDensity
theorem formula {a : ℝ} (a0 : 0 ≤ a) (ap : a ≤ π) :
    law.real (Iic a)=(a-sin (2*a)/2)/π := by
  rw [←integral_indicator_one measurableSet_Iic,LatticeAngularDensity.integral,
    intervalIntegral.integral_of_le pi_pos.le]
  have eq (θ : ℝ) : density θ*(Iic a).indicator (1:ℝ → ℝ) θ = (Iic a).indicator density θ := by
    by_cases h : θ ∈ Iic a <;> simp [indicator,h]
  simp_rw [eq]; rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,inf_eq_right.mpr ap,←intervalIntegral.integral_of_le a0]
  simp only [density,intervalIntegral.integral_const_mul,integral_sin_sq,sin_zero,zero_mul,zero_sub,sub_zero,sin_two_mul]
  ring
end LatticeAngularCDF
end

#print axioms LatticeFiniteMomentLimit.weak

#print axioms LatticeTiltWeak.weak

#print axioms LatticeAngularUnweighted.tests

#print axioms LatticeJointTests.factor

#print axioms LatticeAngularLimit.weak

#print axioms LatticeAngularLimit.cdf

#print axioms LatticeAngularCDF.formula
