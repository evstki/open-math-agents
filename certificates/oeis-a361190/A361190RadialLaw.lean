import A361190RadialMoments

import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.MeasureTheory.Measure.LevyConvergence

import Mathlib.MeasureTheory.Measure.Portmanteau

section
namespace LatticeDoobEndpointMeasure
open MeasureTheory Real Filter LatticeWalkGreen LatticeAllRadialMoments LatticeDiscreteProfile
open scoped ENNReal Topology
noncomputable def mix (a b c : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/4) • a + ENNReal.ofReal (1/4) • b + ENNReal.ofReal (1/2) • c

noncomputable def raw (H : Field) (loc : Site → ℝ) : ℕ → Site → Measure ℝ
  | 0,x => ENNReal.ofReal (H x) • Measure.dirac (loc x)
  | n+1,x => mix (raw H loc n (x.1+1,x.2))
      (if x.1=0 then 0 else raw H loc n (x.1-1,x.2+2))
      (if x.2=0 then 0 else raw H loc n (x.1,x.2-1))

lemma finite_support_integrable (H : Field) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    Integrable g (raw H loc n x) := by
  induction n generalizing x with
  | zero => exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  | succ n ih =>
    simp only [raw,mix]
    apply Integrable.add_measure
    · apply Integrable.add_measure
      · exact (ih _).smul_measure ENNReal.ofReal_ne_top
      · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top; split <;> simp [ih]
    · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top; split <;> simp [ih]

lemma integral_raw (H : Field) (hp : ∀ x,0 ≤ H x) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    (∫ u,g u ∂raw H loc n x) = iter n (fun y => H y*g (loc y)) x := by
  induction n generalizing x with
  | zero => simp [raw,iter,integral_smul_measure,ENNReal.toReal_ofReal (hp x),smul_eq_mul]
  | succ n ih =>
    let m (y : Site) := raw H loc n y
    have a (y : Site) : Integrable g (m y) := finite_support_integrable .. 
    have b (c : ℝ) (y : Site) : Integrable g (ENNReal.ofReal c • m y) := (a _).smul_measure ENNReal.ofReal_ne_top
    dsimp only [raw,mix,iter,T]
    split_ifs <;>
      simp (disch := first | exact (b ..).add_measure (b ..) | exact b .. | exact a .. | assumption)
        [integral_add_measure,integral_smul_measure,smul_eq_mul,ih] <;> norm_num [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4), ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] <;> ring
noncomputable def law (H : Field) (x : Site) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw H (fun y => Complex.normSq (z y)/(n:ℝ)) n x

lemma integral_law (H : Field) (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ u,g u ∂law H x n)=iter n (fun y => H y*g (Complex.normSq (z y)/(n:ℝ))) x/H x := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,integral_raw _ (fun y => (hp y).le)]
  ring

theorem probability {H : Field} (hp : ∀ x,0 < H x) (har : ∀ x,T H x=H x) (x : Site) (n : ℕ) :
    IsProbabilityMeasure (law H x n) := by
  have fixed (n : ℕ) (x : Site) : iter n H x=H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [iter,funext ih] using har x
  have e := integral_law H hp x n (fun _ => 1)
  simp only [mul_one,fixed,div_self (hp x).ne',integral_const,smul_eq_mul,mul_one,Measure.real] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma moment_formula {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n k : ℕ) :
    (∫ s,s^k ∂law H x n)=iter n (weighted H k) x/(n:ℝ)^k/H x := by
  rw [integral_law H hp]
  have eq : (fun y : Site => H y*(Complex.normSq (z y)/(n:ℝ))^k) =
      fun y => ((n:ℝ)^k)⁻¹*weighted H k y := by funext y; rw [div_pow]; dsimp [weighted]; ring
  rw [eq,iter_smul]; ring
end LatticeDoobEndpointMeasure
end

section
namespace LatticeRadialFactorials
open Real Filter LatticeAllRadialMoments LatticeHarmonicProfile
open scoped Topology
lemma cpos (n : ℕ) : 0 < coefficient n := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih => simp only [coefficient]; positivity [order_pos]
noncomputable def term (t : ℝ) (n : ℕ) := |t|^(2*n)*coefficient n/((2*n).factorial:ℝ)
lemma term_nn (t : ℝ) (n : ℕ) : 0 ≤ term t n := by unfold term; positivity [cpos n]
lemma step (t : ℝ) (n : ℕ) : term t (n+1) =
    (|t|^2*(order+n+1)/(2*(2*n+2)*(2*n+1)))*term t n := by
  rw [term,term,show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ,pow_succ,coefficient]
  push_cast
  have f : (0:ℝ) < (2*n).factorial := by positivity
  field_simp
  ring
theorem tends_zero (t : ℝ) : Tendsto (term t) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (max (|t|^2) (order+1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have a : |t|^2 ≤ (n:ℝ) := (le_max_left _ _).trans (hN.trans hn')
  have b : order+(n:ℝ)+1 ≤ 2*n := by linarith [(le_max_right _ _).trans (hN.trans hn')]
  have h : |t|^2*(order+(n:ℝ)+1) ≤ (n:ℝ)*(2*n) :=
    mul_le_mul a b (by positivity [order_pos]) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (term_nn ..),abs_of_nonneg (term_nn ..),step]
  apply mul_le_mul_of_nonneg_right _ (term_nn ..)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (n:ℝ)]
end LatticeRadialFactorials
end

section
namespace LatticeRadialSupport
open Real Filter MeasureTheory ProbabilityTheory LatticeAllRadialMoments LatticeHarmonicProfile LatticeDoobEndpointMeasure LatticeWalkGreen
open scoped ENNReal Topology
noncomputable abbrev target := gammaMeasure (order+1) 2
lemma raw_nn (H : LatticeWalkGreen.Field) (loc : Site → ℝ) (hl : ∀ x,0 ≤ loc x) (n : ℕ) (x : Site) :
    ∀ᵐ s ∂raw H loc n x, 0 ≤ s := by
  induction n generalizing x with
  | zero => apply Measure.ae_smul_measure; simpa using hl x
  | succ n ih =>
    simp only [raw,mix,ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure (ih _) _,Measure.ae_smul_measure ?_ _⟩,Measure.ae_smul_measure ?_ _⟩ <;>
      split <;> simp [ih]
lemma law_nn (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) : ∀ᵐ s ∂law H x n, 0 ≤ s :=
  Measure.ae_smul_measure (raw_nn H _ (fun x => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma law_int (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) (g : ℝ → ℝ) : Integrable g (law H x n) :=
  (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma target_nn : ∀ᵐ s ∂target, 0 ≤ s := by
  unfold target gammaMeasure gammaPDF
  apply (ae_withDensity_iff (measurable_gammaPDFReal _ _).ennreal_ofReal).2
  apply ae_of_all; intro x h; by_contra hx; exact h (by simp [gammaPDFReal,hx])
lemma target_int (j : ℕ) : Integrable (fun x : ℝ => x^j) target := by
  by_contra h
  have e := LatticeGammaRadialMoments.moments j
  rw [integral_undef h] at e
  exact (LatticeRadialFactorials.cpos j).ne e
end LatticeRadialSupport
end

section
namespace LatticeRadialCosine
open Real Set
noncomputable def poly (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), ((-1:ℝ)^j*t^(2*j)/((2*j).factorial:ℝ))*s^j

lemma expansion (k : ℕ) {x : ℝ} (hx : 0 ≠ x) :
    taylorWithinEval cos (2*k+1) (uIcc 0 x) 0 x = poly x k 1 := by
  have h (m : ℕ) : iteratedDerivWithin m cos (uIcc 0 x) 0 = iteratedDeriv m cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) contDiff_cos.contDiffAt left_mem_uIcc
  induction k with
  | zero => simp [poly, h,iteratedDeriv_odd_cos]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,taylorWithinEval_succ,taylorWithinEval_succ,ih]
    rw [show 2*k+1+1=2*(k+1) by omega,h,h,iteratedDeriv_odd_cos,iteratedDeriv_even_cos]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,sin_zero,cos_zero,mul_zero,
      mul_one,smul_zero,add_zero,sub_zero,smul_eq_mul]
    unfold poly
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    simp only [show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ]
    push_cast
    simp only [one_pow,mul_one]
    ring

theorem bound (t : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |cos (t*sqrt s)-poly t k s| ≤ (|t|^(2*(k+1))/((2*(k+1)).factorial:ℝ))*s^(k+1) := by
  let x := t*sqrt s
  have power (j : ℕ) : x^(2*j)=t^(2*j)*s^j := by
    dsimp [x]; rw [mul_pow,pow_mul (sqrt s),Real.sq_sqrt hs]
  have pol : poly t k s = poly x k 1 := by
    unfold poly; apply Finset.sum_congr rfl; intro j _; rw [power]; simp; ring
  have pabs : |x|^(2*(k+1))=|t|^(2*(k+1))*s^(k+1) := by
    rw [←abs_pow,power,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hs _)]
  rw [pol,show |t|^(2*(k+1))/((2*(k+1)).factorial:ℝ)*s^(k+1) =
    |x|^(2*(k+1))/((2*(k+1)).factorial:ℝ) by rw [pabs]; ring]
  change |cos x - poly x k 1| ≤ _
  by_cases hx : (0:ℝ)=x
  · rw [←hx]; simp [poly,Finset.sum_range_succ',Nat.mul_succ]
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2*k+1) hx contDiff_cos.contDiffOn
  rw [←expansion k hx,hy,sub_zero,abs_div,abs_mul,abs_pow, Nat.abs_cast,
    show 2*k+1+1=2*(k+1) by omega]
  gcongr
  simpa using mul_le_mul_of_nonneg_right (abs_iteratedDeriv_cos_le_one (2*(k+1)) y)
    (pow_nonneg (abs_nonneg x) (2*(k+1)))
end LatticeRadialCosine
end

section
namespace LatticeCosineTransform
open Real Filter MeasureTheory LatticeRadialCosine LatticeRadialSupport LatticeAllRadialMoments LatticeRadialFactorials LatticeHarmonicProfile
open scoped Topology
noncomputable def moment (μ : Measure ℝ) (k : ℕ) := ∫ s,s^k ∂μ
noncomputable def transform (μ : Measure ℝ) (t : ℝ) := ∫ s,cos (t*sqrt s) ∂μ
noncomputable def approx (μ : Measure ℝ) (t : ℝ) (k : ℕ) := ∫ s,poly t k s ∂μ
noncomputable def weight (t : ℝ) (k : ℕ) := |t|^(2*k)/((2*k).factorial:ℝ)

lemma approx_eq (μ : Measure ℝ) (h : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) μ) (t : ℝ) (k : ℕ) :
    approx μ t k = ∑ j ∈ Finset.range (k+1), ((-1:ℝ)^j*t^(2*j)/((2*j).factorial:ℝ))*moment μ j := by
  unfold approx poly moment; rw [integral_finsetSum _ (fun j _ => (h j).const_mul _)]; simp only [integral_const_mul]
lemma error (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ∀ k : ℕ, Integrable (fun s : ℝ => s^k) μ)
    (nn : ∀ᵐ s ∂μ,0 ≤ s) (t : ℝ) (k : ℕ) :
    |transform μ t-approx μ t k| ≤ weight t (k+1)*moment μ (k+1) := by
  have a : Integrable (fun s : ℝ => cos (t*sqrt s)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun s => abs_cos_le_one _))
  have b : Integrable (poly t k) μ := integrable_finsetSum _ (fun j _ => (h j).const_mul _)
  unfold transform approx moment
  rw [← integral_sub a b, ←integral_const_mul]
  exact norm_integral_le_of_norm_le (f:=fun s => cos (t*sqrt s)-poly t k s) ((h (k+1)).const_mul (weight t (k+1))) (nn.mono (fun s hs => bound t k hs))

theorem convergence (μ : ℕ → Measure ℝ) [∀ n,IsFiniteMeasure (μ n)] [IsFiniteMeasure target]
    (ints : ∀ n k : ℕ, Integrable (fun s : ℝ => s^k) (μ n))
    (nn : ∀ n,∀ᵐ s ∂μ n,0 ≤ s)
    (lim : ∀ k,Tendsto (fun n => moment (μ n) k) atTop (𝓝 (coefficient k))) (t : ℝ) :
    Tendsto (fun n => transform (μ n) t) atTop (𝓝 (transform target t)) := by
  have eq (k : ℕ) : moment target k=coefficient k := LatticeGammaRadialMoments.moments k
  have limA (k : ℕ) : Tendsto (fun n => approx (μ n) t k) atTop (𝓝 (approx target t k)) := by
    simp_rw [approx_eq _ (ints _) t k,approx_eq _ target_int t k,eq]
    apply tendsto_finsetSum; intro j _; exact tendsto_const_nhds.mul (lim j)
  apply Metric.tendsto_nhds.mpr; intro ε he
  have vanish := (tends_zero t).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (vanish.eventually_lt_const (show 0 < ε/3 by linarith)).exists
  change term t (k+1) < ε/3 at hk
  let W := weight t (k+1)
  have v : W*coefficient (k+1)=term t (k+1) := by unfold W weight term; ring
  have small : W*coefficient (k+1) + |approx target t k-approx target t k| +
      W*coefficient (k+1) < ε := by rw [v,sub_self,abs_zero]; linarith
  have l := (((lim (k+1)).const_mul W).add (((limA k).sub_const (approx target t k)).abs)).add_const (W*coefficient (k+1))
  filter_upwards [l.eventually_lt_const small] with n hn
  rw [Real.dist_eq]
  have e₁ := error (μ n) (ints n) (nn n) t k
  have e₂ := error target target_int target_nn t k
  rw [eq] at e₂
  have d₁ := abs_sub_le (transform (μ n) t) (approx (μ n) t k) (transform target t)
  have d₂ := abs_sub_le (approx (μ n) t k) (approx target t k) (transform target t)
  rw [abs_sub_comm (approx target t k)] at d₂
  change W*moment (μ n) (k+1) + |approx (μ n) t k-approx target t k| + W*coefficient (k+1)< ε at hn
  dsimp [W] at hn
  linarith
end LatticeCosineTransform
end

section
namespace LatticeSymmetricRoot
open Real MeasureTheory
open scoped ENNReal
noncomputable def sym (μ : Measure ℝ) : Measure ℝ :=
  (1/2:ℝ≥0∞) • (μ.map sqrt + μ.map (fun x => -sqrt x))
lemma sym_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (sym μ) := by
  constructor
  simp [sym,Measure.smul_apply,Measure.add_apply,Measure.map_apply (by fun_prop : Measurable sqrt),
    Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -sqrt x))] <;> norm_num
  simpa using ENNReal.add_halves 1
lemma square (μ : Measure ℝ) (nn : ∀ᵐ x ∂μ,0 ≤ x) : (sym μ).map (fun y => y^2) = μ := by
  have ms : Measurable (fun y : ℝ => y^2) := by fun_prop
  have a := Measure.map_congr (mβ:=borel ℝ) (μ:=μ) (f:=(fun y : ℝ => y^2) ∘ sqrt) (g:=id)
    (nn.mono (fun x h => Real.sq_sqrt h))
  have b := Measure.map_congr (mβ:=borel ℝ) (μ:=μ) (f:=(fun y : ℝ => y^2) ∘ (fun x => -sqrt x)) (g:=id)
    (nn.mono (fun x h => by simpa using Real.sq_sqrt h))
  rw [sym,Measure.map_smul,Measure.map_add _ _ ms,Measure.map_map ms (by fun_prop),
    Measure.map_map ms (by fun_prop),a,b,Measure.map_id,smul_add,←add_smul,ENNReal.add_halves,one_smul]
lemma char (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (sym μ) t = ((∫ s,cos (t*sqrt s) ∂μ : ℝ) : ℂ) := by
  let e := fun y : ℝ => Complex.exp ((t:ℂ)*(y:ℂ)*Complex.I)
  have ec : Continuous e := by dsimp [e]; fun_prop
  have ei (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable e ν :=
    Integrable.of_bound ec.aestronglyMeasurable 1 (ae_of_all _ (fun y => by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
  have ic (f : ℝ → ℝ) (fc : Continuous f) : Integrable (fun s => e (f s)) μ :=
    Integrable.of_bound (ec.comp fc).aestronglyMeasurable 1 (ae_of_all _ (fun y => by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]))
  rw [charFun_apply_real]
  change (∫ y,e y ∂sym μ)=_
  rw [sym,integral_smul_measure,integral_add_measure (ei _) (ei _),
    integral_map (by fun_prop) ec.aestronglyMeasurable,integral_map (by fun_prop) ec.aestronglyMeasurable,
    ←integral_add (ic _ continuous_sqrt) (ic (fun x : ℝ => -sqrt x) (by fun_prop)),←integral_smul,←integral_complex_ofReal]
  apply integral_congr_ae; apply ae_of_all; intro x
  norm_num [e,Complex.ofReal_cos,Complex.cos,Complex.real_smul,mul_neg] <;> ring
end LatticeSymmetricRoot
end

section
namespace LatticeRadialWeakLimit
open MeasureTheory ProbabilityTheory Filter Real LatticeWalkGreen LatticeDoobEndpointMeasure
open LatticeRadialSupport LatticeSymmetricRoot LatticeCosineTransform LatticeHarmonicProfile
open scoped Topology ENNReal

noncomputable def endpoint {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := ⟨law H x n, probability hp hm.1 x n⟩
noncomputable def gamma : ProbabilityMeasure ℝ :=
  ⟨target, isProbabilityMeasure_gammaMeasure (by positivity [order_pos]) (by norm_num)⟩
noncomputable def signedRoot (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ := ⟨sym μ, sym_prob μ⟩
lemma map_square (μ : ProbabilityMeasure ℝ) (nn : ∀ᵐ s ∂(μ : Measure ℝ), 0 ≤ s) :
    (signedRoot μ).map (f:=fun y => y^2) (by fun_prop) = μ := by
  apply Subtype.ext
  exact square μ nn
theorem weak {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) : Tendsto (endpoint hp hm x) atTop (𝓝 gamma) := by
  let m := endpoint hp hm x
  have c (t : ℝ) : Tendsto (fun n => transform (m n) t) atTop (𝓝 (transform gamma t)) := by
    letI : IsProbabilityMeasure target := gamma.prop
    apply LatticeCosineTransform.convergence (fun n => (m n : Measure ℝ)) (fun n j => law_int H x n _) (fun n => law_nn H x n)
    intro k
    change Tendsto (fun n => ∫ s,s^k ∂law H x n) atTop _
    simp_rw [moment_formula hp]
    exact LatticeAllRadialMoments.all_moments hp hm x k
  have signed : Tendsto (fun n => signedRoot (m n)) atTop (𝓝 (signedRoot gamma)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (m n)) t) atTop (𝓝 (charFun (sym gamma) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (c t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (m n) (law_nn H x n)
  simpa only [restore,map_square gamma target_nn] using lifted

theorem within_radius_squared {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) (a : ℝ) : Tendsto (fun n => law H x n (Set.Iic a)) atTop (𝓝 (target (Set.Iic a))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (weak hp hm x)
  change target (frontier (Set.Iic a))=0
  rw [frontier_Iic]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton a)
end LatticeRadialWeakLimit
end

#print axioms LatticeDoobEndpointMeasure.probability

#print axioms LatticeRadialCosine.bound

#print axioms LatticeCosineTransform.convergence

#print axioms LatticeSymmetricRoot.char

#print axioms LatticeRadialWeakLimit.weak

#print axioms LatticeRadialWeakLimit.within_radius_squared
