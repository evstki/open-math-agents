import OMAStatements.S_mo_421499
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @evstki

/-!
The product rule expresses the divergence of the quaternionic field in terms
of the left and right Fueter operators. A radial cutoff converts its volume
integral into a weighted average of spherical fluxes. Shrinking the transition
region gives flux conservation for a ball containing several excised balls.

Apply conservation to one translated kernel at a time, with the outer sphere
centered at its integer pole. There the normal cancels the conjugate in the
kernel. The decay of the function makes the outer integral tend to zero.
Summing the resulting identities on fixed spheres gives the periodic formula.
-/

namespace MO421499

open OMA.S_mo_421499 Filter MeasureTheory Set
open scoped Quaternion Topology RealInnerProductSpace
noncomputable section

def coord : (Fin 4 → ℝ) ≃L[ℝ] ℍ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.trans
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv

def e (i : Fin 4) : ℍ := coord (Pi.single i 1)

def rightFueter (g : ℍ → ℍ) (q : ℍ) : ℍ :=
  ∑ i, fderiv ℝ g q (e i) * e i

lemma e_eq : e = ![1, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] := by
  funext i
  fin_cases i <;> rfl

lemma leftFueter_eq (f : ℍ → ℍ) (q : ℍ) :
    ∑ i, e i * fderiv ℝ f q (e i) = fueter f q := by
  simp [Fin.sum_univ_four, e_eq, fueter]

lemma norm_int (m : ℤ) : ‖(m : ℍ)‖ = |(m : ℝ)| := by
  rw [← Quaternion.coe_intCast, Quaternion.norm_coe, Real.norm_eq_abs]

lemma tendsto_norm_int : Tendsto (fun m : ℤ => ‖(m : ℍ)‖) cofinite atTop := by
  simpa only [Function.comp_def, Real.norm_eq_abs, norm_int] using
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Int.isClosedEmbedding_coe_real

lemma summable_int_inv (k : ℕ) (hk : 1 < k) :
    Summable fun m : ℤ => (‖(m : ℍ)‖ ^ k)⁻¹ := by
  simpa only [norm_int, Real.rpow_neg (abs_nonneg _), Real.rpow_natCast] using
    Real.summable_abs_int_rpow (b := (k : ℝ)) (by exact_mod_cast hk)

lemma summable_samples {P : Finset ℍ} {f : ℍ → ℍ} (hp : ∀ m : ℤ, (m : ℍ) ∉ P)
    {C R : ℝ} {k : ℕ} (hk : 1 < k)
    (hf : ∀ q : ℍ, q ∉ P → R ≤ ‖q‖ → ‖f q‖ ≤ C / ‖q‖ ^ k) :
    Summable fun m : ℤ => f (m : ℍ) := by
  apply ((summable_int_inv k hk).mul_left C).of_norm_bounded_eventually
  filter_upwards [tendsto_norm_int.eventually_ge_atTop R] with m hm
  simpa only [div_eq_mul_inv] using hf (m : ℍ) (hp m) hm

lemma norm_kernel (q : ℍ) (m : ℤ) : ‖kernelTerm q m‖ = (‖q - m‖ ^ 3)⁻¹ := by
  rw [kernelTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Quaternion.norm_star]
  by_cases h : q - (m : ℍ) = 0
  · simp [h]
  · have hn := norm_ne_zero_iff.mpr h
    field_simp

lemma summable_kernel (q : ℍ) : Summable (kernelTerm q) := by
  apply ((summable_int_inv 3 (by decide)).mul_left 8).of_norm_bounded_eventually
  filter_upwards [tendsto_norm_int.eventually_ge_atTop (2 * ‖q‖ + 1)] with m hm
  have ht := norm_sub_norm_le (m : ℍ) q
  rw [norm_sub_rev] at ht
  have hp : 0 < ‖q - m‖ := by linarith [norm_nonneg q]
  have hm' : 0 < ‖(m : ℍ)‖ := by linarith [norm_nonneg q]
  have h : ‖(m : ℍ)‖ ≤ 2 * ‖q - m‖ := by linarith
  rw [norm_kernel]
  field_simp
  simpa only [mul_pow, show (2 : ℝ)^3 = 8 by norm_num, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) h 3

def field (g f : ℍ → ℍ) (i : Fin 4) (x : Fin 4 → ℝ) : ℍ :=
  g (coord x) * e i * f (coord x)

lemma field_deriv {g f : ℍ → ℍ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (coord x)) (hf : DifferentiableAt ℝ f (coord x))
    (i : Fin 4) :
    DifferentiableAt ℝ (field g f i) x ∧
    fderiv ℝ (field g f i) x (Pi.single i 1) =
      fderiv ℝ g (coord x) (e i) * e i * f (coord x) +
        g (coord x) * e i * fderiv ℝ f (coord x) (e i) := by
  have hg' := hg.hasFDerivAt.comp x coord.hasFDerivAt
  have hf' := hf.hasFDerivAt.comp x coord.hasFDerivAt
  have hd := (hg'.mul_const' (e i)).mul' hf'
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show fderiv ℝ (field g f i) x = _ from hd.fderiv]
  simp [e, add_comm]

lemma field_div {g f : ℍ → ℍ} {x : Fin 4 → ℝ}
    (hg : DifferentiableAt ℝ g (coord x)) (hf : DifferentiableAt ℝ f (coord x)) :
    ∑ i, fderiv ℝ (field g f i) x (Pi.single i 1) =
      rightFueter g (coord x) * f (coord x) + g (coord x) * fueter f (coord x) := by
  simp_rw [(field_deriv hg hf _).2]
  rw [Finset.sum_add_distrib, rightFueter, Finset.sum_mul, ← leftFueter_eq, Finset.mul_sum]
  simp only [mul_assoc]

def boxFlux (V : Fin 4 → (Fin 4 → ℝ) → ℍ) (a b : Fin 4 → ℝ) : ℍ :=
  ∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), V i (i.insertNth (b i) y)) -
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), V i (i.insertNth (a i) y))

lemma boxFlux_eq_zero {g f : ℍ → ℍ} {a b : Fin 4 → ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g (coord x) ∧ rightFueter g (coord x) = 0)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f (coord x) ∧ fueter f (coord x) = 0) :
    boxFlux (field g f) a b = 0 := by
  let D := fun i x => fderiv ℝ (field g f i) x
  have hd i x (hx : x ∈ Icc a b) := (field_deriv (hg x hx).1 (hf x hx).1 i).1
  have hz x (hx : x ∈ Icc a b) : ∑ i, D i x (Pi.single i 1) = 0 := by
    rw [show (∑ i, D i x (Pi.single i 1)) = _ from field_div (hg x hx).1 (hf x hx).1,
      (hg x hx).2, (hf x hx).2, zero_mul, mul_zero, add_zero]
  have hae : (fun x => ∑ i, D i x (Pi.single i 1)) =ᵐ[volume.restrict (Icc a b)] 0 :=
    (ae_restrict_mem measurableSet_Icc).mono hz
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab (field g f) D
    ∅ countable_empty (fun i x hx => (hd i x hx).continuousAt.continuousWithinAt)
    (fun x hx i => (hd i x ⟨fun j => (hx.1 j trivial).1.le,
      fun j => (hx.1 j trivial).2.le⟩).hasFDerivAt) ((integrable_zero _ ℍ _).congr hae.symm)
  exact h.symm.trans ((integral_congr_ae hae).trans (integral_zero ..))

lemma kernel_deriv {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    DifferentiableAt ℝ (fun x => kernelTerm x m) q ∧
    ∀ h, fderiv ℝ (fun x => kernelTerm x m) q h =
      (‖q - m‖ ^ 4)⁻¹ • star h +
        (-4 * ⟪q - (m : ℍ), h⟫ / ‖q - m‖ ^ 6) • star (q - m) := by
  let z := q - (m : ℍ)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) q).sub_const (m : ℍ)
  let : StarModule ℝ ℍ := ⟨fun r x => by simpa only [star_trivial] using Quaternion.star_smul r x⟩
  have hp := (hasDerivAt_zpow (-2) (‖z‖ ^ 2)
    (Or.inl (pow_ne_zero _ hn))).comp_hasFDerivAt q hd.norm_sq
  have heq : (fun x : ℍ => kernelTerm x m) =
      fun x : ℍ => ((‖x - m‖ ^ 2) ^ (-2 : ℤ)) • star (x - m) := by
    funext x
    simp [kernelTerm, zpow_neg, ← pow_mul]
  rw [heq]
  have H := hp.smul hd.star
  refine ⟨H.differentiableAt, fun h => ?_⟩
  refine (congrArg (fun L : ℍ →L[ℝ] ℍ => L h) H.fderiv).trans ?_
  norm_num [Function.comp_def, z, ← pow_mul, zpow_neg, innerSL_apply_apply]
  simp only [inner_sub_left, ← neg_smul]
  congr 2
  ring

lemma basis_expand (z : ℍ) : ∑ i, ⟪z, e i⟫ • e i = z := by
  ext <;> simp [e_eq, Fin.sum_univ_four, Quaternion.inner_def, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  · change z.re + z.imI * 0 + z.imJ * 0 + z.imK * 0 = _
    simp
  · change z.imI * 1 + z.imJ * 0 + z.imK * 0 = _
    simp
  · change z.imI * 0 + z.imJ * 1 + z.imK * 0 = _
    simp
  · change z.imI * 0 + z.imJ * 0 + z.imK * 1 = _
    simp

lemma basis_star (i : Fin 4) : star (e i) * e i = 1 := by
  rw [Quaternion.star_mul_self]
  suffices Quaternion.normSq (e i) = 1 by rw [this, Quaternion.coe_one]
  rw [Quaternion.normSq_def']
  fin_cases i <;>
    first | change (1 : ℝ)^2 + 0^2 + 0^2 + 0^2 = 1; norm_num
          | change (0 : ℝ)^2 + 1^2 + 0^2 + 0^2 = 1; norm_num
          | change (0 : ℝ)^2 + 0^2 + 1^2 + 0^2 = 1; norm_num
          | change (0 : ℝ)^2 + 0^2 + 0^2 + 1^2 = 1; norm_num

lemma kernel_right {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    rightFueter (fun x => kernelTerm x m) q = 0 := by
  let z := q - (m : ℍ)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)
  have hb (i : Fin 4) :
      ((-4 * ⟪z, e i⟫ / ‖z‖ ^ 6) • star z) * e i =
        (-4 / ‖z‖ ^ 6) • (star z * (⟪z, e i⟫ • e i)) := by
    rw [Algebra.mul_smul_comm, smul_smul, Algebra.smul_mul_assoc]
    congr 1
    ring
  unfold rightFueter
  simp_rw [(kernel_deriv hq).2, add_mul, Finset.sum_add_distrib]
  change (∑ i, ((‖z‖ ^ 4)⁻¹ • star (e i)) * e i) +
    (∑ i, ((-4 * ⟪z, e i⟫ / ‖z‖ ^ 6) • star z) * e i) = 0
  simp_rw [hb, Algebra.smul_mul_assoc, basis_star, ← Finset.smul_sum, ← Finset.mul_sum,
    basis_expand, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((‖z‖ * ‖z‖ : ℝ) : ℍ) = (‖z‖ * ‖z‖) • (1 : ℍ) by simp [Algebra.smul_def],
    smul_smul, show (4 • (1 : ℍ)) = (4 : ℝ) • (1 : ℍ) by norm_num [Algebra.smul_def]; rfl,
    smul_smul, ← add_smul]
  convert zero_smul ℝ (1 : ℍ) using 2
  field_simp
  ring

lemma norm_kernel_deriv {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    ‖fderiv ℝ (fun x => kernelTerm x m) q‖ ≤ 5 / ‖q - m‖ ^ 4 := by
  let z := q - (m : ℍ)
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [(kernel_deriv hq).2]
  refine (norm_add_le ..).trans ?_
  change ‖(‖z‖ ^ 4)⁻¹ • star h‖ + ‖(-4 * ⟪z, h⟫ / ‖z‖ ^ 6) • star z‖ ≤ _
  rw [norm_smul, norm_smul, Quaternion.norm_star, Quaternion.norm_star, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_div, abs_mul,
    abs_of_nonneg (pow_nonneg hz.le _)]
  rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc
    _ ≤ (‖z‖ ^ 4)⁻¹ * ‖h‖ + (4 * (‖z‖ * ‖h‖) / ‖z‖ ^ 6) * ‖z‖ := by
      gcongr
      exact abs_real_inner_le_norm z h
    _ = 5 / ‖z‖ ^ 4 * ‖h‖ := by field_simp; ring

lemma summable_shift_inv (q : ℍ) (k : ℕ) (hk : 1 < k) :
    Summable fun m : ℤ => (‖q - m‖ ^ k)⁻¹ := by
  apply ((summable_int_inv k hk).mul_left (2 ^ k)).of_norm_bounded_eventually
  filter_upwards [tendsto_norm_int.eventually_ge_atTop (2 * ‖q‖ + 1)] with m hm
  have ht := norm_sub_norm_le (m : ℍ) q
  rw [norm_sub_rev] at ht
  have hp : 0 < ‖q - m‖ := by linarith [norm_nonneg q]
  have hm' : 0 < ‖(m : ℍ)‖ := by linarith [norm_nonneg q]
  have h : ‖(m : ℍ)‖ ≤ 2 * ‖q - m‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp
  simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) h k

lemma lattice_closed (S : Set ℤ) : IsClosed ((fun m : ℤ => (m : ℍ)) '' S) := by
  have he : Topology.IsClosedEmbedding (fun m : ℤ => (m : ℍ)) := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one
    intro m n h
    rw [dist_eq_norm, ← Int.cast_sub, norm_int, Int.cast_sub]
    exact Int.pairwise_one_le_dist h
  exact he.isClosedMap S (isClosed_discrete S)

def kernelOn (S : Set ℤ) (q : ℍ) : ℍ := ∑' m : S, kernelTerm q m

lemma exists_separation {S : Set ℤ} {q : ℍ} (hq : ∀ m ∈ S, q ≠ (m : ℍ)) :
    ∃ d > 0, ∀ m : S, d ≤ ‖q - (m : ℍ)‖ := by
  have hn : q ∈ ((fun m : ℤ => (m : ℍ)) '' S)ᶜ := by
    rintro ⟨m, hm, rfl⟩
    exact hq _ hm rfl
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (lattice_closed S).isOpen_compl q hn
  refine ⟨d, hd, fun m => le_of_not_gt fun h => ?_⟩
  have hm : (m : ℍ) ∈ Metric.ball q d := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact hball hm ⟨m, m.property, rfl⟩

lemma kernel_separation_bound {S : Set ℤ} {q : ℍ} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ m : S, d ≤ ‖q - (m : ℍ)‖) {x : ℍ} (hx : x ∈ Metric.ball q (d / 2))
    (m : S) : x ≠ ((m : ℤ) : ℍ) ∧ ‖q - (m : ℍ)‖ ≤ 2 * ‖x - (m : ℍ)‖ := by
  have H := dist_triangle q x (m : ℍ)
  simp only [dist_eq_norm] at H
  have hx' : ‖q - x‖ < d / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev x q] using hx
  constructor
  · rintro rfl
    linarith [hdist m]
  · linarith [hdist m]

lemma kernel_bound_on_ball {S : Set ℤ} {q : ℍ} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ m : S, d ≤ ‖q - (m : ℍ)‖) {x : ℍ} (hx : x ∈ Metric.ball q (d / 2))
    (m : S) : ‖fderiv ℝ (fun y => kernelTerm y m) x‖ ≤ 80 * (‖q - (m : ℍ)‖ ^ 4)⁻¹ := by
  obtain ⟨hne, hle⟩ := kernel_separation_bound hd hdist hx m
  refine (norm_kernel_deriv hne).trans ?_
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpos' := hd.trans_le (hdist m)
  field_simp
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hle 4]

/-- The subseries over any set of integer poles satisfies the right Fueter equation
off that set. On the chosen ball, the distances to all its poles fall by at most
a factor of two. -/
lemma regular_kernelOn {S : Set ℤ} {q : ℍ} (hq : ∀ m ∈ S, q ≠ (m : ℍ)) :
    DifferentiableAt ℝ (kernelOn S) q ∧ rightFueter (kernelOn S) q = 0 := by
  obtain ⟨d, hd, hdist⟩ := exists_separation hq
  let B := Metric.ball q (d / 2)
  have hqB : q ∈ B := Metric.mem_ball_self (by positivity)
  let D := fun (m : S) x => fderiv ℝ (fun y => kernelTerm y m) x
  let M := fun m : S => 80 * (‖q - (m : ℍ)‖ ^ 4)⁻¹
  have hM : Summable M := ((summable_shift_inv q 4 (by decide)).subtype S).mul_left 80
  have hbound (m : S) x (hx : x ∈ B) : ‖D m x‖ ≤ M m := kernel_bound_on_ball hd hdist hx m
  have hsum : Summable (fun m : S => D m q) :=
    Summable.of_norm_bounded (f := fun m : S => D m q) (g := M) hM (fun m => hbound m q hqB)
  have H := hasFDerivAt_tsum_of_isPreconnected (f := fun (m : S) y => kernelTerm y m)
    (f' := D) hM Metric.isOpen_ball
    (convex_ball q (d / 2)).isPreconnected
    (fun (m : S) x hx => (kernel_deriv (kernel_separation_bound hd hdist hx m).1).1.hasFDerivAt)
    hbound hqB ((summable_kernel q).subtype S) hqB
  refine ⟨H.differentiableAt, ?_⟩
  unfold rightFueter
  rw [show fderiv ℝ (kernelOn S) q = _ from H.fderiv]
  let L (i : Fin 4) : (ℍ →L[ℝ] ℍ) →L[ℝ] ℍ :=
    ((ContinuousLinearMap.mul ℝ ℍ).flip (e i)).comp
      (ContinuousLinearMap.apply ℝ ℍ (e i))
  have hi (i : Fin 4) : HasSum (fun m : S => D m q (e i) * e i)
      ((∑' m : S, D m q) (e i) * e i) := (L i).hasSum hsum.hasSum
  have ht := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [show (fun m : S => ∑ i, D m q (e i) * e i) = 0 from
    funext fun m => kernel_right (hq m m.property)] at ht
  exact ht.unique (hasSum_zero (β := S))

lemma kernelOn_univ : kernelOn univ = periodicKernel := by
  funext q
  exact (Equiv.Set.univ ℤ).tsum_eq (kernelTerm q)

lemma periodic_regular {q : ℍ} (hq : ∀ m : ℤ, q ≠ (m : ℍ)) :
    DifferentiableAt ℝ periodicKernel q ∧ rightFueter periodicKernel q = 0 := by
  rw [← kernelOn_univ]
  exact regular_kernelOn fun m _ => hq m

def rest (m : ℤ) := kernelOn (({m} : Finset ℤ) : Set ℤ)ᶜ

lemma periodic_split (m : ℤ) (q : ℍ) : periodicKernel q = kernelTerm q m + rest m q := by
  unfold periodicKernel
  rw [← (summable_kernel q).sum_add_tsum_subtype_compl {m}, Finset.sum_singleton]
  rfl

lemma rest_continuousAt {m : ℤ} {q : ℍ} (hq : ∀ n : ℤ, n ≠ m → q ≠ (n : ℍ)) :
    ContinuousAt (rest m) q := by
  apply (regular_kernelOn (S := (({m} : Finset ℤ) : Set ℤ)ᶜ) ?_).1.continuousAt
  simpa only [Finset.coe_singleton, mem_compl_iff, mem_singleton_iff] using hq

local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

abbrev UnitSphere := Metric.sphere (0 : ℍ) 1

abbrev σ : Measure UnitSphere := (volume : Measure ℍ).toSphere

lemma mass_pos : 0 < σ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne' (measure_ne_top _ _)

lemma coord_volume : MeasurePreserving coord volume volume :=
  Quaternion.linearIsometryEquivTuple.symm.measurePreserving.comp (PiLp.volume_preserving_toLp _)

lemma norm_unit (u : UnitSphere) : ‖(u : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

lemma central_term (m : ℤ) {r : ℝ} (hr : 0 < r) (u : UnitSphere) :
    r ^ 3 • (kernelTerm ((m : ℍ) + r • (u : ℍ)) m * (u : ℍ)) = 1 := by
  rw [kernelTerm, add_sub_cancel_left, norm_smul, norm_unit, mul_one, Real.norm_eq_abs,
    abs_of_pos hr, Quaternion.star_smul, smul_smul, Algebra.smul_mul_assoc, smul_smul,
    Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_unit, one_mul,
    Quaternion.coe_one]
  rw [show r ^ 3 * ((r ^ 4)⁻¹ * r) = 1 by field_simp, one_smul]

def regularIntegrand (m : ℤ) (f : ℍ → ℍ) (r : ℝ) (u : UnitSphere) : ℍ :=
  let x := (m : ℍ) + r • (u : ℍ)
  (1 + r ^ 3 • (rest m x * (u : ℍ))) * f x

lemma integer_flux_eq (m : ℤ) (f : ℍ → ℍ) {r : ℝ} (hr : 0 < r) :
    pairedFlux f m r = (σ.real univ)⁻¹ • ∫ u, regularIntegrand m f r u ∂σ := by
  unfold pairedFlux
  change (r ^ 3 / σ.real univ) • _ = _
  rw [div_eq_inv_mul, ← smul_smul, ← integral_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [periodic_split m, add_mul, ← Algebra.smul_mul_assoc, smul_add, central_term m hr u]
  rfl

lemma integer_flux_limit {P : Finset ℍ} {f : ℍ → ℍ} (hp : ∀ m : ℤ, (m : ℍ) ∉ P)
    (hf : ∀ x : ℍ, x ∉ P → DifferentiableAt ℝ f x) (m : ℤ) :
    Tendsto (pairedFlux f m) (𝓝[>] 0) (𝓝 (f m)) := by
  let U := (P : Set ℍ)ᶜ ∩ ((fun n : ℤ => (n : ℍ)) '' ({m}ᶜ : Set ℤ))ᶜ
  have hU : IsOpen U := P.finite_toSet.isClosed.isOpen_compl.inter (lattice_closed _).isOpen_compl
  have hm : (m : ℍ) ∈ U := by
    refine ⟨hp m, ?_⟩
    rintro ⟨n, hn, h⟩
    apply hn
    apply Set.mem_singleton_iff.mpr
    have he := congrArg (fun z : ℍ => z.re) h
    simpa only [← Quaternion.coe_intCast, Quaternion.re_coe, Int.cast_inj] using he
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU (m : ℍ) hm
  let I := Icc (-(d/2)) (d/2)
  let X (p : I × UnitSphere) : ℍ := (m : ℍ) + (p.1 : ℝ) • (p.2 : ℍ)
  have hc : Continuous X := by unfold X; fun_prop
  have hmem (p : I × UnitSphere) : X p ∈ U := by
    apply hball
    have hh := p.1.property
    change -(d/2) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ d/2 at hh
    simpa [X, Metric.mem_ball, dist_eq_norm, norm_smul, norm_unit, Real.norm_eq_abs] using
      (abs_le.mpr hh).trans_lt (by linarith : d/2 < d)
  have hrest : Continuous (fun p => rest m (X p)) := continuous_iff_continuousAt.mpr fun p =>
    (rest_continuousAt (fun n hn he => (hmem p).2 ⟨n, hn, he.symm⟩)).comp hc.continuousAt
  have hfun : Continuous (fun p => f (X p)) := continuous_iff_continuousAt.mpr fun p =>
    (hf _ (hmem p).1).continuousAt.comp hc.continuousAt
  have hint : Continuous (fun p : I × UnitSphere => regularIntegrand m f p.1 p.2) := by
    change Continuous (fun p : I × UnitSphere =>
      (1 + (p.1 : ℝ)^3 • (rest m (X p) * (p.2 : ℍ))) * f (X p))
    exact (continuous_const.add (((continuous_subtype_val.comp continuous_fst).pow 3).smul
      (hrest.mul (continuous_subtype_val.comp continuous_snd)))).mul hfun
  have hl : ContinuousOn (fun r : ℝ => ∫ u, regularIntegrand m f r u ∂σ) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : I => ∫ u, regularIntegrand m f r u ∂σ)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := σ)
        (f := fun (r : I) (u : UnitSphere) => regularIntegrand m f r u) hint
        (s := univ) isCompact_univ)
  have hi : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith : -(d/2) < 0) (by linarith)
  have ht := (continuousAt_const (y := (σ.real univ)⁻¹)).smul (hl.continuousAt hi)
  have ht' := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hv : (σ.real univ)⁻¹ • (∫ u, regularIntegrand m f 0 u ∂σ) = f m := by
    simp only [regularIntegrand, zero_pow (by decide : 3 ≠ 0), zero_smul, add_zero, one_mul,
      integral_const, smul_smul, inv_mul_cancel₀ mass_pos.ne', one_smul]
  change Tendsto _ _ (𝓝 ((σ.real univ)⁻¹ • (∫ u, regularIntegrand m f 0 u ∂σ))) at ht'
  rw [hv] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using (integer_flux_eq m f hr).symm

lemma integral_polar (H : ℍ → ℍ) (hH : Integrable H) :
    (∫ x, H x) = ∫ r in Ioi (0 : ℝ), r ^ 3 • ∫ u : UnitSphere, H (r • (u : ℍ)) ∂σ := by
  let J := homeomorphUnitSphereProd ℍ
  let P (p : UnitSphere × Ioi (0 : ℝ)) := H (J.symm p)
  let μ := (volume : Measure ℍ).comap (Subtype.val : ({(0 : ℍ)}ᶜ : Set ℍ) → ℍ)
  have hm := (volume : Measure ℍ).measurePreserving_homeomorphUnitSphereProd
  have he : P ∘ J = H ∘ Subtype.val := funext fun x => by simp [P]
  have hP : Integrable P (σ.prod (Measure.volumeIoiPow (Module.finrank ℝ ℍ - 1))) := by
    rw [← hm.integrable_comp_emb J.measurableEmbedding, he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hH.integrableOn
  calc
    (∫ x, H x) = ∫ x, H x.val ∂μ := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
    _ = ∫ p, P p ∂σ.prod (Measure.volumeIoiPow (Module.finrank ℝ ℍ - 1)) := by
      change (∫ x, (H ∘ Subtype.val) x ∂μ) = _
      rw [← he]
      exact hm.integral_comp J.measurableEmbedding P
    _ = ∫ r : Ioi (0 : ℝ), ∫ u : UnitSphere, H (r.val • (u : ℍ)) ∂σ
          ∂Measure.volumeIoiPow 3 := by
      simpa only [P, J, homeomorphUnitSphereProd_symm_apply_coe, Quaternion.finrank_eq_four]
        using integral_prod_symm P hP
    _ = _ := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ 3) • ∫ u : UnitSphere, H (r • (u : ℍ)) ∂σ)]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change (r ^ 3).toNNReal • _ = r ^ 3 • _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _)]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

def sphereFlux (g f : ℍ → ℍ) (a : ℍ) (r : ℝ) : ℍ :=
  r ^ 3 • ∫ u : UnitSphere, g (a + r • (u : ℍ)) * (u : ℍ) * f (a + r • (u : ℍ)) ∂σ

lemma paired_eq (f : ℍ → ℍ) (a : ℍ) (r : ℝ) :
    pairedFlux f a r = (σ.real univ)⁻¹ • sphereFlux periodicKernel f a r := by
  unfold pairedFlux sphereFlux
  change (r ^ 3 / σ.real univ) • _ = _
  rw [div_eq_inv_mul, smul_smul]

def shellDensity (g f : ℍ → ℍ) (a : ℍ) (w : ℝ → ℝ) (x : ℍ) : ℍ :=
  w ‖x - a‖ • (g x * (‖x - a‖⁻¹ • (x - a)) * f x)

lemma integral_shellDensity (g f : ℍ → ℍ) (a : ℍ) (w : ℝ → ℝ)
    (hi : Integrable (shellDensity g f a w)) :
    (∫ x, shellDensity g f a w x) = ∫ r in Ioi (0 : ℝ), w r • sphereFlux g f a r := by
  let H := shellDensity g f a w
  change (∫ x, H x) = _
  rw [← integral_add_left_eq_self H a]
  have ht := (measurePreserving_add_left (volume : Measure ℍ) a).integrable_comp_of_integrable hi
  rw [integral_polar (fun x => H (a + x)) ht]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  have he (u : UnitSphere) : H (a + r • (u : ℍ)) =
      w r • (g (a + r • (u : ℍ)) * (u : ℍ) * f (a + r • (u : ℍ))) := by
    simp [H, shellDensity, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      smul_smul, hr.ne']
  simp_rw [he, integral_smul, sphereFlux, smul_comm (r ^ 3) (w r)]

def cut (a : ℍ) (r s : ℝ) (x : ℍ) : ℝ :=
  1 - Real.smoothTransition ((‖x - a‖ - r) / s)

def weight (r s t : ℝ) : ℝ := deriv Real.smoothTransition ((t - r) / s) / s

lemma cut_inner {a x : ℍ} {r s : ℝ} (hs : 0 < s) (h : ‖x - a‖ ≤ r) :
    cut a r s x = 1 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hs.le), sub_zero]

lemma cut_outer {a x : ℍ} {r s : ℝ} (hs : 0 < s) (h : r + s ≤ ‖x - a‖) :
    cut a r s x = 0 := by
  rw [cut, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hs).mpr (by linarith)), sub_self]

lemma weight_cont (r s : ℝ) : Continuous (weight r s) := by
  have hc := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  unfold weight
  fun_prop

lemma weight_zero {r s t : ℝ} (hs : 0 < s) (ht : t < r ∨ r + s < t) : weight r s t = 0 := by
  unfold weight
  rcases ht with ht | ht
  · have h : (t - r) / s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr ht) hs
    have H : Real.smoothTransition =ᶠ[𝓝 ((t-r)/s)] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun _ hz => Real.smoothTransition.zero_of_nonpos hz.le
    rw [H.deriv_eq, deriv_const, zero_div]
  · have h : 1 < (t - r) / s := (lt_div_iff₀ hs).mpr (by linarith)
    have H : Real.smoothTransition =ᶠ[𝓝 ((t-r)/s)] fun _ => 1 :=
      (eventually_gt_nhds h).mono fun _ hz => Real.smoothTransition.one_of_one_le hz.le
    rw [H.deriv_eq, deriv_const, zero_div]

lemma norm_sub_deriv {x a : ℍ} (hx : x ≠ a) :
    HasFDerivAt (fun y : ℍ => ‖y - a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have he := h.norm_sq.sqrt (pow_ne_zero _ hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at he
  apply he.congr_fderiv
  ext y
  simp [innerSL_apply_apply]
  ring

lemma cut_deriv (a : ℍ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℍ) :
    HasFDerivAt (cut a r s) (-(weight r s ‖x-a‖) • innerSL ℝ (‖x-a‖⁻¹ • (x-a))) x := by
  by_cases hx : x = a
  · subst x
    have h : cut a r s =ᶠ[𝓝 a] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds a hr] with y hy using cut_inner hs (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le)
    simpa using h.hasFDerivAt_iff.mpr (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) a)
  have h := ((norm_sub_deriv hx).sub_const r).mul_const s⁻¹
  have hstep := (Real.smoothTransition.contDiff (n := 1)).differentiable_one
  have H := (hstep ((‖x-a‖-r)*s⁻¹)).hasDerivAt.comp_hasFDerivAt x h
  unfold cut
  simp only [div_eq_mul_inv]
  apply (H.const_sub 1).congr_fderiv
  ext y
  simp [weight, innerSL_apply_apply, div_eq_mul_inv]
  ring

lemma weight_mass (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ t in r..r+s, weight r s t) = 1 := by
  let F (t : ℝ) := Real.smoothTransition ((t-r)/s)
  have hd (t : ℝ) : HasDerivAt F (weight r s t) t := by
    have hh := ((Real.smoothTransition.contDiff (n := 1)).differentiable_one ((t-r)/s)).hasDerivAt
    simpa [F, weight, Function.comp_def, div_eq_mul_inv] using
      hh.comp t (((hasDerivAt_id t).sub_const r).div_const s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((weight_cont r s).intervalIntegrable ..)]
  simp [F, hs.ne']

lemma integral_div_zero (V : Fin 4 → (Fin 4 → ℝ) → ℍ) (F : (Fin 4 → ℝ) → ℍ)
    (hc : ∀ i, HasCompactSupport (V i)) (hd : ∀ i, Differentiable ℝ (V i))
    (hdiv : ∀ x, ∑ i, fderiv ℝ (V i) x (Pi.single i 1) = F x) (hi : Integrable F) :
    (∫ x, F x) = 0 := by
  let K := ⋃ i, tsupport (V i)
  have hK : IsCompact K := isCompact_iUnion hc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  let b := |R| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hout (i : Fin 4) (x : Fin 4 → ℝ) (hx : b ≤ ‖x‖) : x ∉ tsupport (V i) := by
    intro h
    have H := hR (mem_iUnion_of_mem i h)
    rw [Metric.mem_ball, dist_zero_right] at H
    dsimp [b] at hx
    linarith [le_abs_self R]
  let lo := fun _ : Fin 4 => -b
  let up := fun _ : Fin 4 => b
  have hle : lo ≤ up := fun _ => neg_le_self hb.le
  have h := integral_divergence_of_hasFDerivAt_off_countable' lo up hle V
    (fun i => fderiv ℝ (V i)) ∅ countable_empty (fun i => (hd i).continuous.continuousOn)
    (fun x _ i => (hd i x).hasFDerivAt) (by simpa only [hdiv] using hi.integrableOn)
  simp_rw [hdiv] at h
  have he (c : ℝ) (hc' : |c| = b) (i : Fin 4) (y : Fin 3 → ℝ) :
      V i (i.insertNth c y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    apply hout
    simpa only [Fin.insertNth_apply_same, Real.norm_eq_abs, hc'] using
      norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) c y) i
  have hp := he b (abs_of_pos hb)
  have hn := he (-b) (by rw [abs_neg, abs_of_pos hb])
  simp only [lo, up, hp, hn, integral_zero, sub_zero, Finset.sum_const_zero] at h
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hlarge : b ≤ ‖x‖ := by
      contrapose! hx
      have hh := (pi_norm_lt_iff hb).mp hx
      exact ⟨fun i => (abs_lt.mp (hh i)).1.le, fun i => (abs_lt.mp (hh i)).2.le⟩
    rw [← hdiv]
    apply Finset.sum_eq_zero
    intro i _
    rw [fderiv_of_notMem_tsupport ℝ (hout i x hlarge)]
    rfl)] at h

def gradient (A : ℍ →L[ℝ] ℝ) : ℍ := ∑ i, A (e i) • e i

lemma weighted_div {g f : ℍ → ℍ} {c : ℍ → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c (coord x))
    (hg : DifferentiableAt ℝ g (coord x)) (hf : DifferentiableAt ℝ f (coord x))
    (hg0 : rightFueter g (coord x) = 0) (hf0 : fueter f (coord x) = 0) :
    ∑ i, fderiv ℝ (fun y => c (coord y) • field g f i y) x (Pi.single i 1) =
      g (coord x) * gradient (fderiv ℝ c (coord x)) * f (coord x) := by
  have hc' := hc.hasFDerivAt.comp x coord.hasFDerivAt
  have h (i : Fin 4) :
      fderiv ℝ (fun y => c (coord y) • field g f i y) x (Pi.single i 1) =
        c (coord x) • fderiv ℝ (field g f i) x (Pi.single i 1) +
        fderiv ℝ c (coord x) (e i) • field g f i x := by
    have H := hc'.smul (field_deriv hg hf i).1.hasFDerivAt
    exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℍ => L (Pi.single i 1)) H.fderiv
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, field_div hg hf, hg0, hf0]
  simp [gradient, Finset.mul_sum, Finset.sum_mul, field, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc]

/-- Integrating the product rule against a compactly supported scalar cutoff
requires differentiability of the two factors only on its closed support. -/
lemma integral_weighted_zero {g f : ℍ → ℍ} {c : ℍ → ℝ} (hc : Differentiable ℝ c)
    (hcomp : HasCompactSupport c)
    (hreg : ∀ q ∈ tsupport c, (DifferentiableAt ℝ g q ∧ rightFueter g q = 0) ∧
      (DifferentiableAt ℝ f q ∧ fueter f q = 0))
    (hi : Integrable fun q => g q * gradient (fderiv ℝ c q) * f q) :
    (∫ q, g q * gradient (fderiv ℝ c q) * f q) = 0 := by
  let V := fun i y => c (coord y) • field g f i y
  let F := fun q => g q * gradient (fderiv ℝ c q) * f q
  rw [← coord_volume.integral_comp coord.toHomeomorph.measurableEmbedding F]
  have hzero (x : Fin 4 → ℝ) (hx : coord x ∉ tsupport c) (i) :
      V i =ᶠ[𝓝 x] 0 := by
    have he := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
      (coord.continuous.continuousAt (x := x)).tendsto
    filter_upwards [he] with y hy
    change c (coord y) = 0 at hy
    simp [V, hy]
  apply integral_div_zero V
  · intro i
    exact (hcomp.comp_homeomorph coord.toHomeomorph).smul_right
  · intro i x
    by_cases hx : coord x ∈ tsupport c
    · obtain ⟨hg, hf⟩ := hreg _ hx
      exact ((hc _).comp x coord.differentiableAt).smul (field_deriv hg.1 hf.1 i).1
    · exact (hzero x hx i).differentiableAt_iff.mpr (differentiableAt_const 0)
  · intro x
    by_cases hx : coord x ∈ tsupport c
    · obtain ⟨hg, hf⟩ := hreg _ hx
      exact weighted_div (hc _) hg.1 hf.1 hg.2 hf.2
    · have hD (i) : fderiv ℝ (V i) x = 0 := by
        rw [(hzero x hx i).fderiv_eq]
        exact fderiv_const_apply ..
      simp [F, hD, fderiv_of_notMem_tsupport ℝ hx, gradient]
  · exact coord_volume.integrable_comp_of_integrable hi

def density (g f : ℍ → ℍ) (c : ℍ → ℝ) (x : ℍ) : ℍ :=
  g x * gradient (fderiv ℝ c x) * f x

lemma density_sub (g f : ℍ → ℍ) {c d : ℍ → ℝ} (hc : Differentiable ℝ c)
    (hd : Differentiable ℝ d) : density g f (c - d) = density g f c - density g f d := by
  funext x
  simp [density, gradient, fderiv_sub (hc x) (hd x), Finset.sum_sub_distrib,
    sub_smul, mul_sub, sub_mul]

lemma density_cut (g f : ℍ → ℍ) (a : ℍ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    density g f (cut a r s) = -shellDensity g f a (weight r s) := by
  funext x
  rw [density, (cut_deriv a hr hs x).fderiv]
  unfold gradient
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, mul_smul,
    ← Finset.smul_sum, basis_expand]
  simp [shellDensity, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

lemma cut_compact (a : ℍ) {r s : ℝ} (hs : 0 < s) : HasCompactSupport (cut a r s) := by
  apply (isCompact_closedBall a (r+s)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! h
  exact hx (cut_outer hs (le_of_lt (by simpa only [Metric.mem_closedBall, dist_eq_norm,
    not_le] using h)))

lemma cut_inner_near {a x : ℍ} {r s : ℝ} (hs : 0 < s) (h : ‖x - a‖ < r) :
    cut a r s =ᶠ[𝓝 x] fun _ => 1 := by
  have H := (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h
  filter_upwards [H] with y hy using cut_inner hs (le_of_lt hy)

lemma cut_outer_near {a x : ℍ} {r s : ℝ} (hs : 0 < s) (h : r+s < ‖x - a‖) :
    cut a r s =ᶠ[𝓝 x] 0 := by
  have H := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h
  filter_upwards [H] with y hy using cut_outer hs (le_of_lt hy)

lemma shell_integrable {g f : ℍ → ℍ} {a : ℍ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (H : ∀ x, ‖x-a‖ ∈ Icc r (r+s) → ContinuousAt g x ∧ ContinuousAt f x) :
    Integrable (shellDensity g f a (weight r s)) := by
  let V := shellDensity g f a (weight r s)
  have he {x} (hx : ‖x-a‖ ∉ Icc r (r+s)) : V x = 0 := by
    have hh : ‖x-a‖ < r ∨ r+s < ‖x-a‖ := by simpa only [mem_Icc, not_and_or, not_le] using hx
    simp [V, shellDensity, weight_zero hs hh]
  have hclosed : IsClosed {x : ℍ | ‖x-a‖ ∈ Icc r (r+s)} :=
    isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  have ht : tsupport V ⊆ {x : ℍ | ‖x-a‖ ∈ Icc r (r+s)} :=
    closure_minimal (fun x hx => by by_contra hh; exact hx (he hh)) hclosed
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_of_tsupport
    intro x hx
    obtain ⟨hg, hf⟩ := H x (ht hx)
    have hne : ‖x-a‖ ≠ 0 := (hr.trans_le (ht hx).1).ne'
    unfold shellDensity
    have hw := (weight_cont r s).continuousAt.comp
      ((continuous_id.sub (continuous_const (y := a))).norm.continuousAt (x := x))
    exact hw.smul ((hg.mul (((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hne).smul
      (continuous_id.sub continuous_const).continuousAt)).mul hf)
  · exact (isCompact_closedBall a (r+s)).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
      (show dist x a ≤ r+s by rw [dist_eq_norm]; exact (ht hx).2)

def average (F : ℝ → ℍ) (r s : ℝ) : ℍ := ∫ t in r..r+s, weight r s t • F t

lemma integral_density_cut {g f : ℍ → ℍ} {a : ℍ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (H : ∀ x, ‖x-a‖ ∈ Icc r (r+s) → ContinuousAt g x ∧ ContinuousAt f x) :
    (∫ x, density g f (cut a r s) x) = -average (sphereFlux g f a) r s := by
  rw [density_cut g f a hr hs]
  simp only [Pi.neg_apply, integral_neg, neg_inj]
  rw [integral_shellDensity _ _ _ _ (shell_integrable hr hs H), average,
    intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t ht => hr.trans_le ht.1)
  intro t ht
  have hh : t < r ∨ r+s < t := by simpa only [mem_Icc, not_and_or, not_le] using ht.2
  simp [weight_zero hs hh]

lemma continuousOn_sphereFlux {g f : ℍ → ℍ} {a : ℍ} {r b : ℝ} (hr : 0 ≤ r)
    (H : ∀ x, ‖x-a‖ ∈ Icc r b → ContinuousAt g x ∧ ContinuousAt f x) :
    ContinuousOn (sphereFlux g f a) (Icc r b) := by
  let I := Icc r b
  let X (p : I × UnitSphere) := a + (p.1 : ℝ) • (p.2 : ℍ)
  have hx : Continuous X := by unfold X; fun_prop
  have hh (p : I × UnitSphere) : ‖X p - a‖ ∈ I := by
    have h := p.1.property
    simp [X, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.trans h.1)]
  have hg : Continuous (g ∘ X) := continuous_iff_continuousAt.mpr fun p =>
    (H _ (hh p)).1.comp hx.continuousAt
  have hf : Continuous (f ∘ X) := continuous_iff_continuousAt.mpr fun p =>
    (H _ (hh p)).2.comp hx.continuousAt
  have hc := (hg.mul (continuous_subtype_val.comp continuous_snd)).mul hf
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => (t : ℝ)^3 • ∫ u : UnitSphere, g (a + (t : ℝ) • (u : ℍ)) *
    (u : ℍ) * f (a + (t : ℝ) • (u : ℍ)) ∂σ)
  apply (continuous_subtype_val.pow 3).smul
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := σ)
      (f := fun (t : I) (u : UnitSphere) => g (X (t,u)) * (u : ℍ) * f (X (t,u))) hc
      (s := univ) isCompact_univ)

lemma average_close {F : ℝ → ℍ} {r s ε : ℝ} (hs : 0 < s)
    (hF : ContinuousOn F (Icc r (r+s))) (hε : ∀ t ∈ Icc r (r+s), ‖F t - F r‖ ≤ ε) :
    ‖average F r s - F r‖ ≤ ε := by
  have hab : r ≤ r+s := by linarith
  have hw := (weight_cont r s).continuousOn (s := Icc r (r+s))
  have hpos t : 0 ≤ weight r s t := div_nonneg Real.smoothTransition.monotone.deriv_nonneg hs.le
  let A := fun t => weight r s t • (F t - F r)
  have hc : ContinuousOn A (Icc r (r+s)) := hw.smul (hF.sub continuousOn_const)
  have heq : average F r s - F r = ∫ t in r..r+s, A t := by
    have h1 : IntervalIntegrable (fun t => weight r s t • F t) volume r (r+s) :=
      (hw.smul hF).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t => weight r s t • F r) volume r (r+s) :=
      (hw.smul continuousOn_const).intervalIntegrable_of_Icc hab
    simp only [A, smul_sub, average]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_smul_const,
      weight_mass r hs, one_smul]
  rw [heq]
  calc
    _ ≤ ∫ t in r..r+s, ‖A t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in r..r+s, weight r s t * ε := by
      apply intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable_of_Icc hab)
        ((hw.mul continuousOn_const).intervalIntegrable_of_Icc hab)
      intro t ht
      simpa only [A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos t), Pi.mul_apply] using
        mul_le_mul_of_nonneg_left (hε t ht) (hpos t)
    _ = ε := by rw [intervalIntegral.integral_mul_const, weight_mass r hs, one_mul]

lemma tendsto_average {F : ℝ → ℍ} {r b : ℝ} (hb : r < b) (hc : ContinuousOn F (Icc r b)) :
    Tendsto (average F r) (𝓝[>] 0) (𝓝 (F r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hc r ⟨le_rfl, hb.le⟩) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show 0 < min δ (b-r) by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))] with s (hs : 0 < s) hsmall
  have hsub : Icc r (r+s) ⊆ Icc r b := Icc_subset_Icc_right (by linarith [(lt_min_iff.mp hsmall).2])
  rw [dist_eq_norm]
  refine (average_close hs (hc.mono hsub) (fun t ht => ?_)).trans_lt (half_lt_self hε)
  apply le_of_lt
  rw [← dist_eq_norm]
  apply hclose (hsub ht)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2, (lt_min_iff.mp hsmall).1]

def Regular (g f : ℍ → ℍ) (x : ℍ) : Prop :=
  (DifferentiableAt ℝ g x ∧ rightFueter g x = 0) ∧ (DifferentiableAt ℝ f x ∧ fueter f x = 0)

lemma Regular.cont {g f : ℍ → ℍ} {x : ℍ} (h : Regular g f x) :
    ContinuousAt g x ∧ ContinuousAt f x := ⟨h.1.1.continuousAt, h.2.1.continuousAt⟩

lemma density_sum {ι : Type*} (P : Finset ι) (g f : ℍ → ℍ) (c : ι → ℍ → ℝ)
    (hc : ∀ i ∈ P, Differentiable ℝ (c i)) (x : ℍ) :
    density g f (fun y => ∑ i ∈ P, c i y) x = ∑ i ∈ P, density g f (c i) x := by
  simp only [density, gradient, fderiv_fun_sum (fun i hi => hc i hi x),
    sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]

lemma compare_cuts (g f : ℍ → ℍ) (P : Finset ℍ) (c : ℍ → ℝ) (u : ℍ → ℍ → ℝ)
    (hc : Differentiable ℝ c) (hu : ∀ i ∈ P, Differentiable ℝ (u i))
    (hcc : HasCompactSupport c) (hcu : ∀ i ∈ P, HasCompactSupport (u i))
    (hci : Integrable (density g f c)) (hui : ∀ i ∈ P, Integrable (density g f (u i)))
    (hreg : ∀ x, Regular g f x ∨ c =ᶠ[𝓝 x] fun y => ∑ i ∈ P, u i y) :
    (∫ x, density g f c x) = ∑ i ∈ P, ∫ x, density g f (u i) x := by
  let v := fun y => ∑ i ∈ P, u i y
  have hdv : Differentiable ℝ v := Differentiable.fun_sum hu
  have hcv : HasCompactSupport v := by
    simpa only [v, ← Finset.sum_apply] using HasCompactSupport.finset_sum hcu
  have he (x : ℍ) : density g f (c-v) x = density g f c x - ∑ i ∈ P, density g f (u i) x := by
    rw [density_sub g f hc hdv]
    exact congrArg (density g f c x - ·) (density_sum P g f u hu x)
  have hsi := integrable_finsetSum P hui
  have hi : Integrable (density g f (c-v)) := (hci.sub hsi).congr (ae_of_all _ fun x => (he x).symm)
  have h := integral_weighted_zero (g := g) (f := f) (hc.sub hdv) (hcc.sub hcv)
    (fun x hx => (hreg x).resolve_right (fun h => (notMem_tsupport_iff_eventuallyEq.mpr
      (h.mono fun y hy => sub_eq_zero.mpr hy)) hx)) hi
  change (∫ x, density g f (c-v) x) = 0 at h
  simp_rw [he] at h
  rw [integral_sub hci hsi, integral_finsetSum _ hui, sub_eq_zero] at h
  exact h

/-- The outer spherical flux equals the sum of the inner fluxes. Subtract the
inner cutoffs from the outer one so that their difference vanishes near each
pole. Then send their common transition width to zero. -/
lemma sphere_balance {g f : ℍ → ℍ} (P : Finset ℍ) (a : ℍ) (R d : ℝ) (r : ℍ → ℝ)
    (hd : 0 < d) (hR : 0 < R) (hr : ∀ p ∈ P, 0 < r p)
    (hinside : ∀ p ∈ P, ‖p-a‖ + r p + d < R)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → r p + d < ‖q-p‖)
    (hreg : ∀ x, ‖x-a‖ < R+2*d → x ∉ P → Regular g f x) :
    sphereFlux g f a R = ∑ p ∈ P, sphereFlux g f p (r p) := by
  classical
  have h1 x (hx : ‖x-a‖ ∈ Icc R (R+d)) : Regular g f x := by
    apply hreg x (by linarith [hx.2])
    intro hxP
    linarith [hinside x hxP, hr x hxP, hx.1]
  have h2 p (hp : p ∈ P) x (hx : ‖x-p‖ ∈ Icc (r p) (r p+d)) : Regular g f x := by
    have H := dist_triangle x p a
    simp only [dist_eq_norm] at H
    apply hreg x (by linarith [hinside p hp, hx.2])
    intro hxP
    by_cases h : x = p
    · subst x
      simp only [sub_self, norm_zero] at hx
      exact (hr p hp).not_ge hx.1
    · exact (hsep p hp x hxP h).not_ge hx.2
  have hl := tendsto_average (show R < R+d by linarith)
    (continuousOn_sphereFlux hR.le (fun x hx => (h1 x hx).cont))
  have hl' := tendsto_finsetSum P (fun p hp => tendsto_average (show r p < r p+d by linarith)
    (continuousOn_sphereFlux (hr p hp).le (fun x hx => (h2 p hp x hx).cont)))
  apply tendsto_nhds_unique_of_eventuallyEq hl hl'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hd).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with s (hs : 0 < s) hsd
  have hco x (hx : ‖x-a‖ ∈ Icc R (R+s)) := (h1 x ⟨hx.1, by linarith [hx.2]⟩).cont
  have hcu p (hp : p ∈ P) x (hx : ‖x-p‖ ∈ Icc (r p) (r p+s)) :=
    (h2 p hp x ⟨hx.1, by linarith [hx.2]⟩).cont
  have h := compare_cuts g f P (cut a R s) (fun p => cut p (r p) s)
    (fun x => (cut_deriv a hR hs x).differentiableAt)
    (fun p hp x => (cut_deriv p (hr p hp) hs x).differentiableAt)
    (cut_compact a hs) (fun p _ => cut_compact p hs)
    (by rw [density_cut g f a hR hs]; exact (shell_integrable hR hs hco).neg)
    (fun p hp => by rw [density_cut g f p (hr p hp) hs]; exact (shell_integrable (hr p hp) hs (hcu p hp)).neg) ?_
  · rw [integral_density_cut hR hs hco] at h
    simpa only [Finset.sum_neg_distrib, neg_inj] using h.trans (Finset.sum_congr rfl
      (fun p hp => integral_density_cut (hr p hp) hs (hcu p hp)))
  · intro x
    by_cases h : x ∈ P
    · right
      have hh := cut_inner_near (a := a) (x := x) (r := R) hs
        (by linarith [hinside x h, hr x h])
      have hu : ∀ p ∈ P, cut p (r p) s =ᶠ[𝓝 x] fun _ => if x = p then 1 else 0 := by
        intro p hp
        by_cases he : x = p
        · subst p
          simpa using cut_inner_near (x := x) (a := x) hs (by simpa using hr x h)
        · simp only [if_neg he]
          exact (cut_outer_near (s := s) hs
            (by linarith [hsep p hp x h he] : r p + s < ‖x-p‖))
      filter_upwards [hh, (P.eventually_all.mpr hu)] with y hy hy'
      rw [hy, Finset.sum_congr rfl hy']
      simp [h]
    · by_cases hx : ‖x-a‖ < R+2*d
      · exact Or.inl (hreg x hx h)
      · right
        have hh := cut_outer_near (s := s) hs (by linarith : R+s < ‖x-a‖)
        have hu (p) (hp : p ∈ P) : cut p (r p) s =ᶠ[𝓝 x] 0 := by
          have H := dist_triangle x p a
          simp only [dist_eq_norm] at H
          apply cut_outer_near hs
          linarith [hinside p hp]
        filter_upwards [hh, P.eventually_all.mpr hu] with y hy hy'
        simp only [hy, Finset.sum_eq_zero (fun p hp => hy' p hp), Pi.zero_apply]

lemma isolated_flux {g f : ℍ → ℍ} {a : ℍ} {t : ℝ} (ht : 0 < t)
    (hreg : ∀ q, q ≠ a → ‖q-a‖ < 2*t → Regular g f q) :
    (fun r => sphereFlux g f a r) =ᶠ[𝓝[>] 0] fun _ => sphereFlux g f a t := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with r (hr : 0 < r) hrt
  let d := (t-r)/4
  have hd : 0 < d := by dsimp [d]; positivity
  have h := sphere_balance {a} a t d (fun _ => r) hd ht (fun _ _ => hr)
    (by intro p hp; simp only [Finset.mem_singleton] at hp; subst p; simp [d]; linarith)
    (by simp) (fun x hx hp => hreg x (by simpa using hp) (by dsimp [d] at hx; linarith))
  simpa only [Finset.sum_singleton] using h.symm

def Separated (P : Finset ℍ) (t : ℝ) : Prop :=
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → 4*t < ‖a-b‖) ∧ (∀ a ∈ P, ∀ m : ℤ, 4*t < ‖a-m‖)

lemma exists_radius (P : Finset ℍ) (hp : ∀ m : ℤ, (m : ℍ) ∉ P) :
    ∃ t > 0, Separated P t := by
  classical
  have h (a : ℍ) (ha : a ∈ P) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∀ b ∈ P, a ≠ b → 4*t < ‖a-b‖) ∧ ∀ m : ℤ, 4*t < ‖a-m‖ := by
    obtain ⟨d, hd, hdist⟩ := exists_separation (S := univ) (q := a)
      (fun m _ he => hp m (he ▸ ha))
    have hb (b : ℍ) (_ : b ∈ P) : ∀ᶠ t : ℝ in 𝓝[>] 0, a ≠ b → 4*t < ‖a-b‖ := by
      by_cases he : a = b
      · exact .of_forall fun _ h => (h he).elim
      have hh := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      filter_upwards [(eventually_lt_nhds (show 0 < ‖a-b‖/4 by positivity)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))] with t ht
      intro _
      linarith
    filter_upwards [P.eventually_all.mpr hb,
      (eventually_lt_nhds (show 0 < d/4 by positivity)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))] with t ht ht'
    exact ⟨ht, fun m => by have := hdist ⟨m, trivial⟩; dsimp at this; linarith⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (hpos.and (P.eventually_all.mpr h)).exists
  exact ⟨t, ht, fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩

lemma normalized_limit {P : Finset ℍ} {f : ℍ → ℍ} {t : ℝ} (ht : 0 < t)
    (hsep : Separated P t)
    (hf : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {a : ℍ} (ha : a ∈ P) :
    Tendsto (pairedFlux f a) (𝓝[>] 0) (𝓝 (pairedFlux f a t)) := by
  have he := isolated_flux (g := periodicKernel) (f := f) (a := a) ht (fun q hne hq => by
    have H (m : ℤ) : q ≠ (m : ℍ) := by
      rintro rfl
      rw [norm_sub_rev] at hq
      linarith [hsep.2 a ha m]
    refine ⟨periodic_regular H, hf q (fun h => ?_)⟩
    linarith [hsep.1 q h a ha hne])
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with r hr
  rw [paired_eq, paired_eq, hr]

lemma central_flux (m : ℤ) (f : ℍ → ℍ) {r : ℝ} (hr : 0 < r) :
    sphereFlux (fun x => kernelTerm x m) f m r = ∫ u : UnitSphere, f (m + r • (u : ℍ)) ∂σ := by
  rw [sphereFlux, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← Algebra.smul_mul_assoc, central_term m hr u, one_mul]

lemma mean_continuous {m : ℍ} {t : ℝ} (ht : 0 < t) {f : ℍ → ℍ}
    (hf : ∀ x, ‖x - m‖ ≤ t → ContinuousAt f x) :
    Tendsto (fun r : ℝ => ∫ u : UnitSphere, f (m + r • (u : ℍ)) ∂σ)
      (𝓝[>] 0) (𝓝 (σ.real univ • f m)) := by
  let I := Icc (-t) t
  let X (p : I × UnitSphere) := m + (p.1 : ℝ) • (p.2 : ℍ)
  have hc : Continuous X := by unfold X; fun_prop
  have hh (p : I × UnitSphere) : ‖X p - m‖ ≤ t := by
    simpa [X, norm_smul, Real.norm_eq_abs] using abs_le.mpr p.1.property
  have hfun : Continuous (f ∘ X) := continuous_iff_continuousAt.mpr fun p =>
    (hf _ (hh p)).comp hc.continuousAt
  have he : ContinuousOn (fun r : ℝ => ∫ u : UnitSphere, f (m + r • (u : ℍ)) ∂σ) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : I => ∫ u : UnitSphere, f (X (r,u)) ∂σ)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := σ)
        (f := fun (r : I) (u : UnitSphere) => f (X (r,u))) hfun (s := univ) isCompact_univ)
  have hh := he.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr ht) ht)
  simpa only [zero_smul, add_zero, integral_const] using
    (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

lemma central_value {P : Finset ℍ} {f : ℍ → ℍ} {t : ℝ} (m : ℤ) (ht : 0 < t)
    (hsep : Separated P t)
    (hf : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0) :
    sphereFlux (fun x => kernelTerm x m) f m t = σ.real univ • f m := by
  have hP (x : ℍ) (hx : ‖x-m‖ < 2*t) : x ∉ P := fun hp => by linarith [hsep.2 x hp m]
  have hl := isolated_flux (f := f) (a := (m : ℍ)) ht (fun x hne hx =>
    (show Regular (fun y => kernelTerm y m) f x from
      ⟨⟨(kernel_deriv hne).1, kernel_right hne⟩, hf x (hP x hx)⟩))
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (mean_continuous (m := (m : ℍ)) ht (fun x hx => (hf x (hP x (by linarith))).1.continuousAt))
  filter_upwards [hl, self_mem_nhdsWithin] with r he (hr : 0 < r)
  exact he.symm.trans (central_flux m f hr)

lemma small_at_infinity {P : Finset ℍ} {f : ℍ → ℍ} {C R : ℝ} {k : ℕ} (hk : 1 < k)
    (hf : ∀ q : ℍ, q ∉ P → R ≤ ‖q‖ → ‖f q‖ ≤ C / ‖q‖ ^ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ q : ℍ, q ∉ P → B ≤ ‖q‖ → ‖f q‖ ≤ ε := by
  refine ⟨max R (max 1 (C/ε)), ?_⟩
  intro q hq h
  obtain ⟨hR, h1, hC⟩ := (max_le_iff.mp h).imp_right max_le_iff.mp
  apply (hf q hq hR).trans
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le h1) _)).mpr
  calc
    C ≤ ‖q‖ * ε := (div_le_iff₀ hε).mp hC
    _ ≤ ‖q‖ ^ k * ε := mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by omega)) hε.le
    _ = _ := mul_comm ..

lemma outer_flux_limit {P : Finset ℍ} {f : ℍ → ℍ} (m : ℤ)
    (hf : ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ q : ℍ, q ∉ P → B ≤ ‖q‖ → ‖f q‖ ≤ ε) :
    Tendsto (sphereFlux (fun x => kernelTerm x m) f m) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (2 * σ.real univ)
  have hc : 0 < c := div_pos hε (mul_pos (by norm_num) mass_pos)
  obtain ⟨B,hB⟩ := hf c hc
  have hP (a : ℍ) (_ : a ∈ P) : ∀ᶠ r : ℝ in atTop, ‖a-m‖ < r := eventually_gt_atTop _
  filter_upwards [P.eventually_all.mpr hP, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (B + ‖(m : ℍ)‖)] with r hrad hr hlarge
  rw [dist_zero_right, central_flux m f hr]
  refine (norm_integral_le_of_norm_le_const (C := c) (ae_of_all _ fun u => ?_)).trans_lt ?_
  · let x := (m : ℍ) + r • (u : ℍ)
    have hx : ‖x - m‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hB x (fun hp => (hrad x hp).ne hx) (by linarith [norm_sub_le x (m : ℍ)])
  · calc
      c * σ.real univ = ε / 2 := by
        rw [show c = ε / 2 / σ.real univ from (div_div ..).symm, div_mul_cancel₀ _ mass_pos.ne']
      _ < ε := half_lt_self hε

lemma one_kernel_balance {P : Finset ℍ} {f : ℍ → ℍ} {t : ℝ} (ht : 0 < t)
    (hsep : Separated P t) (m : ℤ) (hp : (m : ℍ) ∉ P)
    (hf : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    (hinf : ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ q : ℍ, q ∉ P → B ≤ ‖q‖ → ‖f q‖ ≤ ε) :
    f m = -(∑ a ∈ P, (σ.real univ)⁻¹ • sphereFlux (fun x => kernelTerm x m) f a t) := by
  classical
  let S := insert (m : ℍ) P
  let g := fun x => kernelTerm x m
  have hpair (p) (hpS : p ∈ S) (q) (hqS : q ∈ S) (hne : q ≠ p) : t+t < ‖q-p‖ := by
    rcases Finset.mem_insert.mp hpS with h | h
    · subst p
      have hq : q ∈ P := (Finset.mem_insert.mp hqS).resolve_left hne
      linarith [hsep.2 q hq m]
    · rcases Finset.mem_insert.mp hqS with he | he
      · subst q
        rw [norm_sub_rev]
        linarith [hsep.2 p h m]
      · linarith [hsep.1 q he p h hne]
  have hev : sphereFlux g f m =ᶠ[atTop] fun _ => ∑ p ∈ S, sphereFlux g f p t := by
    have H (p : ℍ) (_ : p ∈ S) : ∀ᶠ R : ℝ in atTop, ‖p-m‖ + t + t < R := eventually_gt_atTop _
    filter_upwards [S.eventually_all.mpr H, eventually_gt_atTop (0 : ℝ)] with R hR hpos
    apply sphere_balance S m R t (fun _ => t) ht hpos (fun _ _ => ht) hR hpair
    intro x _ hx
    have hne : x ≠ (m : ℍ) := fun he => hx (he ▸ Finset.mem_insert_self ..)
    exact ⟨⟨(kernel_deriv hne).1, kernel_right hne⟩, hf x (fun h => hx (Finset.mem_insert_of_mem h))⟩
  have hzero := tendsto_nhds_unique_of_eventuallyEq (outer_flux_limit m hinf) tendsto_const_nhds hev
  rw [show (∑ p ∈ S, sphereFlux g f p t) = _ from Finset.sum_insert hp,
    central_value m ht hsep hf] at hzero
  have h := congrArg (fun z : ℍ => (σ.real univ)⁻¹ • z) hzero
  simp only [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ mass_pos.ne', one_smul,
    Finset.smul_sum] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- On a fixed sphere about an exceptional point, the distances to the integer
poles give a summable bound independent of the direction of integration. -/
lemma sum_sphereFlux {P : Finset ℍ} {f : ℍ → ℍ} {a : ℍ} (ha : a ∈ P) {t : ℝ}
    (ht : 0 < t) (hsep : Separated P t) (hf : ∀ x : ℍ, x ∉ P → ContinuousAt f x) :
    HasSum (fun m : ℤ => (σ.real univ)⁻¹ • sphereFlux (fun x => kernelTerm x m) f a t)
      (pairedFlux f a t) := by
  let X (u : UnitSphere) := a + t • (u : ℍ)
  have hX : Continuous X := by unfold X; fun_prop
  have hdist (u : UnitSphere) : ‖X u-a‖ = t := by
    simp [X, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hP (u : UnitSphere) : X u ∉ P := by
    intro h
    by_cases he : X u = a
    · have hh := hdist u
      rw [he, sub_self, norm_zero] at hh
      linarith
    · linarith [hsep.1 (X u) h a ha he, hdist u]
  have hf' : Continuous (f ∘ X) := continuous_iff_continuousAt.mpr fun u =>
    (hf _ (hP u)).comp hX.continuousAt
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf'.norm.continuousOn
  have hu (u : UnitSphere) : ‖f (X u)‖ ≤ M := hM (mem_image_of_mem _ (mem_univ u))
  let V (m : ℤ) (u : UnitSphere) := kernelTerm (X u) m * (u : ℍ) * f (X u)
  have hcmp (m : ℤ) (u : UnitSphere) : 0 < ‖X u-m‖ ∧ ‖a-m‖ ≤ 2*‖X u-m‖ := by
    have H := dist_triangle a (X u) (m : ℍ)
    simp only [dist_eq_norm] at H
    rw [norm_sub_rev a (X u), hdist] at H
    constructor <;> linarith [hsep.2 a ha m]
  have hi (m : ℤ) : Integrable (V m) σ := by
    have hk : Continuous (fun u => kernelTerm (X u) m) := continuous_iff_continuousAt.mpr fun u =>
      (kernel_deriv (sub_ne_zero.mp (norm_pos_iff.mp (hcmp m u).1))).1.continuousAt.comp hX.continuousAt
    exact ((hk.mul continuous_subtype_val).mul hf').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (m : ℤ) (u : UnitSphere) :
      ‖V m u‖ ≤ (8 * (‖a-m‖ ^ 3)⁻¹) * M := by
    have hm := (hcmp m u).1
    have ha' : 0 < ‖a-m‖ := by linarith [hsep.2 a ha m]
    simp only [V, norm_mul, norm_unit, mul_one, norm_kernel]
    apply mul_le_mul _ (hu u) (norm_nonneg _) (by positivity)
    field_simp
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hcmp m u).2 3]
  have hsum : Summable (fun m : ℤ => ∫ u, ‖V m u‖ ∂σ) := by
    apply Summable.of_norm_bounded (g := fun m : ℤ => (8 * (‖a-m‖ ^ 3)⁻¹) * M * σ.real univ)
      ((((summable_shift_inv a 3 (by decide)).mul_left 8).mul_right M).mul_right _) _
    intro m
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun u => by simpa only [norm_norm] using hbound m u
  have H := hasSum_integral_of_summable_integral_norm hi hsum
  have he (u : UnitSphere) : ∑' m, V m u = periodicKernel (X u) * (u : ℍ) * f (X u) :=
    (((summable_kernel (X u)).hasSum.mul_right (u : ℍ)).mul_right _).tsum_eq
  rw [paired_eq]
  simp_rw [he] at H
  exact (H.const_smul (t^3)).const_smul (σ.real univ)⁻¹

end

end MO421499

theorem OMA.solution : type_of% @OMA.S_mo_421499.main := by
  classical
  intro P f hp hf hdec
  obtain ⟨C, R, k, _, _, hk, hbound⟩ := hdec
  obtain ⟨t, ht, hsep⟩ := MO421499.exists_radius P hp
  refine ⟨fun a => OMA.S_mo_421499.pairedFlux f a t,
    fun _ ha => MO421499.normalized_limit ht hsep hf ha, ?_⟩
  have H := hasSum_sum (s := P) (fun a ha =>
    MO421499.sum_sphereFlux ha ht hsep (fun q hq => (hf q hq).1.continuousAt))
  apply H.neg.congr_fun
  intro m
  exact MO421499.one_kernel_balance ht hsep m (hp m) hf (fun _ he =>
    MO421499.small_at_infinity hk hbound he)
