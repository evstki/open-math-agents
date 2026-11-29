import OMAStatements.S_oeis_a261781
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a261781_Proof

open Finset Polynomial Filter OMA.S_oeis_a261781
open scoped Topology

noncomputable section

private def ζ (j m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (j : ℂ))

private def rC (j : ℕ) : ℂ := (radius j : ℂ)

private def aC (j m : ℕ) : ℂ := rC j * ζ j m

private def w (j m : ℕ) : ℂ := (1 - aC j m)⁻¹

private def g (j n : ℕ) : ℂ :=
  (1 / (2 * (j : ℂ))) * ∑ m ∈ range j, aC j m * w j m ^ (n + 1)

private def coeffC (k j m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (1 / (2 * (j : ℂ))) * (aC j m * w j m)

private def idx (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 k).sigma (fun j => range j)

/-! ### Basic properties of `radius`, `ζ`, `aC`, `w` -/

private lemma radius_pos {j : ℕ} : 0 < radius j := by
  unfold radius
  exact Real.rpow_pos_of_pos (by norm_num) _

private lemma radius_lt_one {j : ℕ} (hj : 0 < j) : radius j < 1 := by
  unfold radius
  have h1 : (0 : ℝ) < 1 / (j : ℝ) := by positivity
  exact Real.rpow_lt_one (by norm_num) (by norm_num) h1

private lemma radius_strictMono {j₁ j₂ : ℕ} (hj₁ : 0 < j₁) (h : j₁ < j₂) :
    radius j₁ < radius j₂ := by
  unfold radius
  have h1 : (1 : ℝ) / (j₂ : ℝ) < 1 / (j₁ : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast h
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h1

private lemma radius_pow {j : ℕ} (hj : 0 < j) : radius j ^ j = (1 / 2 : ℝ) := by
  unfold radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
  rw [one_div_mul_cancel hj', Real.rpow_one]

private lemma norm_ζ (j m : ℕ) : ‖ζ j m‖ = 1 := by
  unfold ζ
  have h : 2 * ↑Real.pi * Complex.I * (m : ℂ) / (j : ℂ) =
      (((2 * Real.pi * (m : ℝ) / (j : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ζ_ne_zero (j m : ℕ) : ζ j m ≠ 0 := by
  unfold ζ; exact Complex.exp_ne_zero _

private lemma ζ_zero (j : ℕ) : ζ j 0 = 1 := by
  unfold ζ; simp

private lemma ζ_pow_eq (j m d : ℕ) : ζ j m ^ d = Complex.exp (2 * Real.pi * Complex.I * ((m * d : ℕ) : ℂ) / (j : ℂ)) := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ζ_pow_j {j : ℕ} (hj : 0 < j) (m : ℕ) : ζ j m ^ j = 1 := by
  rw [ζ_pow_eq]
  have hj' : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
  have h : 2 * ↑Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (j : ℂ) =
      (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hj']
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma ζ_inj {j m₁ m₂ : ℕ} (hm₁ : m₁ < j) (hm₂ : m₂ < j) (h : ζ j m₁ = ζ j m₂) :
    m₁ = m₂ := by
  unfold ζ at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨z, hz⟩ := h
  have hj : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (m₁ : ℂ) / (j : ℂ) = (m₂ : ℂ) / (j : ℂ) + (z : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hz
  have h2 : (m₁ : ℂ) = (m₂ : ℂ) + (z : ℂ) * (j : ℂ) := by
    field_simp [hj] at h1
    linear_combination h1
  have h3 : (m₁ : ℤ) = (m₂ : ℤ) + z * (j : ℤ) := by
    exact_mod_cast h2
  have hz0 : z = 0 := by nlinarith
  subst hz0
  omega

private lemma norm_aC (j m : ℕ) : ‖aC j m‖ = radius j := by
  unfold aC rC
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt radius_pos), norm_ζ, mul_one]

private lemma aC_ne_zero (j m : ℕ) : aC j m ≠ 0 := by
  unfold aC rC
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt radius_pos)) (ζ_ne_zero j m)

private lemma aC_pow_j {j : ℕ} (hj : 0 < j) (m : ℕ) : aC j m ^ j = (1 / 2 : ℂ) := by
  unfold aC rC
  rw [mul_pow, ζ_pow_j hj m, mul_one, ← Complex.ofReal_pow, radius_pow hj]
  push_cast; rfl

private lemma one_sub_aC_ne_zero {j : ℕ} (hj : 0 < j) (m : ℕ) : 1 - aC j m ≠ 0 := by
  intro h
  have h1 : aC j m = 1 := by linear_combination -h
  have h2 := norm_aC j m
  rw [h1, norm_one] at h2
  linarith [radius_lt_one hj]

private lemma w_ne_zero {j : ℕ} (hj : 0 < j) (m : ℕ) : w j m ≠ 0 :=
  inv_ne_zero (one_sub_aC_ne_zero hj m)

private lemma sum_aC_pow {j d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < j) :
    ∑ m ∈ range j, aC j m ^ d = 0 := by
  have hj : 0 < j := by omega
  have hrew : ∀ m, aC j m ^ d = rC j ^ d * ζ j d ^ m := by
    intro m
    unfold aC
    rw [mul_pow, ζ_pow_eq, ζ_pow_eq, Nat.mul_comm]
  simp_rw [hrew, ← mul_sum]
  suffices hsum : ∑ m ∈ range j, ζ j d ^ m = 0 by rw [hsum, mul_zero]
  have hne : ζ j d ≠ 1 := by
    intro heq
    rw [← ζ_zero j] at heq
    have := ζ_inj hd2 hj heq
    omega
  have hmul : (ζ j d - 1) * ∑ m ∈ range j, ζ j d ^ m = ζ j d ^ j - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [ζ_pow_j hj d, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-! ### Exact closed form for `unrestricted j n` via `PowerSeries ℂ` -/

private lemma marks_zero_succ (n : ℕ) : marks 0 (n + 1) = 0 := by
  unfold marks; simp

private lemma unrestricted_zero_pos {n : ℕ} (hn : 1 ≤ n) : unrestricted 0 n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [unrestricted]
  apply Finset.sum_eq_zero
  intro i _
  rw [marks_zero_succ, zero_mul]

private lemma marks_zero_arg (j : ℕ) : marks j 0 = 1 := by
  by_cases h : j = 0 <;> simp [marks, h]

private lemma marks_one (d : ℕ) : marks 1 d = 1 := by
  unfold marks; norm_num

private lemma marks_succ {j : ℕ} (hj : 1 ≤ j) (d : ℕ) :
    marks (j + 1) (d + 1) = marks j (d + 1) + marks (j + 1) d := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  unfold marks
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
  have h1 : j' + (d + 1) = j' + d + 1 := by omega
  have h2 : j'.succ + (d + 1) = (j' + d + 1) + 1 := by omega
  have h3 : j'.succ + d = j' + d + 1 := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ]

private def M_ps (j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => (marks j d : ℂ))

private def U_ps (j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (unrestricted j n : ℂ))

private def geom_ps (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => a ^ n)

private lemma coeff_X_mul_zero (f : PowerSeries ℂ) :
    (PowerSeries.coeff 0) (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (PowerSeries.coeff a) PowerSeries.X * (PowerSeries.coeff b) f)]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ (d : ℕ) (f : PowerSeries ℂ) :
    (PowerSeries.coeff (d + 1)) (PowerSeries.X * f) = (PowerSeries.coeff d) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (PowerSeries.coeff a) PowerSeries.X * (PowerSeries.coeff b) f)]
  rw [Finset.sum_range_succ']
  simp only [PowerSeries.coeff_X, Nat.zero_ne_one, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

private lemma one_sub_X_mul_M_ps_succ {j : ℕ} (hj : 1 ≤ j) :
    (1 - PowerSeries.X) * M_ps (j + 1) = M_ps j := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero]
    simp [M_ps, marks_zero_arg]
  | succ d =>
    rw [coeff_X_mul_succ]
    simp only [M_ps, PowerSeries.coeff_mk]
    rw [marks_succ hj d]
    push_cast
    ring

private lemma one_sub_X_pow_mul_M_ps {j : ℕ} (hj : 1 ≤ j) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ j * M_ps j = 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [pow_one]
    ext n
    rw [sub_mul, one_mul, map_sub]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, sub_zero]
      simp [M_ps, marks_one]
    | succ d =>
      rw [coeff_X_mul_succ]
      simp [M_ps, marks_one]
  | succ k hk ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_M_ps_succ hk, ih]

private lemma M_ps_mul_U_ps (j : ℕ) :
    M_ps j * U_ps j + 1 = 2 * U_ps j := by
  ext n
  rw [two_mul, map_add, map_add, PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [M_ps, U_ps, marks_zero_arg, unrestricted]
  | succ m =>
    simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      (PowerSeries.coeff a) (M_ps j) * (PowerSeries.coeff b) (U_ps j))]
    rw [Finset.sum_range_succ']
    simp only [M_ps, U_ps, PowerSeries.coeff_mk, marks_zero_arg, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hrec : (unrestricted j (m + 1) : ℂ) =
        ∑ i ∈ range (m + 1), (marks j (i + 1) : ℂ) * (unrestricted j (m - i) : ℂ) := by
      conv_lhs => rw [unrestricted]
      rw [Nat.cast_sum]
      simp only [Nat.cast_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i => (marks j (i + 1) : ℂ) * (unrestricted j (m - i) : ℂ))]
    rw [← hrec]

private lemma poly_mul_U_ps {j : ℕ} (hj : 1 ≤ j) :
    (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * U_ps j = (1 - PowerSeries.X) ^ j := by
  have h1 := M_ps_mul_U_ps j
  have h2 := one_sub_X_pow_mul_M_ps hj
  calc
    (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * U_ps j
        = (1 - PowerSeries.X) ^ j * (2 * U_ps j) - U_ps j := by ring
    _ = (1 - PowerSeries.X) ^ j * (M_ps j * U_ps j + 1) - U_ps j := by rw [← h1]
    _ = ((1 - PowerSeries.X) ^ j * M_ps j) * U_ps j + (1 - PowerSeries.X) ^ j - U_ps j := by ring
    _ = (1 - PowerSeries.X) ^ j := by rw [h2, one_mul, add_sub_cancel_left]

private lemma one_sub_CX_mul_geom (a : ℂ) :
    (1 - PowerSeries.C a * PowerSeries.X) * geom_ps a = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_X_mul_zero]
    simp [geom_ps]
  | succ d =>
    rw [coeff_X_mul_succ]
    simp [geom_ps, pow_succ']

private lemma poly_mul_G_ps {j : ℕ} (hj : 1 ≤ j) :
    (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) *
      (PowerSeries.C (1 / 2 : ℂ) +
        PowerSeries.C (1 / (2 * (j : ℂ))) *
          ∑ m ∈ range j, PowerSeries.C (aC j m * w j m) * geom_ps (w j m)) =
      (1 - PowerSeries.X) ^ j := by
  set Y : PowerSeries ℂ := 1 - PowerSeries.X
  have hj0 : 0 < j := hj
  have hjC : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ m ∈ range j,
      (2 * Y ^ j - 1) * (PowerSeries.C (aC j m * w j m) * geom_ps (w j m)) =
        2 * ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m ^ (j - t)) := by
    intro m _
    have ha : (PowerSeries.C (aC j m)) ^ j = PowerSeries.C (1 / 2 : ℂ) := by
      rw [← map_pow, aC_pow_j hj0 m]
    have hfac : 2 * Y ^ j - 1 =
        2 * (Y - PowerSeries.C (aC j m)) *
          ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m) ^ (j - 1 - t) := by
      have hgeom : (Y - PowerSeries.C (aC j m)) *
          ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m) ^ (j - 1 - t) =
          Y ^ j - PowerSeries.C (aC j m) ^ j := by
        rw [← geom_sum₂_mul]
        ring
      rw [mul_assoc, hgeom, ha, mul_sub]
      have h2 : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
        have : (2 : PowerSeries ℂ) = PowerSeries.C 2 := rfl
        rw [this, ← map_mul]
        norm_num
      rw [h2]
    have hinv : (Y - PowerSeries.C (aC j m)) * (PowerSeries.C (w j m) * geom_ps (w j m)) = 1 := by
      have hY : Y - PowerSeries.C (aC j m) =
          PowerSeries.C (1 - aC j m) * (1 - PowerSeries.C (w j m) * PowerSeries.X) := by
        have hmw : PowerSeries.C (1 - aC j m) * PowerSeries.C (w j m) = 1 := by
          rw [← map_mul, w, mul_inv_cancel₀ (one_sub_aC_ne_zero hj0 m), map_one]
        calc
          Y - PowerSeries.C (aC j m) = (1 - PowerSeries.C (aC j m)) - PowerSeries.X := by
            simp only [Y]; ring
          _ = PowerSeries.C (1 - aC j m) -
              PowerSeries.C (1 - aC j m) * PowerSeries.C (w j m) * PowerSeries.X := by
            rw [hmw, one_mul, map_sub, map_one]
          _ = PowerSeries.C (1 - aC j m) * (1 - PowerSeries.C (w j m) * PowerSeries.X) := by
            ring
      rw [hY]
      calc
        PowerSeries.C (1 - aC j m) * (1 - PowerSeries.C (w j m) * PowerSeries.X) *
            (PowerSeries.C (w j m) * geom_ps (w j m))
            = (PowerSeries.C (1 - aC j m) * PowerSeries.C (w j m)) *
                ((1 - PowerSeries.C (w j m) * PowerSeries.X) * geom_ps (w j m)) := by ring
        _ = 1 * 1 := by
          rw [← map_mul, w, mul_inv_cancel₀ (one_sub_aC_ne_zero hj0 m), map_one,
            one_sub_CX_mul_geom]
        _ = 1 := one_mul 1
    calc
      (2 * Y ^ j - 1) * (PowerSeries.C (aC j m * w j m) * geom_ps (w j m))
          = (2 * (Y - PowerSeries.C (aC j m)) *
              ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m) ^ (j - 1 - t)) *
              (PowerSeries.C (aC j m) * (PowerSeries.C (w j m) * geom_ps (w j m))) := by
            rw [hfac, map_mul]; ring
      _ = 2 * ((Y - PowerSeries.C (aC j m)) * (PowerSeries.C (w j m) * geom_ps (w j m))) *
            (PowerSeries.C (aC j m) * ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m) ^ (j - 1 - t)) := by
            ring
      _ = 2 * ∑ t ∈ range j, Y ^ t * PowerSeries.C (aC j m ^ (j - t)) := by
            rw [hinv, mul_one, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro t ht
            rw [Finset.mem_range] at ht
            rw [← map_pow, ← mul_left_comm, ← map_mul, ← pow_succ']
            have hexp : j - 1 - t + 1 = j - t := by omega
            rw [hexp]
  have hsum : (2 * Y ^ j - 1) *
      ∑ m ∈ range j, PowerSeries.C (aC j m * w j m) * geom_ps (w j m) =
      PowerSeries.C (j : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ t ∈ range j,
        ∑ m ∈ range j, Y ^ t * PowerSeries.C (aC j m ^ (j - t)) =
          if t = 0 then PowerSeries.C ((j : ℂ) / 2) else 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [← Finset.mul_sum, ← map_sum]
      split_ifs with h0
      · subst h0
        simp only [pow_zero, one_mul, Nat.sub_zero]
        have : ∑ m ∈ range j, aC j m ^ j = (j : ℂ) / 2 := by
          rw [Finset.sum_congr rfl (fun m _ => aC_pow_j hj0 m), Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
        rw [this]
      · have hd1 : 1 ≤ j - t := by omega
        have hd2 : j - t < j := by omega
        rw [sum_aC_pow hd1 hd2, map_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range j) 0]
    simp only [Finset.mem_range.mpr hj0, ↓reduceIte]
    have h2 : (2 : PowerSeries ℂ) = PowerSeries.C 2 := rfl
    rw [h2, ← map_mul]
    congr 1
    ring
  rw [mul_add, ← mul_assoc, mul_comm (2 * Y ^ j - 1) (PowerSeries.C (1 / (2 * (j : ℂ)))),
    mul_assoc, hsum, ← map_mul]
  have h1 : (1 / (2 * (j : ℂ))) * (j : ℂ) = 1 / 2 := by field_simp [hjC]
  have h2 : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
    have : (2 : PowerSeries ℂ) = PowerSeries.C 2 := rfl
    rw [this, ← map_mul]; norm_num
  rw [h1]
  linear_combination Y ^ j * h2

private lemma ps_eq_zero_of_mul_eq_zero {f d : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) (h : f * d = 0) : d = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h0 := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mul, map_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (PowerSeries.coeff a) f * (PowerSeries.coeff b) d),
      Finset.sum_range_succ'] at h0
    have hrest : ∑ i ∈ range n,
        (PowerSeries.coeff (i + 1)) f * (PowerSeries.coeff (n - (i + 1))) d = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ih (n - (i + 1)) (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hf, one_mul] at h0
    exact h0

private lemma unrestricted_eq_g {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    (unrestricted j n : ℂ) = g j n := by
  set G : PowerSeries ℂ :=
    PowerSeries.C (1 / 2 : ℂ) +
      PowerSeries.C (1 / (2 * (j : ℂ))) *
        ∑ m ∈ range j, PowerSeries.C (aC j m * w j m) * geom_ps (w j m)
  have hmul : (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * (U_ps j - G) = 0 := by
    rw [mul_sub, poly_mul_U_ps hj, poly_mul_G_ps hj, sub_self]
  have hc1 : PowerSeries.constantCoeff (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) = 1 := by
    have h2 : (2 : PowerSeries ℂ) = PowerSeries.C 2 := rfl
    rw [h2]
    simp
    norm_num
  have hUG : U_ps j = G := sub_eq_zero.mp (ps_eq_zero_of_mul_eq_zero hc1 hmul)
  have hcoeff := congrArg (PowerSeries.coeff n) hUG
  simp only [U_ps, G, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
    Nat.ne_of_gt hn, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, map_sum,
    geom_ps] at hcoeff
  rw [hcoeff]
  unfold g
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_succ', mul_assoc]

/-! ### Closed form for `column k n` -/

private lemma column_eq_sum {k n : ℕ} (hn : 1 ≤ n) :
    (column k n : ℂ) = ∑ p ∈ idx k, coeffC k p.1 p.2 * (w p.1 p.2) ^ n := by
  unfold column
  push_cast
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
  rw [unrestricted_zero_pos hn]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [hIco, idx, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [unrestricted_eq_g hj.1 hn]
  unfold g coeffC
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_succ']
  ring

private lemma card_idx (k : ℕ) : (idx k).card = k * (k + 1) / 2 := by
  unfold idx
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  have hsum : ∑ j ∈ Icc 1 k, j = ∑ j ∈ range (k + 1), j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), zero_add]
    have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
      ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
    rw [hIco]
  rw [hsum, Finset.sum_range_id]
  have : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
  simp [this]

private lemma coeffC_ne_zero {k : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ idx k) :
    coeffC k p.1 p.2 ≠ 0 := by
  unfold idx at hp
  rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
  unfold coeffC
  have h1 : (-1 : ℂ) ^ (k - p.1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (k.choose p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hp.1.2))
  have h3 : (1 / (2 * (p.1 : ℂ))) ≠ 0 := by
    apply one_div_ne_zero
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3)
    (mul_ne_zero (aC_ne_zero p.1 p.2) (w_ne_zero (by omega) p.2))

private lemma w_injOn (k : ℕ) : Set.InjOn (fun p : Σ _ : ℕ, ℕ => w p.1 p.2) (idx k) := by
  intro p hp q hq hw
  rw [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp hq
  have ha : aC p.1 p.2 = aC q.1 q.2 := by
    have hinv : (w p.1 p.2)⁻¹ = (w q.1 q.2)⁻¹ := congrArg Inv.inv hw
    simp only [w, inv_inv] at hinv
    linear_combination -hinv
  have hrad : radius p.1 = radius q.1 := by
    have := congrArg norm ha
    simpa [norm_aC] using this
  have hj : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact absurd hrad (ne_of_lt (radius_strictMono (by omega) hlt))
    · exact heq
    · exact absurd hrad (ne_of_gt (radius_strictMono (by omega) hgt))
  cases p with
  | mk j₁ m₁ =>
    cases q with
    | mk j₂ m₂ =>
      simp only at hj hp hq ha
      subst hj
      have hζ : ζ j₁ m₁ = ζ j₁ m₂ := by
        unfold aC rC at ha
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt radius_pos)) ha
      have hm := ζ_inj hp.2 hq.2 hζ
      subst hm
      rfl

/-! ### Annihilation by polynomials -/

private lemma sum_poly_column (k : ℕ) (q : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ range (q.natDegree + 1), q.coeff r * (column k (n + r) : ℂ) =
      ∑ p ∈ idx k, coeffC k p.1 p.2 * (w p.1 p.2) ^ n * q.eval (w p.1 p.2) := by
  have h1 : ∀ r ∈ range (q.natDegree + 1),
      q.coeff r * (column k (n + r) : ℂ) =
        ∑ p ∈ idx k, coeffC k p.1 p.2 * (w p.1 p.2) ^ n * (q.coeff r * (w p.1 p.2) ^ r) := by
    intro r _
    rw [column_eq_sum (by omega : 1 ≤ n + r), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, Polynomial.eval_eq_sum_range]

/-! ### Explicit monic integer annihilating polynomial -/

private def Q_poly (j : ℕ) : ℤ[X] :=
  2 * (Polynomial.X - 1) ^ j - Polynomial.X ^ j

private def P_poly (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Icc 1 k, Q_poly j

private lemma Q_poly_monic_and_deg (j : ℕ) :
    (Q_poly j).Monic ∧ (Q_poly j).natDegree = j := by
  have hX1 : (Polynomial.X - 1 : ℤ[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have h1 : ((Polynomial.X - 1 : ℤ[X]) ^ j).Monic := by
    rw [hX1]; exact (Polynomial.monic_X_sub_C 1).pow j
  have h1d : ((Polynomial.X - 1 : ℤ[X]) ^ j).natDegree = j := by
    rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have h2d : (Polynomial.X ^ j : ℤ[X]).natDegree = j := Polynomial.natDegree_X_pow j
  have hle : (Q_poly j).natDegree ≤ j := by
    unfold Q_poly
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · calc (2 * (Polynomial.X - 1 : ℤ[X]) ^ j).natDegree
          ≤ (2 : ℤ[X]).natDegree + ((Polynomial.X - 1 : ℤ[X]) ^ j).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + j := by rw [Polynomial.natDegree_ofNat, h1d]
        _ = j := zero_add j
    · rw [h2d]
  have hcj : (Q_poly j).coeff j = 1 := by
    unfold Q_poly
    rw [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_self]
    have hlead : ((Polynomial.X - 1 : ℤ[X]) ^ j).coeff j = 1 := by
      simpa [Polynomial.leadingCoeff, h1d] using h1.leadingCoeff
    rw [hlead]
    norm_num
  have hdeg : (Q_poly j).natDegree = j := by
    apply le_antisymm hle
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcj]; norm_num)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcj]

private lemma P_poly_monic (k : ℕ) : (P_poly k).Monic := by
  unfold P_poly
  exact Polynomial.monic_prod_of_monic _ _ (fun j _ => (Q_poly_monic_and_deg j).1)

private lemma P_poly_natDegree (k : ℕ) : (P_poly k).natDegree = k * (k + 1) / 2 := by
  unfold P_poly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Q_poly_monic_and_deg j).1)]
  rw [Finset.sum_congr rfl (fun j _ => (Q_poly_monic_and_deg j).2)]
  have hcard := card_idx k
  unfold idx at hcard
  rw [Finset.card_sigma] at hcard
  simpa using hcard

private lemma P_poly_eval_w {k : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ idx k) :
    ((P_poly k).map (Int.castRingHom ℂ)).eval (w p.1 p.2) = 0 := by
  unfold idx at hp
  rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
  unfold P_poly
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr hp.1)
  unfold Q_poly
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hwsub : w p.1 p.2 - 1 = aC p.1 p.2 * w p.1 p.2 := by
    have hmul : (1 - aC p.1 p.2) * w p.1 p.2 = 1 := mul_inv_cancel₀ (one_sub_aC_ne_zero (by omega) p.2)
    linear_combination hmul
  rw [hwsub, mul_pow, aC_pow_j (by omega) p.2]
  ring

private lemma P_poly_annihilates (k : ℕ) :
    annihilates (column k) ((P_poly k).map (Int.castRingHom ℂ)) := by
  refine ⟨1, fun n hn => ?_⟩
  rw [sum_poly_column k _ hn]
  apply Finset.sum_eq_zero
  intro p hp
  rw [P_poly_eval_w hp, mul_zero]

/-! ### Minimality over `ℂ[X]` -/

private lemma lin_indep_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) (α : ι → ℂ)
    (hf : Set.InjOn f s) (h : ∀ t : ℕ, ∑ p ∈ s, α p * (f p) ^ t = 0) :
    ∀ p ∈ s, α p = 0 := by
  have hpoly : ∀ R : ℂ[X], ∑ p ∈ s, α p * R.eval (f p) = 0 := by
    intro R
    have h1 : ∀ p ∈ s, α p * R.eval (f p) =
        ∑ t ∈ range (R.natDegree + 1), R.coeff t * (α p * (f p) ^ t) := by
      intro p _
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Finset.mul_sum, h t, mul_zero]
  intro p₀ hp₀
  classical
  set R : ℂ[X] := ∏ p ∈ s.erase p₀, (Polynomial.X - Polynomial.C (f p))
  have hR := hpoly R
  rw [← Finset.add_sum_erase _ _ hp₀] at hR
  have hrest : ∑ p ∈ s.erase p₀, α p * R.eval (f p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hev : R.eval (f p) = 0 := by
      simp only [R, Polynomial.eval_prod]
      apply Finset.prod_eq_zero hp
      simp
    rw [hev, mul_zero]
  rw [hrest, add_zero] at hR
  have hne : R.eval (f p₀) ≠ 0 := by
    simp only [R, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro heq
    have hmem := Finset.mem_erase.mp hp
    exact hmem.1 (hf hmem.2 hp₀ (sub_eq_zero.mp heq).symm)
  exact (mul_eq_zero.mp hR).resolve_right hne

private lemma minimal_degree (k : ℕ) (q : ℂ[X]) (hq : q ≠ 0) (hann : annihilates (column k) q) :
    k * (k + 1) / 2 ≤ q.natDegree := by
  classical
  obtain ⟨N, hN⟩ := hann
  set M := max N 1
  have hpow : ∀ t : ℕ,
      ∑ p ∈ idx k, (coeffC k p.1 p.2 * (w p.1 p.2) ^ M * q.eval (w p.1 p.2)) * (w p.1 p.2) ^ t = 0 := by
    intro t
    have h1 := hN (M + t) (by omega)
    rw [sum_poly_column k q (by omega)] at h1
    convert h1 using 1
    apply Finset.sum_congr rfl
    intro p _
    rw [pow_add]
    ring
  have hzero := lin_indep_pow (idx k) (fun p => w p.1 p.2)
    (fun p => coeffC k p.1 p.2 * (w p.1 p.2) ^ M * q.eval (w p.1 p.2)) (w_injOn k) hpow
  have hroot : ∀ p ∈ idx k, q.eval (w p.1 p.2) = 0 := by
    intro p hp
    have h0 := hzero p hp
    have hne1 : coeffC k p.1 p.2 ≠ 0 := coeffC_ne_zero hp
    have hj : 0 < p.1 := by
      unfold idx at hp
      rw [Finset.mem_sigma, Finset.mem_Icc] at hp
      omega
    have hne2 : (w p.1 p.2) ^ M ≠ 0 := pow_ne_zero M (w_ne_zero hj p.2)
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hne1 hne2)
  have hsub : ((idx k).image (fun p => w p.1 p.2)) ⊆ q.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
    exact hroot p hp
  calc
    k * (k + 1) / 2 = (idx k).card := (card_idx k).symm
    _ = ((idx k).image (fun p => w p.1 p.2)).card := (Finset.card_image_of_injOn (w_injOn k)).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q

/-! ### Asymptotics -/

private lemma growth_pos {j : ℕ} (hj : 0 < j) : 0 < growth j := by
  unfold growth
  exact inv_pos.mpr (sub_pos.mpr (radius_lt_one hj))

private lemma leading_pos {k : ℕ} (hk : 0 < k) : 0 < leading k := by
  unfold leading
  have h1 : 0 < radius k := radius_pos
  have h2 : 0 < growth k := growth_pos hk
  have h3 : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  positivity

private lemma norm_w_lt_growth {k : ℕ} (hk : 0 < k) {p : Σ _ : ℕ, ℕ}
    (hp : p ∈ (idx k).erase ⟨k, 0⟩) :
    ‖w p.1 p.2‖ < growth k := by
  rw [Finset.mem_erase, idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
  obtain ⟨hne, ⟨hj1, hjk⟩, hm⟩ := hp
  have hj0 : 0 < p.1 := by omega
  unfold w growth
  rw [norm_inv]
  have hpos1 : 0 < 1 - radius k := sub_pos.mpr (radius_lt_one hk)
  have hpos2 : 0 < ‖1 - aC p.1 p.2‖ := norm_pos_iff.mpr (one_sub_aC_ne_zero hj0 p.2)
  rw [inv_lt_inv₀ hpos2 hpos1]
  rcases lt_or_eq_of_le hjk with hlt | heq
  · have hrad : radius p.1 < radius k := radius_strictMono hj0 hlt
    have htri : 1 - radius p.1 ≤ ‖1 - aC p.1 p.2‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (aC p.1 p.2)
      rw [norm_one, norm_aC] at h1
      exact h1
    linarith
  · cases p with
    | mk j m =>
      simp only at hne heq hm hj0
      subst j
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; exact hne rfl
      have hζne : ζ k m ≠ 1 := by
        intro h1
        rw [← ζ_zero k] at h1
        exact hm0 (ζ_inj hm hk h1)
      have hnormsq : (ζ k m).re ^ 2 + (ζ k m).im ^ 2 = 1 := by
        have h1 : Complex.normSq (ζ k m) = 1 := by
          rw [Complex.normSq_eq_norm_sq, norm_ζ, one_pow]
        simpa [Complex.normSq_apply, sq] using h1
      have hre_lt : (ζ k m).re < 1 := by
        have hle : (ζ k m).re ≤ 1 := by nlinarith
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · have him : (ζ k m).im = 0 := by nlinarith
          exfalso
          apply hζne
          apply Complex.ext <;> simp [heq, him]
      have hsq : (1 - radius k) ^ 2 < ‖1 - aC k m‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have hre : (1 - aC k m).re = 1 - radius k * (ζ k m).re := by
          simp [aC, rC]
        have him : (1 - aC k m).im = -(radius k * (ζ k m).im) := by
          simp [aC, rC]
        rw [Complex.normSq_apply, hre, him]
        have hradpos : 0 < radius k := radius_pos
        nlinarith [hnormsq, hre_lt]
      nlinarith [norm_nonneg (1 - aC k m)]

private lemma tendsto_asymptotic {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => (column k n : ℝ) / (leading k * growth k ^ n)) atTop (nhds 1) := by
  classical
  have hmem : (⟨k, 0⟩ : Σ _ : ℕ, ℕ) ∈ idx k := by
    unfold idx
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hk, le_rfl⟩, hk⟩
  have hw0 : w k 0 = (growth k : ℂ) := by
    unfold w aC rC growth
    rw [ζ_zero, mul_one]
    push_cast; rfl
  have hc0 : coeffC k k 0 = (leading k : ℂ) := by
    unfold coeffC aC rC leading
    rw [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_mul, ζ_zero,
      mul_one, hw0]
    push_cast; ring
  have hlead_ne : (leading k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (leading_pos hk))
  have hgrow_ne : (growth k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (growth_pos hk))
  have hC : Tendsto (fun n => Complex.ofReal ((column k n : ℝ) / (leading k * growth k ^ n))) atTop (nhds 1) := by
    have heq : ∀ᶠ n in atTop,
        Complex.ofReal ((column k n : ℝ) / (leading k * growth k ^ n)) =
          1 + ∑ p ∈ (idx k).erase ⟨k, 0⟩,
            (coeffC k p.1 p.2 / (leading k : ℂ)) * (w p.1 p.2 / (growth k : ℂ)) ^ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hcol := column_eq_sum (k := k) hn
      rw [← Finset.add_sum_erase _ _ hmem, hc0, hw0] at hcol
      simp only [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hcol, add_div, div_self (mul_ne_zero hlead_ne (pow_ne_zero n hgrow_ne)), Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow]
      ring
    rw [tendsto_congr' heq]
    have hsum : Tendsto (fun n => ∑ p ∈ (idx k).erase ⟨k, 0⟩,
        (coeffC k p.1 p.2 / (leading k : ℂ)) * (w p.1 p.2 / (growth k : ℂ)) ^ n)
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ _p ∈ (idx k).erase ⟨k, 0⟩, (0 : ℂ) := by simp
      rw [h0]
      apply tendsto_finsetSum
      intro p hp
      have hlt : ‖w p.1 p.2 / (growth k : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (growth_pos hk)),
          div_lt_one (growth_pos hk)]
        exact norm_w_lt_growth hk hp
      have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
      simpa using ht.const_mul (coeffC k p.1 p.2 / (leading k : ℂ))
    simpa using hsum.const_add 1
  have hR := (Complex.continuous_re.continuousAt.tendsto.comp hC)
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.one_re] using hR

end

end OMA.S_oeis_a261781_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261781.main := by
  intro k hk
  refine ⟨⟨⟨OMA.S_oeis_a261781_Proof.P_poly k,
      OMA.S_oeis_a261781_Proof.P_poly_monic k,
      OMA.S_oeis_a261781_Proof.P_poly_natDegree k,
      OMA.S_oeis_a261781_Proof.P_poly_annihilates k⟩,
    OMA.S_oeis_a261781_Proof.minimal_degree k⟩,
    OMA.S_oeis_a261781_Proof.tendsto_asymptotic hk⟩
