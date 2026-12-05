import OMAStatements.S_mo_344844

namespace OMA.MO344844

variable {R : Type} [CommRing R] (A : Subring R) (π : Rˣ)

def Scaled (k : ℤ) (x : R) : Prop := (↑(π ^ k) : R) * x ∈ A

variable {A π}

lemma scaled_mul {k l : ℤ} {x y : R} (hx : Scaled A π k x) (hy : Scaled A π l y) :
    Scaled A π (k + l) (x * y) := by
  simpa only [Scaled, zpow_add, Units.val_mul, mul_mul_mul_comm] using A.mul_mem hx hy

lemma scaled_pow {k : ℤ} {x : R} (hx : Scaled A π k x) (n : ℕ) :
    Scaled A π (k * n) (x ^ n) := by
  simpa only [Scaled, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, mul_pow]
    using A.pow_mem hx n

lemma scaled_mono (hπ : (π : R) ∈ A) {k l : ℤ} {x : R} (h : k ≤ l)
    (hx : Scaled A π k x) : Scaled A π l x := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  have hn : Scaled A π (n : ℤ) 1 := by simpa [Scaled] using A.pow_mem hπ n
  simpa using scaled_mul hx hn

variable (A π)

def radii (x : R) : Set ℝ :=
  {r | ∃ (m : ℕ+) (k : ℤ), Scaled A π k (x ^ (m : ℕ)) ∧ r = Real.exp ((k : ℝ) / m)}

variable {A π}

lemma radii_bdd (x : R) : BddBelow (radii A π x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, k, _, rfl⟩
  exact (Real.exp_pos _).le

lemma bound_sum (hπ : (π : R) ∈ A) (hexh : ∀ x : R, ∃ k : ℕ, Scaled A π k x)
    {x y : R} {m : ℕ+} {K : ℤ} (hx : Scaled A π K (x ^ (m : ℕ)))
    (hy : Scaled A π K (y ^ (m : ℕ))) :
    sInf (radii A π (x + y)) ≤ Real.exp ((K : ℝ) / m) := by
  classical
  -- Bound all degree-m monomials by a single exponent.
  choose c hc using fun i : ℕ => hexh (x ^ i * y ^ ((m : ℕ) - i))
  let d : ℕ := (Finset.range ((m : ℕ) + 1)).sup c
  -- Each further block of degree m contributes K to the exponent.
  have terms (n i j : ℕ) (hij : i + j = (n + 1) * (m : ℕ)) :
      Scaled A π (n * K + d) (x ^ i * y ^ j) := by
    induction n generalizing i j with
    | zero =>
      simp only [zero_add, one_mul] at hij
      have hi : c i ≤ d := Finset.le_sup (f := c) (Finset.mem_range.mpr (by omega))
      simpa [show (m : ℕ) - i = j by omega] using scaled_mono hπ (Int.ofNat_le.mpr hi) (hc i)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_right_comm, add_comm _ K]
      rw [Nat.succ_mul] at hij
      by_cases hi : (m : ℕ) ≤ i
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
        simpa only [pow_add, mul_assoc] using scaled_mul hx (ih i j (by omega))
      · have hj : (m : ℕ) ≤ j := by
          have : (m : ℕ) ≤ (n + 1) * (m : ℕ) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
        simpa only [pow_add, mul_left_comm, mul_assoc] using scaled_mul hy (ih i j (by omega))
  have bound (n : ℕ) : Scaled A π (n * K + d) ((x + y) ^ ((n + 1) * (m : ℕ))) := by
    rw [Scaled, add_pow, Finset.mul_sum]
    apply A.sum_mem
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← mul_assoc]
    exact A.mul_mem (terms n i _ (by omega)) (natCast_mem A _)
  let a := (K : ℝ) / m
  let b := ((d : ℝ) - K) / m
  have lim : Filter.Tendsto (fun n : ℕ => Real.exp (a + b * (1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (Real.exp a)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b).const_add a).rexp
  apply ge_of_tendsto' lim
  intro n
  refine csInf_le (radii_bdd _) ⟨⟨(n + 1) * (m : ℕ), by positivity⟩, n * K + d, bound n, ?_⟩
  congr 1
  change a + b * (1 / ((n : ℝ) + 1)) = _ / (((n + 1) * (m : ℕ) : ℕ) : ℝ)
  push_cast
  dsimp [a, b]
  field_simp
  ring

end OMA.MO344844

open OMA.MO344844

theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R _ A π hπ hexh hsep
  constructor
  · intro x y
    change sInf (radii A π (x + y)) ≤ max (sInf (radii A π x)) (sInf (radii A π y))
    have ne (z : R) : (radii A π z).Nonempty := by
      obtain ⟨k, hk⟩ := hexh z
      exact ⟨_, 1, k, by simpa [Scaled] using hk, rfl⟩
    by_contra! h
    obtain ⟨_, ⟨p, k, hx, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (ne x) ((le_max_left _ _).trans_lt h)
    obtain ⟨_, ⟨q, l, hy, rfl⟩, hb⟩ := exists_lt_of_csInf_lt (ne y) ((le_max_right _ _).trans_lt h)
    let K := max (k * (q : ℕ)) (l * (p : ℕ))
    have hx' : Scaled A π K (x ^ ((p * q : ℕ+) : ℕ)) := by
      apply scaled_mono hπ (le_max_left _ _)
      simpa only [PNat.mul_coe, pow_mul] using scaled_pow hx (q : ℕ)
    have hy' : Scaled A π K (y ^ ((p * q : ℕ+) : ℕ)) := by
      apply scaled_mono hπ (le_max_right _ _)
      simpa only [PNat.mul_coe, mul_comm (p : ℕ), pow_mul] using scaled_pow hy (p : ℕ)
    apply (lt_irrefl (sInf (radii A π (x + y))))
    apply (bound_sum hπ hexh hx' hy').trans_lt
    apply lt_of_le_of_lt _ (max_lt ha hb)
    rw [← Real.exp_monotone.map_max]
    apply Real.exp_le_exp.mpr
    dsimp [K]
    push_cast
    rw [← max_div_div_right (by positivity)]
    apply max_le_max <;> apply le_of_eq <;> field_simp
  · rintro ⟨x, hx, n, hn⟩ ⟨B, ⟨N, hN⟩, hroot⟩
    have hpos : 0 < n := by
      by_contra! h
      have h1 : (1 : R) = 0 := by simpa [show n = 0 by omega] using hn
      exact hx (by simpa using congrArg (x * ·) h1)
    apply hx (hsep x ?_)
    intro k
    let y := (↑(π ^ (-(N : ℤ) - k)) : R) * x
    have hy : y ∈ B := hroot y n hpos (by simp [y, mul_pow, hn])
    simpa only [y, ← mul_assoc, ← Units.val_mul, ← zpow_add,
      show (N : ℤ) + (-N - k) = -k by ring] using hN y hy
