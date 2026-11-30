import Mathlib

/-! Parity exclusions for the three divisibility tests in OEIS A000009. -/
namespace StrictPartitionParity
open PowerSeries WithPiTopology

theorem even_iff_nonpentagonal (n : ℕ) :
    2 ∣ (Nat.Partition.distincts n).card ↔ n ∉ Set.range pentagonal := by
  let : TopologicalSpace (ZMod 2) := ⊥
  let : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have heq : PowerSeries.mk (fun i => ((Nat.Partition.distincts i).card : ZMod 2)) =
      pentagonalSeries (ZMod 2) := by
    simp_rw [← Nat.Partition.countRestricted_two]
    rw [Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod (ZMod 2) (by decide : 0 < 2)]
    rw [← tprod_one_sub_X_pow]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero,
      pow_zero, Nat.mul_one]
    congr 1
    funext k
    ext j
    simp [CharTwo.sub_eq_add]
  have hc := congrArg (PowerSeries.coeff (R := ZMod 2) n) heq
  rw [coeff_mk] at hc
  rw [← ZMod.natCast_eq_zero_iff, hc, coeff_pentagonalSeries_eq_zero_iff]

/-- A pentagonal index forces the discriminant 24n+1 to be a square. -/
theorem square_of_pentagonal {n : ℕ} (hn : n ∈ Set.range pentagonal) :
    ∃ m : ℤ, m ^ 2 = 24 * (n : ℤ) + 1 := by
  obtain ⟨k,rfl⟩ := hn
  refine ⟨6*k-1, ?_⟩
  nlinarith [two_mul_natCast_pentagonal k]

theorem excluded_offset {n y : ℕ} (hn : n ∉ Set.range pentagonal) (hy : Odd y) :
    ¬ (Nat.Partition.distincts n).card ∣ y := by
  intro h
  have := dvd_trans ((even_iff_nonpentagonal n).mpr hn) h
  obtain ⟨k,hk⟩ := hy
  omega

/-- At a nonpentagonal index at least one of the three consecutive candidates is ruled out. -/
theorem excluded_among_three {n p : ℕ} (hn : n ∉ Set.range pentagonal) (hp : 0 < p) :
    if p % 2 = 0 then
      (¬ (Nat.Partition.distincts n).card ∣ p - 1) ∧ (¬ (Nat.Partition.distincts n).card ∣ p + 1)
    else ¬ (Nat.Partition.distincts n).card ∣ p := by
  split_ifs with h
  · constructor <;> apply excluded_offset hn <;> rw [Nat.odd_iff] <;> omega
  · apply excluded_offset hn
    rw [Nat.odd_iff]; omega


/-- The exceptional indices up to N have cardinality at most 2√N + 1. -/
theorem odd_count_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => Odd (Nat.Partition.distincts n).card)).card ≤
      2 * N.sqrt + 1 := by
  classical
  let K : ℤ := N.sqrt
  have hs : ((Finset.range (N + 1)).filter (fun n => Odd (Nat.Partition.distincts n).card)) ⊆
      (Finset.Icc (-K) K).image pentagonal := by
    intro n hn
    obtain ⟨hn,ho⟩ := Finset.mem_filter.mp hn
    have hn' : n ≤ N := by simpa using hn
    have hmem : n ∈ Set.range pentagonal := by
      by_contra h
      have he := (even_iff_nonpentagonal n).mpr h
      obtain ⟨b,hb⟩ := ho
      omega
    obtain ⟨z,rfl⟩ := hmem
    refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ?_, rfl⟩
    have hsq : z ^ 2 ≤ (pentagonal z : ℤ) := by
      have hint : z ≤ 0 ∨ 1 ≤ z := by omega
      have hprod : 0 ≤ z * (z-1) := hint.elim
        (fun h => mul_nonneg_of_nonpos_of_nonpos h (by omega))
        (fun h => mul_nonneg (by omega) (by omega))
      nlinarith [two_mul_natCast_pentagonal z]
    have hzn : z.natAbs ^ 2 ≤ N := by
      have he : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by simp
      have hcast : (z.natAbs : ℤ) ^ 2 ≤ (N : ℤ) := by
        rw [he]; exact hsq.trans (by exact_mod_cast hn')
      exact_mod_cast hcast
    have hb : z.natAbs ≤ N.sqrt := Nat.le_sqrt'.mpr hzn
    dsimp [K]
    omega
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp [K, Int.card_Icc]; omega

theorem even_mod_five {n : ℕ} (h : n % 5 = 3 ∨ n % 5 = 4) :
    2 ∣ (Nat.Partition.distincts n).card := by
  apply (even_iff_nonpentagonal n).mpr
  intro hp
  obtain ⟨m,hm⟩ := square_of_pentagonal hp
  have he : (m : ZMod 5)^2 = 24*(n : ZMod 5)+1 := by
    simpa using congrArg (fun t : ℤ => (t : ZMod 5)) hm
  have hr : (n : ZMod 5) = 3 ∨ (n : ZMod 5) = 4 := by
    rcases h with h | h
    · left; rw [← ZMod.natCast_mod n 5, h]; rfl
    · right; rw [← ZMod.natCast_mod n 5, h]; rfl
  have impossible : ∀ x y : ZMod 5, y = 3 ∨ y = 4 → x^2 ≠ 24*y+1 := by decide
  exact impossible _ _ hr he


/-- The premise of the registered H2 test already fails for odd offsets at
nonpentagonal indices, without computing the strict partition count. -/
theorem residue_test_impossible {n y M : ℕ} (hn : n ∉ Set.range pentagonal)
    (hy : Odd y) (hM : 2 ∣ M) :
    ¬ ((Nat.Partition.distincts n).card % M).gcd M ∣ y % M := by
  have hq := (even_iff_nonpentagonal n).mpr hn
  have hd := Nat.dvd_gcd ((Nat.dvd_mod_iff hM).mpr hq) hM
  intro h
  have he := (Nat.dvd_mod_iff hM).mp (dvd_trans hd h)
  obtain ⟨t,ht⟩ := hy
  omega

theorem sun_H2_odd_offset (n : ℕ) (k : Fin 3) (hn : n ∉ Set.range pentagonal)
    (hy : Odd (Fintype.card (Nat.Partition n) - 1 + k.val)) :
    let q := (Nat.Partition.distincts n).card
    let y := Fintype.card (Nat.Partition n) - 1 + k.val
    let d := (q % 9338866572734899200).gcd 9338866572734899200
    d ∣ y % 9338866572734899200 → ¬ q / d ∣ y / d := by
  intro q y d h
  exact (residue_test_impossible hn hy (by decide : 2 ∣ 9338866572734899200) h).elim

end StrictPartitionParity
#print axioms StrictPartitionParity.sun_H2_odd_offset
#print axioms StrictPartitionParity.odd_count_le
#print axioms StrictPartitionParity.even_mod_five
#print axioms StrictPartitionParity.even_iff_nonpentagonal
#print axioms StrictPartitionParity.excluded_among_three
