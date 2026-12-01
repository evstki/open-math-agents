import LcmCompanionPrimes

/-! Prime-power obstructions for long runs at the first multiples of a prime. -/
namespace A135508GapCover
open OeisA135508 A135508Research

/-- If a prime survives in the quotient, all its previously stocked powers lie in the gcd. -/
theorem stocked_power_dvd_gcd {n l a : ℕ} (hn : 0 < n) (hl : l.Prime)
    (hd : l ∣ c n) (hx : l^a ∣ x (n-1)) : l^a ∣ Nat.gcd (x (n-1)) n := by
  let g := Nat.gcd (x (n-1)) n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  apply (hl.pow_dvd_iff_le_factorization hg.ne').2
  by_contra! h
  have hcur : l^(g.factorization l) ∣ g := (hl.pow_dvd_iff_le_factorization hg.ne').2 le_rfl
  have he : g * c n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hnext : l^(g.factorization l+1) ∣ n := by
    rw [pow_succ,← he]
    exact Nat.mul_dvd_mul hcur hd
  exact Nat.pow_succ_factorization_not_dvd hg.ne' hl
    (Nat.dvd_gcd ((pow_dvd_pow l (by omega : g.factorization l+1 ≤ a)).trans hx) hnext)

/-- A cover of the multipliers by prime divisors with sufficiently high stocked
powers keeps q out of the product through its first C multiples. -/
theorem absent_of_power_cover {q C N : ℕ} (hq : q.Prime) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hlarge : N+4 ≤ q)
    (cover : ∀ t, 1 ≤ t → t ≤ C → ∃ l a : ℕ, l.Prime ∧ q*t ≡ 2 [MOD l] ∧
      2*C < l^a ∧ l^a ∣ x N) : ¬ q ∣ x (C*q) := by
  intro hx
  obtain ⟨j,hj,hbound,hd⟩ := factor_of_dvd hq (C*q) (by nlinarith) hx
  obtain ⟨t,ht⟩ := hd
  have hc := c_le j
  have ht1 : 1 ≤ t := by
    by_contra! h
    obtain rfl : t=0 := by omega
    omega
  have htC : t ≤ C := by
    by_contra! h
    have := Nat.mul_le_mul_left q (show C+1 ≤ t by omega)
    nlinarith
  obtain ⟨l,a,hl,hmod,hbig,hs⟩ := cover t ht1 htC
  have hqle : q ≤ 2+c j := by nlinarith [Nat.mul_le_mul_left q ht1]
  have hbefore : N ≤ j-1 := by omega
  have hld : l ∣ c j := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 2 (by simpa [ht] using hmod))
  have hg := stocked_power_dvd_gcd (n:=j) (by omega) hl hld (hs.trans (x_dvd_of_le hN hbefore))
  have hsize := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (x (j-1)) (show 0<j by omega)) hg
  have he : Nat.gcd (x (j-1)) j * c j = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hmul := Nat.mul_le_mul_right (c j) (show 2*C+1 ≤ Nat.gcd (x (j-1)) j by omega)
  nlinarith [Nat.mul_le_mul_left C (show q ≤ 2*c j by omega)]

theorem repeats_of_power_cover {q C N : ℕ} (hq : q.Prime) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hlarge : N+4 ≤ q) (hco : ∀ k, 1 ≤ k → k ≤ C → k ∣ x N)
    (cover : ∀ t, 1 ≤ t → t ≤ C → ∃ l a : ℕ, l.Prime ∧ q*t ≡ 2 [MOD l] ∧
      2*C < l^a ∧ l^a ∣ x N) :
    ∀ k, 1 ≤ k → k ≤ C → c (k*q) = q := by
  have h := absent_of_power_cover hq hC hN hlarge cover
  intro k hk hkC
  have hqle := Nat.mul_le_mul_right q hk
  have hpre : N ≤ k*q-1 := by omega
  have hle : k*q-1 ≤ C*q := by have := Nat.mul_le_mul_right q hkC; omega
  have hab : ¬ q ∣ x (k*q-1) := fun hh => h (hh.trans (x_dvd_of_le (by omega) hle))
  have hkx := (hco k hk hkC).trans (x_dvd_of_le hN hpre)
  unfold c
  rw [Nat.gcd_comm,mul_comm k q,Nat.gcd_mul_of_coprime_of_dvd
    (hq.coprime_iff_not_dvd.mpr (by simpa [mul_comm] using hab)) (by simpa [mul_comm] using hkx)]
  exact Nat.mul_div_cancel _ hk

end A135508GapCover
