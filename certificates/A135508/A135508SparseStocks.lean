import LcmCompanionPrimes

/-! Truncated prime valuations for an event-indexed reconstruction of A135508. -/
namespace A135508SparseStocks
open OeisA135508 A135508Research LcmCompanionPrimes

/-- Count a prime's copies only at selected times, stopping once the cap is reached. -/
def projected (keep : ℕ → Bool) (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 =>
    if keep (n+2) then min cap (projected keep p cap (n+1) + (2+c (n+2)).factorization p)
    else projected keep p cap (n+1)

/-- Omitting an update whose every supplied prime is already saturated preserves the cap. -/
theorem projection_of_saturated (keep : ℕ → Bool) {p cap : ℕ}
    (covered : ∀ i, 2 ≤ i → keep i = false → p ∣ 2 + c i →
      cap ≤ (x (i-1)).factorization p)
    (N : ℕ) (hN : 1 ≤ N) :
    projected keep p cap N = min cap ((x N).factorization p) := by
  induction N, hN using Nat.le_induction with
  | base => simp [projected, show x 1 = 1 by decide]
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
    rw [projected, x_succ _ hn, Nat.factorization_mul (x_pos _ hn).ne' (by omega),
      Finsupp.add_apply, ih]
    cases he : keep (k+1+1) with
    | true => simp only [if_true, show k+1+1 = k+2 by omega]; omega
    | false =>
      simp only [Bool.false_eq_true, if_false]
      by_cases hd : p ∣ 2+c (k+1+1)
      · have hcap : cap ≤ (x (k+1)).factorization p := covered _ (by omega) he hd
        omega
      · simp only [Nat.factorization_eq_zero_of_not_dvd hd, Nat.add_zero]

/-- Skipping a supplier after enough earlier occurrences preserves the true capped valuation. -/
theorem projection_exact (keep : ℕ → Bool) {p cap : ℕ} (hp : p.Prime)
    (covered : ∀ i, 2 ≤ i → keep i = false → p ∣ 2 + c i →
      ∃ s : Finset ℕ, cap ≤ s.card ∧ ∀ j ∈ s, 2 ≤ j ∧ j < i ∧ c j = c i)
    (N : ℕ) (hN : 1 ≤ N) :
    projected keep p cap N = min cap ((x N).factorization p) := by
  apply projection_of_saturated keep _ N hN
  intro i hi hskip hd
  obtain ⟨s,hc,hs⟩ := covered i hi hskip hd
  have hpow := power_of_indices p (N := i-1) (by omega) s (by
    intro j hj
    obtain ⟨hlo,hhi,heq⟩ := hs j hj
    exact ⟨hlo, by omega, heq ▸ hd⟩)
  exact hc.trans ((hp.pow_dvd_iff_le_factorization (x_pos _ (by omega)).ne').1 hpow)

end A135508SparseStocks
