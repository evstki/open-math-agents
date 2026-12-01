import LcmCompanionPrimes

/-! A finite stock at the square and a larger stock at the cube suffice for all later indices. -/
namespace A135508StagedStock
open OeisA135508 A135508Research LcmCompanionPrimes

/-- Stocked copies at an arbitrary cutoff exclude the prime until the next unchecked power. -/
theorem between_powers {p n m E : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hle : m ≤ n) (hstock : p^E ∣ x (m-1)) (hnext : n<p^(E+1)) : ¬ p ∣ c n := by
  intro hd
  obtain ⟨k,_,hk,hmss⟩ := deficient_power (show 0<n by omega) hp hd
  have hke : k ≤ E := by
    by_contra! h
    have := pow_le_pow_right₀ hp.one_le (show E+1≤k by omega)
    have := Nat.le_of_dvd (show 0<n by omega) hk
    omega
  exact hmss ((pow_dvd_pow p hke).trans (hstock.trans (x_dvd_of_le (by omega) (by omega))))

/-- The higher threshold is finite when the remaining strong deadlines come from a tail estimate. -/
theorem permanent_from_cube {p K : ℕ} (hp : p.Prime)
    (hs : p^2 ∣ x (p^2-1)) (hc : p^K ∣ x (p^3-1))
    (htail : ∀ k, K<k → p^k ∣ x (p^k-1)) :
    ∀ n, p^2≤n → ¬ p ∣ c n := by
  intro n hn
  have hps : 2≤p^2 := hp.two_le.trans (by simpa using pow_le_pow_right₀ hp.one_le (by decide : 1≤2))
  have hpc : p^2≤p^3 := pow_le_pow_right₀ hp.one_le (by decide)
  by_cases hpre : n<p^3
  · exact between_powers hp hps hn hs hpre
  intro hd
  obtain ⟨k,hkone,hk,hmiss⟩ := deficient_power (show 0<n by omega) hp hd
  have hpow := Nat.le_of_dvd (show 0<n by omega) hk
  by_cases he : k≤K
  · exact hmiss ((pow_dvd_pow p he).trans (hc.trans (x_dvd_of_le (by omega) (by omega))))
  · have hh := htail k (by omega)
    have hkpos : 2≤p^k := hp.two_le.trans (by
      have hk1 : 1≤k := by omega
      simpa using pow_le_pow_right₀ hp.one_le hk1)
    exact hmiss (hh.trans (x_dvd_of_le (by omega) (by omega)))

end A135508StagedStock
