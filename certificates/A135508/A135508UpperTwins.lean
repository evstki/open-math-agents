import LcmPrimeDoubling

/-! The recurrence step of permanent upper-twin exclusion. The sole higher-power
input is the stock divisibility established by the analytic and finite certificates. -/

namespace A135508UpperTwins
open OeisA135508 A135508Research LcmCompanionPrimes LcmPrimeDoubling

theorem absent_of_higher_deadlines {r n : ℕ} (hr : r.Prime) (hp : (r+2).Prime)
    (hex : r ≠ 5) (hn : 0 < n)
    (hh : ∀ k : ℕ, 3 ≤ k → (r+2)^k ∣ x ((r+2)^k-1)) :
    ¬ r+2 ∣ c n := by
  intro hd
  obtain ⟨k,hk,_,hmiss⟩ := prime_power_deadline hn hp hd
  have hsmall : k ≤ 2 := by
    by_contra! h
    exact hmiss (hh k (by omega))
  by_cases h : r ≤ 5
  · have h2 := hr.two_le
    have hne2 : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ (2+2).Prime) hp
    have hne4 : r ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hr
    obtain rfl : r = 3 := by omega
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl <;> apply hmiss <;> decide
  · have hr5 : 5 < r := by omega
    have hc := c_eq_of_a hr.two_le (twin hr hp hr5).1
    have hc2 : c (2*r)=r := (double_eq hr (by omega)).trans hc
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · apply hmiss
      simp only [pow_one]
      have hxr := x_at_fresh hr.two_le (twin hr hp hr5).1
      apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ r by omega) (show r ≤ r+2-1 by omega))
      rw [hxr,Nat.add_comm 2 r]
      exact Nat.dvd_mul_left _ _
    · apply hmiss
      have hne : r ≠ 2*r := by omega
      have hs : ({r,2*r} : Finset ℕ).card=2 := by simp [hne]
      have hpos : 1 ≤ (r+2)^2 := by nlinarith
      have hsub := Nat.sub_add_cancel hpos
      have hstock := power_of_indices (r+2) (N:=(r+2)^2-1)
        (show 1 ≤ (r+2)^2-1 by nlinarith) {r,2*r} (by
          intro j hj
          simp only [Finset.mem_insert,Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact ⟨hr.two_le,by nlinarith,by rw [hc,Nat.add_comm]⟩
          · exact ⟨by omega,by nlinarith,by rw [hc2,Nat.add_comm]⟩)
      simpa only [hs] using hstock

end A135508UpperTwins
