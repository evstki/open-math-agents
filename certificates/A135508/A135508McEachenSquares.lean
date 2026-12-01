import LcmPrimeRepetitions

/-! Local implications between a failure at a prime and fully missing powers of its predecessor's factors. -/

namespace A135508McEachenSquares
open OeisA135508 A135508Research

theorem failure_iff_coprime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    a (p-1) ≠ p ↔ (p-2).Coprime (x (p-3)) := by
  constructor
  · intro h
    apply Nat.Coprime.symm
    apply entry hp h5
    by_contra hn
    exact h (a_prime_of_not_dvd hp hn)
  · intro h he
    have hc : c (p-2)=p-2 := by
      unfold c
      rw [show p-2-1=p-3 by omega,h.symm.gcd_eq_one,Nat.div_one]
    have hx := x_succ (p-3) (show 1 ≤ p-3 by omega)
    rw [show p-3+1=p-2 by omega,hc,show 2+(p-2)=p by omega] at hx
    have hpd : p ∣ x (p-1) := by
      apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ p-2 by omega) (show p-2 ≤ p-1 by omega))
      rw [hx]
      exact Nat.dvd_mul_left _ _
    have hcp := c_eq_of_a hp.two_le he
    unfold c at hcp
    rw [Nat.gcd_eq_right hpd,Nat.div_self hp.pos] at hcp
    omega

theorem failure_forces_pure_powers {p r k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hbad : a (p-1) ≠ p) (hr : r.Prime) (hd : r ∣ p-2) (hk : 1 ≤ k)
    (hle : r^k ≤ p-2) : c (r^k) = r^k := by
  have hc := (failure_iff_coprime hp h5).1 hbad
  have hnot : ¬ r ∣ x (p-3) := fun h =>
    hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  have hpow : 2 ≤ r^k := hr.two_le.trans (by simpa using pow_le_pow_right₀ hr.one_le hk)
  have hab : ¬ r ∣ x (r^k-1) := fun h =>
    hnot (h.trans (x_dvd_of_le (by omega) (by omega)))
  have hcop := (hr.coprime_iff_not_dvd.mpr hab).pow_left k
  simp [c,hcop.symm.gcd_eq_one]

/-- This implication needs no higher-power deadline or analytic hypothesis. -/
theorem conjecture_of_no_full_squares (hsq : ∀ r : ℕ, r.Prime → c (r^2) ≠ r^2)
    (p : ℕ) (hp : p.Prime) (hpred : ¬ (p-2).Prime) : a (p-1) = p := by
  by_cases h5 : 5 ≤ p
  · by_contra hbad
    have hr := Nat.minFac_prime (show p-2 ≠ 1 by omega)
    exact hsq _ hr (failure_forces_pure_powers hp h5 hbad hr (Nat.minFac_dvd _)
      (by decide : 1 ≤ 2) (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < p-2) hpred))
  · have h2 := hp.two_le
    have hne4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    rcases (show p=2 ∨ p=3 by omega) with rfl | rfl <;> decide

private theorem prime_not_square_plus_two {r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hlarge : 11 < p) : p ≠ r^2+2 := by
  intro he
  by_cases hd : 3 ∣ r
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
    subst r
    omega
  · have hmod : r%3 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hres : r%3=1 ∨ r%3=2 := by omega
    have hs : (r*r)%3=1 := by
      rw [Nat.mul_mod]
      rcases hres with h | h <;> simp [h]
    have h3p : 3 ∣ p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [he,pow_two,Nat.add_mod,hs]
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega

/-- Only one local cube hypothesis is needed to reduce a failing predecessor to two
distinct prime factors. -/
theorem failure_predecessor_semiprime {p : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (hpred : ¬ (p-2).Prime) (hbad : a (p-1) ≠ p)
    (hcube : c ((p-2).minFac^3) ≠ (p-2).minFac^3) :
    ∃ r s : ℕ, r = (p-2).minFac ∧ r.Prime ∧ s.Prime ∧ r < s ∧ p-2 = r*s ∧ c (r^2)=r^2 := by
  let m := p-2
  let r := m.minFac
  have hm : 1 < m := by dsimp [m]; omega
  change ¬ m.Prime at hpred
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ m := Nat.minFac_dvd _
  have hsun : r^2 ≤ m := by simpa [r,pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) hpred
  have hsq := failure_forces_pure_powers hp (by omega) hbad hr hd (by decide : 1 ≤ 2) hsun
  have hlt : m < r^3 := by
    by_contra! h
    exact hcube (failure_forces_pure_powers hp (by omega) hbad hr hd (by decide : 1 ≤ 3) h)
  obtain ⟨s,hs⟩ := hd
  have hr2 := hr.two_le
  have hs2 : 2 ≤ s := by
    by_contra! h
    rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
    · simp [hs] at hm
    · apply hpred
      rw [hs,Nat.mul_one]
      exact hr
  have hsd : s ∣ m := ⟨r,by simpa [Nat.mul_comm] using hs⟩
  have hrs : r ≤ s := Nat.minFac_le_of_dvd hs2 hsd
  have hsp : s.Prime := by
    by_contra h
    have hsf := Nat.minFac_prime (show s ≠ 1 by omega)
    have hrf : r ≤ s.minFac := Nat.minFac_le_of_dvd hsf.two_le ((Nat.minFac_dvd _).trans hsd)
    have hss := Nat.minFac_sq_le_self (show 0 < s by omega) h
    have hrr : r*r ≤ s := (Nat.mul_le_mul hrf hrf).trans (by simpa [pow_two] using hss)
    have := Nat.mul_le_mul_left r hrr
    nlinarith
  have hne : r ≠ s := by
    intro he
    apply prime_not_square_plus_two hr hp hlarge
    have hsum : m+2=p := by dsimp [m]; omega
    rw [← hsum,hs,← he,pow_two]
  exact ⟨r,s,rfl,hr,hsp,by omega,hs,hsq⟩

/-- Repeated prime factors of the predecessor exclude a McEachen failure as soon
as the cube of its least prime factor does not carry its full index. -/
theorem fresh_of_nonsquarefree_predecessor {p l : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (hl : l.Prime) (hd : l^2 ∣ p-2)
    (hcube : c ((p-2).minFac^3) ≠ (p-2).minFac^3) : a (p-1)=p := by
  by_contra hb
  have hql : l ∣ p-2 := (dvd_pow_self l (by decide : 2 ≠ 0)).trans hd
  have hn : ¬ (p-2).Prime := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hl h).mp hql
    have hsize := Nat.le_of_dvd (show 0 < p-2 by omega) hd
    have := hl.two_le
    nlinarith
  obtain ⟨r,s,_,hr,hs,hrs,he,_⟩ := failure_predecessor_semiprime hp hlarge hn hb hcube
  rw [he] at hd hql
  rcases hl.dvd_mul.mp hql with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hr).mp h
    rw [pow_two] at hd
    have := (Nat.dvd_prime hs).1 (Nat.dvd_of_mul_dvd_mul_left hl.pos hd)
    have := hl.two_le
    omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hs).mp h
    rw [pow_two,Nat.mul_comm r l] at hd
    have := (Nat.dvd_prime hr).1 (Nat.dvd_of_mul_dvd_mul_left hl.pos hd)
    have := hl.two_le
    omega

end A135508McEachenSquares
