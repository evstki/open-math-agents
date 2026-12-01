import LcmCompanionPrimes

/-! Prime-index increments persist at twice the prime in the Cloitre LCM recurrence. -/

namespace LcmPrimeDoubling
open OeisA135508 A135508Research

private theorem early_even {j : ℕ} (hj : 4 ≤ j) : 2 ∣ x j :=
  (show 2 ∣ x 4 by decide).trans (x_dvd_of_le (by decide) hj)

private theorem predecessor_gives_entry {p : ℕ} (hp : 7 ≤ p)
    (h : Nat.Coprime (x (p-3)) (p-2)) : p ∣ x (p-1) := by
  have hc : c (p-2) = p-2 := by
    unfold c
    rw [show p-2-1 = p-3 by omega,h.gcd_eq_one,Nat.div_one]
  have hstep := x_succ (p-3) (by omega)
  rw [show p-3+1 = p-2 by omega,hc,show 2+(p-2) = p by omega] at hstep
  exact (show p ∣ x (p-2) by rw [hstep]; exact Nat.dvd_mul_left _ _).trans
    (x_dvd_of_le (by omega) (by omega))

/-- A prime fresh at its own index is still absent just before twice that index. -/
theorem fresh_to_double {p : ℕ} (hp : p.Prime) (hlarge : 7 ≤ p)
    (hfresh : ¬ p ∣ x (p-1)) : ¬ p ∣ x (2*p-1) := by
  intro hd
  obtain ⟨j,hj,hmax,hm⟩ := factor_of_dvd hp (2*p-1) (by omega) hd
  have hle := c_le j
  obtain ⟨t,ht⟩ := hm
  have ht2 : t ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show 3 ≤ t by omega)
    omega
  have ht1 : 0 < t := by
    by_contra! h
    have hzero : t = 0 := by omega
    simp [hzero] at ht
  let g := Nat.gcd (x (j-1)) j
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have he : g*c j = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hpodd : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  rcases (show t=1 ∨ t=2 by omega) with rfl | rfl
  · have hc : c j = p-2 := by omega
    rw [hc] at he
    have hg2 : g ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_right (p-2) (show 3 ≤ g by omega)
      omega
    have hjp : p-2 ≤ j := by omega
    let d := Nat.gcd (x (p-3)) (p-2)
    have hdx : d ∣ x (j-1) :=
      (Nat.gcd_dvd_left _ _).trans (x_dvd_of_le (by omega) (by omega))
    have hdj : d ∣ j := (Nat.gcd_dvd_right _ _).trans (hc ▸ c_dvd j)
    have hdg : d ∣ g := Nat.dvd_gcd hdx hdj
    have dpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    have dle : d ≤ g := Nat.le_of_dvd hg hdg
    have dn2 : d ≠ 2 := by
      intro hd2
      have h : d ∣ p-2 := Nat.gcd_dvd_right _ _
      rw [hd2] at h
      omega
    exact hfresh (predecessor_gives_entry hlarge (show d=1 by omega))
  · have hc : c j = 2*p-2 := by omega
    have hg1 : g=1 := by
      by_contra! h
      have := Nat.mul_le_mul_right (c j) (show 2 ≤ g by omega)
      omega
    have hjval : j=2*p-2 := by simpa [hg1,hc] using he.symm
    have heven : 2 ∣ g := Nat.dvd_gcd (early_even (by omega)) (by omega)
    omega

/-- At every prime p ≥ 5 the increments at p and 2p coincide. -/
theorem double_eq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c (2*p) = c p := by
  by_cases h7 : 7 ≤ p
  · have h2 := early_even (show 4 ≤ 2*p-1 by omega)
    by_cases hd : p ∣ x (p-1)
    · have hpd := hd.trans (x_dvd_of_le (by omega) (show p-1 ≤ 2*p-1 by omega))
      have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr
        (show ¬ 2 ∣ p from fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
          omega))
      have hb : 2*p ∣ x (2*p-1) := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
      simp only [c,Nat.gcd_eq_right hd,Nat.gcd_eq_right hb]
      rw [Nat.div_self (by omega),Nat.div_self (by omega)]
    · have hc := c_eq_of_a hp.two_le (a_prime_of_not_dvd hp hd)
      rw [hc]
      change (2*p)/Nat.gcd (x (2*p-1)) (2*p)=p
      rw [Nat.gcd_comm, Nat.mul_comm 2 p, Nat.gcd_mul_of_coprime_of_dvd
        (hp.coprime_iff_not_dvd.mpr (by simpa [Nat.mul_comm] using fresh_to_double hp h7 hd))
        (by simpa [Nat.mul_comm] using h2)]
      omega
  · have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    obtain rfl : p=5 := by omega
    decide

/-- A supplied square in a good prefix has a prime supplier that occurs at its own index. -/
theorem fresh_supplier_of_square_stock {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hsquare : p ∣ x (p^2-1))
    (hprior : ∀ j, 2 ≤ j → j < p^2 → c j = 1 ∨ (c j).Prime) :
    ∃ s : ℕ, s.Prime ∧ 7 ≤ s ∧ s < p^2 ∧ p ∣ 2+s ∧ c s = s := by
  have hp2 : 1 < p^2 := by nlinarith
  obtain ⟨j,hj,hjp,hdiv⟩ := factor_of_dvd hp (p^2-1) (by omega) hsquare
  let s := c j
  have hs : s.Prime := by
    rcases hprior j hj (by omega) with he | h
    · rw [he] at hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2+1) hdiv
      omega
    · exact h
  have hs0 : 0 < s := hs.pos
  have hs11 : 7 ≤ s := by
    have := Nat.le_of_dvd (show 0 < 2+s by omega) hdiv
    omega
  have hsj : s ≤ j := c_le j
  have hs_sq : s < p^2 := by omega
  have hcs : c s = s := by
    by_cases h : s+2=p
    · have hp' : (s+2).Prime := h ▸ hp
      exact c_eq_of_a hs.two_le (twin hs hp' (by omega)).1
    · have hps : p ≤ s := by
        obtain ⟨t,ht⟩ := hdiv
        change 2+s = p*t at ht
        by_contra! hsmall
        have hle : t ≤ 1 := by
          by_contra! ht2
          have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
          omega
        rcases (show t=0 ∨ t=1 by omega) with rfl | rfl <;> omega
      apply c_eq_of_a hs.two_le
      apply a_prime_of_not_dvd hs
      intro hx
      have hjx : s ∣ x (j-1) :=
        hx.trans (x_dvd_of_le (by omega) (by omega))
      have hdg : s ∣ Nat.gcd (x (j-1)) j := Nat.dvd_gcd hjx (c_dvd j)
      have hd2 : s*s ∣ j := by
        have he : Nat.gcd (x (j-1)) j * c j = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        exact he ▸ Nat.mul_dvd_mul hdg (dvd_refl s)
      have := Nat.le_of_dvd (show 0 < j by omega) hd2
      have := Nat.mul_le_mul hps hps
      have hstrict : j < p*p := by simpa [pow_two] using (show j < p^2 by omega)
      omega
  exact ⟨s,hs,hs11,hs_sq,hdiv,hcs⟩

/-- If a square deadline was met, the first composite cannot arise from the cube deadline. -/
theorem cube_deadline_of_square {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hsquare : p ∣ x (p^2-1))
    (hprior : ∀ j, 2 ≤ j → j < p^2 → c j = 1 ∨ (c j).Prime) :
    p^2 ∣ x (p^3-1) := by
  obtain ⟨s,hs,hs11,hs_sq,hdiv,hcs⟩ := fresh_supplier_of_square_stock hp hp11 hsquare hprior
  have hfirst : p ∣ x s := by
    have he := x_succ (s-1) (show 1 ≤ s-1 by omega)
    rw [show s-1+1=s by omega,hcs] at he
    rw [he]
    exact hdiv.trans (Nat.dvd_mul_left _ _)
  have he := x_succ (2*s-1) (show 1 ≤ 2*s-1 by omega)
  rw [show 2*s-1+1=2*s by omega,double_eq hs (by omega),hcs] at he
  have hsecond : p^2 ∣ x (2*s) := by
    rw [he,pow_two]
    exact Nat.mul_dvd_mul (hfirst.trans (x_dvd_of_le (by omega) (by omega))) hdiv
  apply hsecond.trans (x_dvd_of_le (by omega) ?_)
  have := Nat.mul_le_mul_right (p^2) (show 3 ≤ p by omega)
  have hbig : 2*s < p^3 := by nlinarith
  omega


/-- The verified value at r-2 suffices to decide a prime r with composite predecessor. -/
theorem fresh_of_good_predecessor {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hc : ¬ (r-2).Prime) (hgood : c (r-2) = 1 ∨ (c (r-2)).Prime) : c r = r := by
  apply c_eq_of_a hr.two_le (a_prime_of_not_dvd hr ?_)
  intro h
  have hcop := entry hr hr5 h
  have he : c (r-2) = r-2 := by
    unfold c
    rw [show r-2-1 = r-3 by omega,hcop.gcd_eq_one,Nat.div_one]
  rw [he] at hgood
  rcases hgood with h | h
  · omega
  · exact hc h

/-- Distinct ordinary prime companions each contribute at two disjoint indices. -/
theorem paired_companion_supply (p N : ℕ) (s : Finset ℕ) (hN : 1 ≤ N)
    (hs : ∀ r ∈ s, r.Prime ∧ 5 ≤ r ∧ 2*r ≤ N ∧ p ∣ r+2 ∧
        ¬ (r-2).Prime ∧ (c (r-2) = 1 ∨ (c (r-2)).Prime)) :
    p^(2*s.card) ∣ x N := by
  let d := s.image (fun r => 2*r)
  have hdis : Disjoint s d := by
    apply Finset.disjoint_left.mpr
    intro r hr hdr
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp hdr
    obtain ⟨hprime,hl,_⟩ := hs r hr
    have hd : 2 ∣ r := ⟨z,he.symm⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp hd
    omega
  have hcard : d.card = s.card :=
    Finset.card_image_of_injective s (fun a b (he : 2*a=2*b) => by omega)
  have hu : (s ∪ d).card = 2*s.card := by
    rw [Finset.card_union_of_disjoint hdis,hcard]; omega
  rw [← hu]
  apply LcmCompanionPrimes.power_of_indices p hN
  intro j hj
  rcases Finset.mem_union.mp hj with h | h
  · obtain ⟨hr,hl,hle,hd,hc,hg⟩ := hs j h
    exact ⟨hr.two_le,by omega,by rwa [fresh_of_good_predecessor hr hl hc hg,Nat.add_comm]⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp,hl,hle,hd,hc,hg⟩ := hs r hr
    exact ⟨by omega,hle,by rwa [double_eq hp hl,fresh_of_good_predecessor hp hl hc hg,Nat.add_comm]⟩

end LcmPrimeDoubling
