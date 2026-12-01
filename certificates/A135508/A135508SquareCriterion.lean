import LcmPrimeDoubling

/-! The finite ordinary-prime criterion for A135508. The higher and small-base
deadlines are stated separately so the finite and analytic inputs can both be used. -/
namespace A135508SquareCriterion
open OeisA135508 A135508Research LcmCompanionPrimes LcmPrimeDoubling

/-- An ordinary prime before the square can contribute p when its predecessor is composite. -/
def HasSupplier (p : ℕ) : Prop :=
  ∃ s : ℕ, s.Prime ∧ 5 ≤ s ∧ s < p^2 ∧ p ∣ 2+s ∧ ¬ (s-2).Prime

/-- Only the prefix strictly before the square is assumed good. -/
theorem supplier_iff_square_stock {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hgood : ∀ j, 2 ≤ j → j < p^2 → c j = 1 ∨ (c j).Prime) :
    HasSupplier p ↔ p ∣ x (p^2-1) := by
  constructor
  · rintro ⟨s,hs,h5,hlt,hdiv,hcomp⟩
    have hc := fresh_of_good_predecessor hs h5 hcomp (hgood _ (by omega) (by omega))
    have hx := x_succ (s-1) (show 1 ≤ s-1 by omega)
    rw [show s-1+1=s by omega,hc] at hx
    apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ s by omega) (show s ≤ p^2-1 by omega))
    rw [hx]
    exact hdiv.trans (Nat.dvd_mul_left _ _)
  · intro h
    obtain ⟨s,hs,h7,hlt,hdiv,hcs⟩ := fresh_supplier_of_square_stock hp hp11 h hgood
    have hs9 : 9 ≤ s := by
      have := Nat.le_of_dvd (show 0 < 2+s by omega) hdiv
      omega
    refine ⟨s,hs,by omega,hlt,hdiv,?_⟩
    intro htwin
    have he : s-2+2=s := by omega
    have ht := (twin htwin (he ▸ hs) (by omega)).2
    rw [a_eq (s-2+1) (by omega),show s-2+1+1=s by omega,hcs] at ht
    omega

/-- In a finite range, pure-prime increments are equivalent to an ordinary-prime
condition on the as-yet unchecked squares. -/
theorem good_prefix_iff_suppliers (N P : ℕ) (hP : 10 ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → p^2 ≤ N → p ∣ x (p^2-1))
    (hhigher : ∀ p e : ℕ, p.Prime → 1 ≤ e → p^(e+2) ≤ N →
      p^(e+1) ∣ x (p^(e+2)-1)) :
    (∀ n, 2 ≤ n → n ≤ N → c n = 1 ∨ (c n).Prime) ↔
    (∀ p : ℕ, p.Prime → P < p → p^2 ≤ N → HasSupplier p) := by
  constructor
  · intro hg p hp hlarge hle
    apply (supplier_iff_square_stock hp (by omega) (fun j hj hlt => hg j hj (by omega))).2
    by_contra hm
    have hbad := square_dvd_of_missed (e:=0) hp (by simpa using hm)
    exact (check_only_prime_powers N).1 hg p 0 hp hle hbad
  · intro hs n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hN
      by_contra! hbad
      have hpos : 0 < c n := Nat.div_pos (Nat.le_of_dvd (by omega)
        (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ (by omega))
      obtain ⟨p,e,_,hp,hle,hm⟩ := composite_power_deadline (by omega) (by omega) hbad.2
      cases e with
      | zero =>
        have hle' : p^2 ≤ n := hle
        have hstock : p ∣ x (p^2-1) := by
          by_cases h : p ≤ P
          · exact hsmall p hp h (by omega)
          · apply (supplier_iff_square_stock hp (by omega) (fun j hj hlt =>
              ih j (by omega) hj (by omega))).1
            exact hs p hp (by omega) (by omega)
        exact hm (by simpa using hstock)
      | succ e => exact hm (hhigher p (e+1) hp (by omega) (hle.trans hN))

end A135508SquareCriterion
