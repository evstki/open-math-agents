import LcmPrimeRepetitions

/-! A sieve of prime divisors for the first failure of McEachen's conjecture. -/
namespace A135508McEachenSieve
open OeisA135508 A135508Research

def stock : ℕ → ℕ
  | 0 => x 0
  | n+1 => if n+1 ≤ 4 then x (n+1) else
      if (stock n).Coprime (n+1) then stock n * (2+(n+1)) else stock n

private theorem coprime_iff_of_support {u v t : ℕ}
    (h : ∀ l : ℕ, l.Prime → (l ∣ u ↔ l ∣ v)) : u.Coprime t ↔ v.Coprime t := by
  constructor
  · intro hu
    by_contra hv
    obtain ⟨l,hl,hv,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp hv
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,(h l hl).2 hv,ht⟩) hu
  · intro hv
    by_contra hu
    obtain ⟨l,hl,hu,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,(h l hl).1 hu,ht⟩) hv

private theorem fresh_iff_coprime {i : ℕ} (hi : 0 < i) : c i=i ↔ (x (i-1)).Coprime i := by
  constructor
  · intro hc
    have he : Nat.gcd (x (i-1)) i * c i = i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    rw [hc] at he
    change Nat.gcd (x (i-1)) i = 1
    nlinarith [Nat.gcd_pos_of_pos_right (x (i-1)) hi]
  · intro h
    simp [c,h.gcd_eq_one]

/-- Through a prefix where each occurring label at least five is fresh at its own
index, the two stock products have identical prime divisors. -/
theorem match_support {N : ℕ} (hown : ∀ i, 5 ≤ i → i ≤ N → 5 ≤ c i → c (c i)=c i) :
    ∀ n ≤ N, ∀ l : ℕ, l.Prime → (l ∣ stock n ↔ l ∣ x n) := by
  intro n
  induction n with
  | zero => intro _ l hl; rfl
  | succ n ih =>
    intro hN l hl
    by_cases h4 : n+1 ≤ 4
    · simp [stock,h4]
    have hn : 4 ≤ n := by omega
    have hprime := ih (by omega : n ≤ N)
    have htest := coprime_iff_of_support (t:=n+1) hprime
    have hcrit := fresh_iff_coprime (i:=n+1) (by omega)
    simp only [Nat.add_one_sub_one] at hcrit
    rw [stock,if_neg h4,x_succ n (by omega)]
    by_cases hyes : (stock n).Coprime (n+1)
    · rw [if_pos hyes,hcrit.2 (htest.1 hyes),hl.dvd_mul,hl.dvd_mul,hprime l hl]
    · rw [if_neg hyes,hl.dvd_mul,hprime l hl]
      symm
      apply or_iff_left_of_imp
      intro hd
      by_cases hsmall : c (n+1) ≤ 4
      · have hb : 2+c (n+1) ∣ 60 := by
          interval_cases e : c (n+1) <;> decide
        exact hd.trans ((x_four ▸ hb).trans (x_dvd_of_le (by decide) hn))
      · let d := c (n+1)
        have hd5 : 5 ≤ d := by dsimp [d]; omega
        have hle : d ≤ n := by
          have hlt : c (n+1) ≠ n+1 := fun h => hyes (htest.2 (hcrit.1 h))
          have := c_le (n+1)
          dsimp [d]; omega
        have he := hown (n+1) (by omega) hN hd5
        have hx := x_succ (d-1) (show 1 ≤ d-1 by omega)
        rw [show d-1+1=d by omega,he] at hx
        apply hd.trans (Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ d by omega) hle))
        rw [hx]
        exact Nat.dvd_mul_left _ _

def Detector (S : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ N → ¬ (p-2).Prime → ¬ p ∣ S (p-1)

theorem detector_iff_registered (N : ℕ) : Detector x N ↔
    ∀ p : ℕ, p.Prime → p ≤ N → ¬ (p-2).Prime → a (p-1)=p := by
  constructor
  · intro h p hp hpN hpred
    exact a_prime_of_not_dvd hp (h p hp hpN hpred)
  · intro h p hp hpN hpred hd
    have hc := c_eq_of_a hp.two_le (h p hp hpN hpred)
    unfold c at hc
    rw [Nat.gcd_eq_right hd,Nat.div_self hp.pos] at hc
    have := hp.two_le
    omega

/-- The first omission of a prime with nonprime predecessor is the same in both
processes. The freshness hypothesis is only needed before the actual first failure. -/
theorem same_first_failure (N : ℕ)
    (hown : ∀ i, 5 ≤ i → i ≤ N → Detector x i → 5 ≤ c i → c (c i)=c i) :
    Detector x N ↔ Detector stock N := by
  constructor
  · intro hx p hp hpN hpred hd
    have hm := match_support (N:=N) (fun i hi hiN => hown i hi hiN
      (fun r hr hri => hx r hr (hri.trans hiN)))
    exact hx p hp hpN hpred ((hm (p-1) (by omega) p hp).1 hd)
  · intro hs p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpN hpred hd
      have hdet : Detector x (p-1) := by
        intro r hr hrp
        exact ih r (by have := hp.two_le; omega) hr (by omega)
      have hm := match_support (N:=p-1) (fun i hi hiN => hown i hi (by omega)
        (fun r hr hri => hdet r hr (hri.trans hiN)))
      exact hs p hp hpN hpred ((hm (p-1) le_rfl p hp).2 hd)

/-- The two structural inputs needed from the higher-power deadline results. -/
theorem registered_iff_sieve (N : ℕ)
    (hcomposite : ∀ i ≤ N, 5 ≤ c i → ¬ (c i).Prime → c (c i)=c i)
    (htwins : ∀ i ≤ N, 5 ≤ c i → (c i).Prime → (c i-2).Prime → c i=7) :
    (∀ p : ℕ, p.Prime → p ≤ N → ¬ (p-2).Prime → a (p-1)=p) ↔ Detector stock N := by
  rw [← detector_iff_registered]
  apply same_first_failure
  intro i _ hi hdet hlarge
  by_cases hp : (c i).Prime
  · by_cases ht : (c i-2).Prime
    · rw [htwins i hi hlarge hp ht]
      decide
    · exact c_eq_of_a hp.two_le ((detector_iff_registered i).1 hdet _ hp (c_le i) ht)
  · exact hcomposite i hi hlarge hp

end A135508McEachenSieve
