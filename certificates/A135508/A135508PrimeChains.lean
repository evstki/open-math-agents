import LcmPrimeRepetitions

/-! Positive certificates for the registered McEachen prime-index assertion. -/
namespace A135508PrimeChains
open OeisA135508 A135508Research

def Anchor (p : ℕ) : Prop := p.Prime ∧ (p=3 ∨ p=7 ∨ (p%3=2 ∧ p≠5))
def Eligible (p : ℕ) : Prop := p.Prime ∧ (p=7 ∨ ¬ (p-2).Prime)
def Edge (q p : ℕ) : Prop := q+4 ≤ p ∧ 1 < Nat.gcd (q+2) (p-2)

inductive Cert : ℕ → Prop where
  | anchor {p} : Anchor p → Cert p
  | step {q p} : Cert q → p.Prime → Edge q p → Cert p

theorem Cert.prime {p : ℕ} (h : Cert p) : p.Prime := by
  cases h with
  | anchor h => exact h.1
  | step _ hp _ => exact hp

theorem edge_fresh {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (he : Edge q p)
    (hf : a (q-1)=q) : a (p-1)=p := by
  obtain ⟨hle,hg⟩ := he
  let d := Nat.gcd (q+2) (p-2)
  have hl := Nat.minFac_prime (show d≠1 by change Nat.gcd (q+2) (p-2) ≠ 1; omega)
  have hd := Nat.minFac_dvd d
  have hs : q+2 ∣ x q := by
    rw [x_at_fresh hq.two_le hf, Nat.add_comm 2 q]
    exact Nat.dvd_mul_left _ _
  exact transfer hl (by have := hq.two_le; omega)
    ((hd.trans (Nat.gcd_dvd_left _ _)).trans hs) hp hle (hd.trans (Nat.gcd_dvd_right _ _))

theorem Cert.sound {p : ℕ} (h : Cert p) : a (p-1)=p := by
  induction h with
  | anchor ha =>
    obtain ⟨hp,h|h|⟨h,h5⟩⟩ := ha
    · subst_vars; decide
    · subst_vars; decide
    · exact case_mod_three hp h h5
  | step h hp he ih => exact edge_fresh h.prime hp he ih

/-- A purely ordinary-prime condition sufficient for every eligible target through N. -/
theorem prefix_of_cover (N : ℕ)
    (cover : ∀ p ≤ N, Eligible p → Anchor p ∨ ∃ q, Eligible q ∧ Edge q p) :
    ∀ p ≤ N, Eligible p → Cert p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hN hp
    rcases cover p hN hp with ha | ⟨q,hq,he⟩
    · exact Cert.anchor ha
    · have hlt : q<p := by have := he.1; omega
      exact Cert.step (ih q hlt (by omega) hq) hp.1 he

end A135508PrimeChains
