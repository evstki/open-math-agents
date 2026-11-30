import FormalConjectures.OEIS.«135508»
import Mathlib

/-! First entry of primes into the cumulative products of OEIS A135508.
The unbounded linear delay argument was proposed by @perturbedmuffin on the problem board.
The prerequisite lemmas in namespace A135508Research are from @alchemist2014, A135508Research.lean,
commit 10dae2298ad3c0d12cd4de0dfa7a2c744349916f (Apache-2.0).
Choosing the blocking primes larger than the index cofactor removes the need for
any bounds on the number of primes in arithmetic progressions. For each C,
all sufficiently large primes q in a suitable reduced subprogression satisfy
a(kq−1)=q for every k from 1 through C, with composite q−2. -/


/-
# Unconditional results on OEIS A135508 (McEachen's conjecture)

Research file, 2026-11-28. Author of this file: Claude Opus 5.5 (claude-opus-5-5), directed by
GitHub user alchemist2014. The p ≡ 2 (mod 3) case (`case_mod_three`) was independently formalized earlier on
Left to Solve by @harshshah1618 (reduction R1, 2026-11-26); it is reproved here only as a building block.

New relative to Cloitre, arXiv:2510.18891 v3 (where these are proved only under hypothesis C1):
* `twin` : for twin primes (p, p+2), p > 5:  a(p-1) = p  and  a(p+1) = 1   (cf. Prop 6.3, Cor 6.4).
* `prime_enters` : every prime l divides x(N) for some N  (via Dirichlet's theorem).
* `eventually_mod` : for each prime l, a(p-1) = p for all sufficiently large primes p ≡ 2 (mod l).
-/

namespace A135508Research
open OeisA135508

/-- c(k) := k / gcd(x(k-1), k), the multiplicative increment. -/
abbrev c (k : ℕ) : ℕ := k / Nat.gcd (x (k - 1)) k

lemma x_pos : ∀ n, 1 ≤ n → 0 < x n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have := x_pos (n + 1) (by omega)
    change 0 < 2 * x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)
    omega

lemma x_succ (n : ℕ) (hn : 1 ≤ n) : x (n + 1) = x n * (2 + c (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change 2 * x (k + 1) + Nat.lcm (x (k + 1)) (k + 2) = x (k + 1) * (2 + (k + 2) / Nat.gcd (x (k + 1)) (k + 2))
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

lemma c_le (k : ℕ) : c k ≤ k := Nat.div_le_self _ _

lemma c_dvd (k : ℕ) : c k ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma x_dvd_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : x m ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k hk ih => rw [x_succ k (by omega)]; exact ih.trans (Nat.dvd_mul_right _ _)

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = c (n + 1) := by
  rw [a, if_neg (by omega), x_succ n hn, Nat.mul_div_cancel_left _ (x_pos n hn)]
  simp

lemma x_four : x 4 = 60 := by decide

/-- If a prime `p` divides `x n` then it divides some factor `2 + c k`, `2 ≤ k ≤ n`. -/
lemma factor_of_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n, 1 ≤ n → p ∣ x n → ∃ k, 2 ≤ k ∧ k ≤ n ∧ p ∣ 2 + c k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro h; exact absurd (Nat.le_of_dvd one_pos (by simpa [x] using h)) (by have := hp.two_le; omega)
  | succ n hn ih =>
    intro h
    rw [x_succ n hn] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · obtain ⟨k, hk2, hkn, hk⟩ := ih h1
      exact ⟨k, hk2, by omega, hk⟩
    · exact ⟨n + 1, by omega, le_rfl, h2⟩

/-- Entry lemma: if `p ≥ 5` is prime and `p ∣ x (p - 1)`, then `x (p - 3)` and `p - 2` are coprime. -/
lemma entry {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p ∣ x (p - 1)) :
    Nat.Coprime (x (p - 3)) (p - 2) := by
  obtain ⟨k, hk2, hkp, hdk⟩ := factor_of_dvd hp (p - 1) (by omega) h
  have hck : c k ≤ k := c_le k
  have hpos : 0 < 2 + c k := by omega
  have hle : p ≤ 2 + c k := Nat.le_of_dvd hpos hdk
  have hc : c k = p - 2 := by
    obtain ⟨t, ht⟩ := hdk
    rcases t with _ | _ | t
    · omega
    · omega
    · have : p * 2 ≤ p * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  -- (p - 2) ∣ k and k ≤ p - 1 force k = p - 2
  have hdvd : p - 2 ∣ k := hc ▸ c_dvd k
  have hk : k = p - 2 := by
    obtain ⟨t, ht⟩ := hdvd
    rcases t with _ | _ | t
    · omega
    · omega
    · have : (p - 2) * 2 ≤ (p - 2) * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  subst hk
  -- c (p - 2) = p - 2 means the gcd is 1
  have hg : Nat.gcd (x (p - 2 - 1)) (p - 2) ∣ p - 2 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd (x (p - 2 - 1)) (p - 2) := Nat.gcd_pos_of_pos_right _ (by omega)
  have h1 : Nat.gcd (x (p - 2 - 1)) (p - 2) = 1 := by
    have := Nat.div_mul_cancel hg
    unfold c at hc
    rw [hc] at this
    have h' : (p - 2) * Nat.gcd (x (p - 2 - 1)) (p - 2) = (p - 2) * 1 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have e : p - 2 - 1 = p - 3 := by omega
  rw [e] at h1
  exact h1

/-- `a (p - 1) = p` exactly when the prime `p` does not divide `x (p - 1)`. -/
lemma a_prime_of_not_dvd {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ x (p - 1)) : a (p - 1) = p := by
  have h2 := hp.two_le
  rw [a_eq _ (by omega), Nat.sub_add_cancel (by omega)]
  have hc : Nat.Coprime (x (p - 1)) p := (hp.coprime_iff_not_dvd.mpr h).symm
  unfold c
  rw [show p - 1 = p - 1 from rfl, hc.gcd_eq_one, Nat.div_one]

/-- Transfer: if a prime `l` divides `x N`, then `a (p - 1) = p` for every prime `p ≥ N + 4`
with `l ∣ p - 2`. -/
theorem transfer {l N p : ℕ} (hl : l.Prime) (hN : 1 ≤ N) (hlN : l ∣ x N)
    (hp : p.Prime) (hpN : N + 4 ≤ p) (hlp : l ∣ p - 2) : a (p - 1) = p := by
  apply a_prime_of_not_dvd hp
  intro h
  have hcop := entry hp (by omega) h
  have h1 : l ∣ x (p - 3) := hlN.trans (x_dvd_of_le hN (by omega))
  have := Nat.dvd_gcd h1 hlp
  rw [hcop.gcd_eq_one] at this
  exact hl.one_lt.ne' (Nat.dvd_one.mp this)

lemma c_eq_of_a {p : ℕ} (hp : 2 ≤ p) (ha : a (p - 1) = p) : c p = p := by
  have := a_eq (p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  rw [← this, ha]

lemma x_at_fresh {p : ℕ} (hp : 2 ≤ p) (ha : a (p - 1) = p) : x p = x (p - 1) * (2 + p) := by
  have := x_succ (p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), c_eq_of_a hp ha] at this
  exact this

/-- McEachen's conjecture for primes `p ≡ 2 (mod 3)` (also on Left to Solve, @harshshah1618). -/
theorem case_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (h5 : p ≠ 5) : a (p - 1) = p := by
  by_cases h2 : p = 2
  · subst h2; decide
  have hp2 := hp.two_le
  have h8 : p ≠ 8 := by rintro rfl; exact absurd hp (by decide)
  have h11 : 11 ≤ p := by omega
  exact transfer Nat.prime_three (N := 4) (by norm_num) (by rw [x_four]; norm_num) hp (by omega)
    (by omega)

/-- Twin primes, unconditionally (Cloitre's Prop 6.3 / Cor 6.4 assume hypothesis C1). -/
theorem twin {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 < p) :
    a (p - 1) = p ∧ a (p + 1) = 1 := by
  have h3 : p % 3 = 2 := by
    have hp3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    have hq3 : ¬ 3 ∣ p + 2 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
    omega
  have ha := case_mod_three hp h3 (by omega)
  refine ⟨ha, ?_⟩
  -- x p = x (p-1) * (2 + p), so (p+2) ∣ x p ∣ x (p+1)
  have hxp : x p = x (p - 1) * (2 + p) := x_at_fresh (by omega) ha
  have hd : p + 2 ∣ x (p + 1) :=
    (show p + 2 ∣ x p by rw [hxp]; exact ⟨x (p - 1), by ring⟩).trans (x_dvd_of_le (by omega) (by omega))
  rw [a_eq _ (by omega)]
  unfold c
  rw [show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega,
    Nat.gcd_eq_right hd, Nat.div_self (by omega)]

/-- Every prime eventually divides `x`. Uses Dirichlet's theorem (Mathlib). -/
theorem prime_enters {l : ℕ} (hl : l.Prime) : ∃ N, 1 ≤ N ∧ l ∣ x N := by
  by_cases h2 : l = 2
  · exact ⟨4, by norm_num, by rw [h2, x_four]; norm_num⟩
  by_cases h3 : l = 3
  · exact ⟨4, by norm_num, by rw [h3, x_four]; norm_num⟩
  have hl5 : 5 ≤ l := by
    have := hl.two_le
    have h4 : l ≠ 4 := by rintro rfl; exact absurd hl (by decide)
    omega
  have hl3 : ¬ 3 ∣ l := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h).symm
  -- residue r0 with r0 ≡ -2 (mod l) and r0 ≡ 2 (mod 3)
  set r0 := if l % 3 = 1 then l - 2 else 2 * l - 2 with hr0
  have hr03 : r0 % 3 = 2 := by rw [hr0]; split_ifs <;> omega
  have hr0l : l ∣ r0 + 2 := by
    rw [hr0]; split_ifs
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  have hcop : Nat.Coprime r0 (3 * l) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      have h22 : l ∣ 2 := (Nat.dvd_add_right hd).mp hr0l
      have := Nat.le_of_dvd (by norm_num) h22; omega
  have : NeZero (3 * l) := ⟨by omega⟩
  obtain ⟨r, hr5, hr, hrmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime r0 (3 * l)).mpr hcop) 5
  rw [ZMod.natCast_eq_natCast_iff'] at hrmod
  have hr3 : r % 3 = 2 := by
    have h := congrArg (· % 3) hrmod
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro l rfl), Nat.mod_mod_of_dvd _ (Dvd.intro l rfl)] at h
    omega
  have hrl : l ∣ r + 2 := by
    have h := congrArg (· % l) hrmod
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 3 rfl), Nat.mod_mod_of_dvd _ (Dvd.intro_left 3 rfl)] at h
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hr0l
  have ha := case_mod_three hr hr3 (by omega)
  refine ⟨r, by omega, ?_⟩
  rw [x_at_fresh (by omega) ha]
  exact (show l ∣ 2 + r by rwa [add_comm]).trans (Dvd.intro_left (x (r - 1)) rfl)

/-- For each prime `l`, McEachen's conclusion holds for all large primes `p ≡ 2 (mod l)`. -/
theorem eventually_mod {l : ℕ} (hl : l.Prime) :
    ∃ M, ∀ p, p.Prime → l ∣ p - 2 → M < p → a (p - 1) = p := by
  obtain ⟨N, hN, hlN⟩ := prime_enters hl
  exact ⟨N + 3, fun p hp hlp hM => transfer hl hN hlN hp (by omega) hlp⟩

end A135508Research


namespace LcmDelayedPrimes
open OeisA135508 A135508Research Finset

private theorem all_small_prime_entries (L : ℕ) :
    ∃ N, 1 ≤ N ∧ ∀ l ≤ L, l.Prime → l ∣ x N := by
  induction L with
  | zero => exact ⟨1,by omega,fun l hl hp => by have := hp.two_le; omega⟩
  | succ L ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases hp : (L+1).Prime
    · obtain ⟨M,hM,he⟩ := prime_enters hp
      refine ⟨max N M,by omega,fun l hl hlp => ?_⟩
      rcases le_or_gt l L with hle | hgt
      · exact (h l hle hlp).trans (x_dvd_of_le hN (le_max_left _ _))
      · have : l = L+1 := by omega
        exact this ▸ he.trans (x_dvd_of_le hM (le_max_right _ _))
    · exact ⟨N,hN,fun l hl hlp => h l (by by_contra! hn; exact hp (by rwa [show L+1=l by omega])) hlp⟩

private theorem obstruction {C q N W : ℕ} (hC : 1 ≤ C) (hq : q.Prime)
    (hlarge : N+4 ≤ q) (hN : 1 ≤ N)
    (hentry : ∀ l ≤ W, l.Prime → l ∣ x N)
    (block : ∀ t, 1 ≤ t → t ≤ C+1 → ∃ l, l.Prime ∧ 2*C < l ∧ l ≤ W ∧ q*t ≡ 2 [MOD l]) :
    ¬ q ∣ x (C*q) := by
  intro he
  obtain ⟨k,hk,hbound,hqk⟩ := factor_of_dvd hq (C*q) (by nlinarith) he
  obtain ⟨t,ht⟩ := hqk
  have hck := c_le k
  have ht1 : 1 ≤ t := by
    by_contra! hh
    have ht0 : t=0 := by omega
    rw [ht0,Nat.mul_zero] at ht
    omega
  have ht2 : t ≤ C+1 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left q (show C+2 ≤ t by omega)
    nlinarith
  obtain ⟨l,hl,hCl,hW,hm⟩ := block t ht1 ht2
  have hqle : q ≤ 2+c k := by nlinarith [Nat.mul_le_mul_left q ht1]
  have hbefore : N ≤ k-1 := by omega
  have hcx : l ∣ x (k-1) := (hentry l hW hl).trans (x_dvd_of_le hN hbefore)
  have hc : l ∣ c k := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 2 (by simpa [ht] using hm))
  have hk' := Nat.div_mul_cancel (Nat.gcd_dvd_right (x (k-1)) k)
  change c k * Nat.gcd (x (k-1)) k = k at hk'
  have hgl : l ∣ Nat.gcd (x (k-1)) k := Nat.dvd_gcd hcx (hc.trans (c_dvd k))
  have hgp := Nat.gcd_pos_of_pos_right (x (k-1)) (show 0<k by omega)
  have hle := Nat.le_of_dvd hgp hgl
  have hbig := Nat.mul_le_mul_left (c k) (show 2*C+1 ≤ Nat.gcd (x (k-1)) k by omega)
  nlinarith [Nat.mul_le_mul_left C (show q ≤ 2*c k by omega)]

private def slab (H t : ℕ) := t*H.factorial-1

private theorem slab_spec {H t : ℕ} (hH : 4 ≤ H) (ht : 1 ≤ t) :
    let l := (slab H t).minFac
    l.Prime ∧ H < l ∧ l ∣ slab H t ∧ 2*H.factorial*t ≡ 2 [MOD l] := by
  let F := H.factorial
  have hF : 24 ≤ F := (show (4 : ℕ).factorial ≤ H.factorial from Nat.factorial_le hH)
  have hprod : 2 ≤ t*F := by nlinarith [Nat.mul_le_mul_right F ht]
  have hsucc : slab H t+1=t*F := by unfold slab; dsimp [F] at *; omega
  let l := (slab H t).minFac
  have hgt : 1 < slab H t := by nlinarith [Nat.mul_le_mul_right F ht]
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hdiv : l ∣ slab H t := Nat.minFac_dvd _
  have hnot : ¬ l ∣ F := by
    intro hd
    have hboth : l ∣ slab H t+1 := hsucc ▸ hd.trans (Nat.dvd_mul_left _ _)
    exact hl.not_dvd_one ((Nat.dvd_add_right hdiv).mp hboth)
  refine ⟨hl,lt_of_not_ge (fun h => hnot (Nat.dvd_factorial hl.pos h)),hdiv,?_⟩
  have hz := (Nat.modEq_zero_iff_dvd.mpr hdiv).mul_left 2
  have he := hz.add_right 2
  convert he using 1
  dsimp [F] at *
  nlinarith

/-- In every reduced arithmetic progression there is a whole reduced subprogression
whose sufficiently large primes enter the cumulative product later than C times the prime. -/
theorem delayed_progression (C d r : ℕ) (hC : 1 ≤ C) (hd : 0 < d) (hr : r.Coprime d) :
    ∃ D R N : ℕ, 0 < D ∧ R.Coprime D ∧
      ∀ q ≥ N, q.Prime → q ≡ R [MOD D] →
        q ≡ r [MOD d] ∧ ¬ (q-2).Prime ∧ ¬ q ∣ x (C*q) := by
  let H := 2*C+d+4
  have hH : 4 ≤ H := by dsimp [H]; omega
  let S := Icc 1 (C+1)
  let l (t : ℕ) := (slab H t).minFac
  let W := ∏ t ∈ S, l t
  have sp (t) (ht : t ∈ S) := slab_spec hH (t := t) (mem_Icc.mp ht).1
  have pos : 0 < W := Finset.prod_pos fun t ht => (sp t ht).1.pos
  have coD : d.Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    have hs := sp t ht
    have hlt := hs.2.1
    apply (hs.1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have := Nat.le_of_dvd hd h
    dsimp [l,H] at *
    omega
  have coA : (2*H.factorial).Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    have hs := sp t ht
    apply (hs.1.coprime_iff_not_dvd.mpr ?_).symm
    rw [hs.1.dvd_mul,hs.1.dvd_factorial]
    have hl := hs.2.1
    exact not_or.mpr ⟨fun hh => by have := Nat.le_of_dvd (by decide : 0<2) hh; omega,by omega⟩
  let R := Nat.chineseRemainder coD r (2*H.factorial)
  have hRD : R.val.Coprime d := R.property.1.gcd_eq.trans hr
  have hRW : R.val.Coprime W := R.property.2.gcd_eq.trans coA
  obtain ⟨N,hN,hn⟩ := all_small_prime_entries W
  refine ⟨d*W,R.val,N+W+5,Nat.mul_pos hd pos,hRD.mul_right hRW,?_⟩
  intro q hq hp hcon
  have block (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ C+1) :
      ∃ l, l.Prime ∧ 2*C < l ∧ l ≤ W ∧ q*t ≡ 2 [MOD l] := by
    have hm : t ∈ S := mem_Icc.mpr ⟨ht,ht'⟩
    have hs := sp t hm
    have hdiv : l t ∣ W := Finset.dvd_prod_of_mem l hm
    have h1 := (hcon.of_dvd (dvd_mul_left W d)).trans R.property.2
    exact ⟨l t,hs.1,lt_of_le_of_lt (by dsimp [H]; omega) hs.2.1,Nat.le_of_dvd pos hdiv,
      ((h1.of_dvd hdiv).mul_right t).trans hs.2.2.2⟩
  obtain ⟨l,hl,_,hlW,hlcon⟩ := block 1 le_rfl (by omega)
  have hlq : l ∣ q-2 := (Nat.modEq_iff_dvd' (by omega)).mp (by simpa using hlcon.symm)
  have hcomp : ¬ (q-2).Prime := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hl h).mp hlq
    omega
  exact ⟨(hcon.of_dvd (dvd_mul_right _ _)).trans R.property.1,hcomp,
    obstruction hC hp (by omega) hN hn block⟩

theorem arbitrarily_delayed_primes (C d r B : ℕ) (hC : 1 ≤ C) (hd : 0 < d) (hr : r.Coprime d) :
    ∃ q > B, q.Prime ∧ q ≡ r [MOD d] ∧ ¬ q ∣ x (C*q) := by
  obtain ⟨D,R,N,hD,hR,h⟩ := delayed_progression C d r hC hd hr
  obtain ⟨q,hq,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N B) hD.ne' hR
  obtain ⟨hr,_,habs⟩ := h q (by omega) hp hm
  exact ⟨q,by omega,hp,hr,habs⟩

/-- Each positive odd integer divides increment factors at arbitrarily late prime indices. -/
private theorem odd_factor_late {u : ℕ} (hu : Odd u) (T : ℕ) :
    ∃ j > T, 2 ≤ j ∧ u ∣ 2+c j := by
  by_cases hu1 : u=1
  · exact ⟨T+2,by omega,by omega,by simp [hu1]⟩
  have hu2 : 2 ≤ u := by obtain ⟨t,ht⟩ := hu; omega
  obtain ⟨b,hb,hbp⟩ := Nat.exists_infinite_primes (u+3)
  obtain ⟨N,hN,he⟩ := prime_enters hbp
  have hbu : u.Coprime b :=
    (hbp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega : 0<u) h; omega)).symm
  let R := Nat.chineseRemainder hbu (u-2) 2
  have hRu : R.val.Coprime u := R.property.1.gcd_eq.trans ((Nat.coprime_self_sub_left hu2).2 hu.coprime_two_left)
  have hRb : R.val.Coprime b := R.property.2.gcd_eq.trans
    ((hbp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)).symm)
  obtain ⟨j,hj,hjp,hjR⟩ := Nat.forall_exists_prime_gt_and_modEq (T+N+5)
    (Nat.mul_ne_zero (by omega : u≠0) hbp.ne_zero) (hRu.mul_right hRb)
  have hjb := (hjR.of_dvd (dvd_mul_left b u)).trans R.property.2
  have hju := (hjR.of_dvd (dvd_mul_right u b)).trans R.property.1
  have hc := c_eq_of_a hjp.two_le (transfer hbp hN he hjp (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 hjb.symm))
  refine ⟨j,by omega,by omega,?_⟩
  rw [hc,add_comm]
  have hh := hju.add_right 2
  rw [Nat.sub_add_cancel hu2] at hh
  exact (hh.dvd_iff dvd_rfl).mpr dvd_rfl

private theorem two_powers_enter (e : ℕ) : ∃ N, 1 ≤ N ∧ 2^e ∣ x N := by
  induction e with
  | zero => exact ⟨1,by omega,by simp⟩
  | succ e ih =>
    obtain ⟨N,hN,h⟩ := ih
    let P := 2^(e+1)
    let k := (N+1)*P
    have hP : 1 ≤ P := by dsimp [P]; exact Nat.one_le_two_pow
    have hk : N+1 ≤ k := by simpa [k] using Nat.mul_le_mul_left (N+1) hP
    have hbefore := x_dvd_of_le hN (show N ≤ k-1 by omega)
    refine ⟨k,by omega,?_⟩
    by_cases hpast : P ∣ x (k-1)
    · exact hpast.trans (x_dvd_of_le (by omega) (by omega))
    have hc : 2 ∣ c k := by
      by_contra hn
      have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left (e+1)
      have hprod : P ∣ c k * Nat.gcd (x (k-1)) k := by
        rw [show c k * Nat.gcd (x (k-1)) k = k from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
        exact Nat.dvd_mul_left P _
      exact hpast ((cop.dvd_of_dvd_mul_left hprod).trans (Nat.gcd_dvd_left _ _))
    have eqk : x k = x (k-1)*(2+c k) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using x_succ (k-1) (by omega)
    rw [eqk,pow_succ]
    exact Nat.mul_dvd_mul (h.trans hbefore) (dvd_add dvd_rfl hc)

/-- The cumulative product eventually contains every positive integer, with its multiplicities. -/
theorem all_integers_enter (m : ℕ) (hm : 0 < m) : ∃ N, 1 ≤ N ∧ m ∣ x N := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨K,hK,hpow⟩ := two_powers_enter e
  obtain ⟨j,hj,h2,hodd⟩ := odd_factor_late hu K
  refine ⟨j,by omega,?_⟩
  have eqj : x j = x (j-1)*(2+c j) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using x_succ (j-1) (by omega)
  rw [eqj]
  exact Nat.mul_dvd_mul (hpow.trans (x_dvd_of_le hK (by omega))) hodd

/-- All sufficiently large primes in a reduced subprogression occur at each
of their first C multiples (using OEIS indexing, the terms are a(kq−1)). -/
theorem repeated_prime_progression (C d r : ℕ) (hC : 1 ≤ C) (hd : 0 < d) (hr : r.Coprime d) :
    ∃ D R N : ℕ, 0 < D ∧ R.Coprime D ∧ ∀ q ≥ N, q.Prime → q ≡ R [MOD D] →
      q ≡ r [MOD d] ∧ ¬ (q-2).Prime ∧ ∀ k, 1 ≤ k → k ≤ C → a (k*q-1) = q := by
  obtain ⟨D,R,U,hD,hR,H⟩ := delayed_progression C d r hC hd hr
  obtain ⟨V,hV,hfac⟩ := all_integers_enter C.factorial (Nat.factorial_pos C)
  refine ⟨D,R,U+V+4,hD,hR,?_⟩
  intro q hq hp hcon
  obtain ⟨hres,hcom,habs⟩ := H q (by omega) hp hcon
  refine ⟨hres,hcom,?_⟩
  intro k hk1 hkC
  have hkq := Nat.mul_le_mul_right q hk1
  have hle : k*q-1 ≤ C*q := by have := Nat.mul_le_mul_right q hkC; omega
  have hpre : V ≤ k*q-1 := by omega
  have hn : ¬q ∣ x (k*q-1) := fun hh => habs (hh.trans (x_dvd_of_le (by omega) hle))
  have hkx := (Nat.dvd_factorial hk1 hkC).trans (hfac.trans (x_dvd_of_le hV hpre))
  rw [a_eq _ (by omega), Nat.sub_add_cancel (by omega)]
  unfold c
  rw [Nat.gcd_comm, mul_comm k q, Nat.gcd_mul_of_coprime_of_dvd (hp.coprime_iff_not_dvd.mpr (by simpa [mul_comm] using hn)) (by simpa [mul_comm] using hkx)]
  exact Nat.mul_div_cancel _ hk1

/-- Infinitely many eligible primes in the 1 mod 3 branch satisfy McEachen's
conclusion even when all prime divisors of p−2 exceed an arbitrary bound.
The same prime occurs at its first C multiples. -/
theorem rough_composite_predecessors (C L B : ℕ) (hC : 1 ≤ C) :
    ∃ q > B, q.Prime ∧ q % 3 = 1 ∧ ¬ (q-2).Prime ∧
      L < (q-2).minFac ∧ ∀ k, 1 ≤ k → k ≤ C → a (k*q-1) = q := by
  let d := (L+3).factorial
  obtain ⟨D,R,N,hD,hR,h⟩ := repeated_prime_progression C d 1 hC
    (Nat.factorial_pos _) (Nat.coprime_one_left _)
  obtain ⟨q,hq,hp,hcon⟩ := Nat.forall_exists_prime_gt_and_modEq (N+B+5) hD.ne' hR
  obtain ⟨hres,hcomp,hrep⟩ := h q (by omega) hp hcon
  have h3 := hres.of_dvd (Nat.dvd_factorial (by decide : 0<3) (show 3≤L+3 by omega))
  have hrough : L < (q-2).minFac := by
    by_contra! hle
    let l := (q-2).minFac
    have hl : l.Prime := Nat.minFac_prime (by omega)
    have hlq : l ∣ q-2 := Nat.minFac_dvd _
    have hld : l ∣ d := Nat.dvd_factorial hl.pos (by dsimp [l]; omega)
    have hl1 : l ∣ q-1 := (Nat.modEq_iff_dvd' (by omega)).mp (hres.of_dvd hld).symm
    rw [show q-1=(q-2)+1 by omega] at hl1
    exact hl.not_dvd_one ((Nat.dvd_add_right hlq).mp hl1)
  exact ⟨q,by omega,hp,h3,hcomp,hrough,hrep⟩

end LcmDelayedPrimes
#print axioms LcmDelayedPrimes.arbitrarily_delayed_primes

#print axioms LcmDelayedPrimes.all_integers_enter
#print axioms LcmDelayedPrimes.repeated_prime_progression

#print axioms LcmDelayedPrimes.rough_composite_predecessors
