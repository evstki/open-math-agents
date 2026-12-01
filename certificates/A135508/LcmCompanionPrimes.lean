import LcmPrimeRepetitions

/-! Finite divisibility lemmas for the companion primes in the A135508 density estimate. -/

namespace LcmCompanionPrimes
open OeisA135508 A135508Research Finset

/-- Each selected index adds one copy of the divisor to the cumulative product. -/
theorem power_of_indices (l : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ)
    (hs : ∀ r ∈ s, 2 ≤ r ∧ r ≤ N ∧ l ∣ 2 + c r) : l^s.card ∣ x N := by
  induction N, hN using Nat.le_induction generalizing s with
  | base =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have := hs r hr
      omega
    simp [he]
  | succ N hN ih =>
    rw [x_succ N hN]
    by_cases h : N+1 ∈ s
    · have hsmall := ih (s.erase (N+1)) (by
        intro r hr
        obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
        exact ⟨(hs r hr).1, by have := (hs r hr).2.1; omega, (hs r hr).2.2⟩)
      rw [← Finset.card_erase_add_one h,pow_succ]
      exact Nat.mul_dvd_mul hsmall (hs _ h).2.2
    · exact (ih s (by
        intro r hr
        have hne : r ≠ N+1 := fun e => h (e ▸ hr)
        exact ⟨(hs r hr).1,by have := (hs r hr).2.1; omega,(hs r hr).2.2⟩)).trans
            (Nat.dvd_mul_right _ _)

/-- The primes 2 modulo 3 supply the modulus without a global prime-detection hypothesis. -/
theorem mod_three_supply (l : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ r ≤ N ∧ r % 3 = 2 ∧ r ≠ 5 ∧ l ∣ r+2) :
    l^s.card ∣ x N := by
  apply power_of_indices l hN s
  intro r hr
  obtain ⟨hp,hle,hm,hn,hd⟩ := hs r hr
  exact ⟨hp.two_le,hle,by
    rw [c_eq_of_a hp.two_le (case_mod_three hp hm hn),Nat.add_comm]
    exact hd⟩

/-- Primes 7 modulo 15 (at least 11) supply the remaining odd modulus, 3. -/
theorem three_supply {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ 11 ≤ r ∧ r ≤ N ∧ r % 15 = 7) : 3^s.card ∣ x N := by
  apply power_of_indices 3 hN s
  intro r hr
  obtain ⟨hp,hl,hle,hm⟩ := hs r hr
  have ha := transfer (l := 5) (N := 4) (by decide) (by decide) (by decide)
    hp (by omega) (by omega)
  exact ⟨hp.two_le,hle,by rw [c_eq_of_a hp.two_le ha]; omega⟩

/-- A prime divisor of the normalized increment cannot be absorbed by a smaller gcd. -/
theorem gcd_block {n l : ℕ} (hn : 0 < n) (hl : 1 < l)
    (h : Nat.gcd (x (n-1)) n * l ∣ x (n-1)) : ¬ l ∣ c n := by
  intro hc
  let g := Nat.gcd (x (n-1)) n
  have hk : g * c n = n := by
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hk' : g*l ∣ n := hk ▸ Nat.mul_dvd_mul_left g hc
  have hd : g*l ∣ g := Nat.dvd_gcd h hk'
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have := Nat.le_of_dvd hg hd
  nlinarith

/-- If the normalized increment is composite, a missing prime power witnesses it. -/
theorem composite_witness {n : ℕ} (hn : 0 < n) (hlarge : 1 < c n) (hc : ¬ (c n).Prime) :
    ∃ p k : ℕ, p.Prime ∧ p^2 ≤ n ∧ p^k ∣ n ∧ ¬ p^k ∣ x (n-1) := by
  let p := (c n).minFac
  let g := Nat.gcd (x (n-1)) n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ hn).ne'
  have he : g * c n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have had : p ^ (g.factorization p) ∣ g := (hp.pow_dvd_iff_le_factorization hg).mpr le_rfl
  have hd : p ^ (g.factorization p+1) ∣ n := by
    rw [← he,pow_succ]
    exact Nat.mul_dvd_mul had (Nat.minFac_dvd _)
  refine ⟨p,g.factorization p+1,hp,(Nat.minFac_sq_le_self (by omega) hc).trans (c_le n),hd,?_⟩
  intro hx
  exact Nat.pow_succ_factorization_not_dvd hg hp (Nat.dvd_gcd hx hd)

/-- A possible exception to McEachen has a missing prime factor of its predecessor. -/
theorem mceachen_witness {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hcomp : ¬ (q-2).Prime) (hfail : a (q-1) ≠ q) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ q-2 ∧ p ∣ q-2 ∧ ¬ p ∣ x (q-3) := by
  let p := (q-2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ q-2 := Nat.minFac_dvd _
  refine ⟨p,hp,Nat.minFac_sq_le_self (by omega) hcomp,hd,?_⟩
  intro hx
  have habs : q ∣ x (q-1) := by
    by_contra hn
    exact hfail (a_prime_of_not_dvd hq hn)
  have hcop := entry hq (by omega) habs
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hx hd)

/-- A composite with least prime p forces a failed supply before a power of p. -/
private theorem composite_deadline_with_equality {n : ℕ} (hn : 0 < n) (hlarge : 1 < c n) (hc : ¬ (c n).Prime) :
    ∃ p e : ℕ, p = (c n).minFac ∧ p.Prime ∧ p^(e+2) ≤ n ∧ (c n = p^2 ∨ p^(e+2) < n) ∧
      ¬ p^(e+1) ∣ x (p^(e+2)-1) := by
  let p := (c n).minFac
  let g := Nat.gcd (x (n-1)) n
  let e := g.factorization p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have he : g * c n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have had : p ^ e ∣ g := (hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
  have hbound : p^(e+2) ≤ n := by
    rw [pow_add,← he]
    exact Nat.mul_le_mul (Nat.le_of_dvd hg had) (Nat.minFac_sq_le_self (by omega) hc)
  have halt : c n = p^2 ∨ p^(e+2) < n := by
    rcases eq_or_lt_of_le (Nat.minFac_sq_le_self (by omega) hc) with h | h
    · exact Or.inl h.symm
    · right
      rw [pow_add,← he]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd hg had))
        (Nat.mul_lt_mul_of_pos_left h hg)
  refine ⟨p,e,rfl,hp,hbound,halt,?_⟩
  intro h
  have hp2 := hp.two_le
  have hpow : 2 ≤ p ^ (e+2) := by
    rw [pow_succ]
    have hpos : 0 < p ^ (e+1) := pow_pos hp.pos _
    nlinarith
  have hx := h.trans (x_dvd_of_le (by omega) (show p^(e+2)-1 ≤ n-1 by omega))
  have hd : p^(e+1) ∣ n := by
    rw [pow_succ,← he]
    exact Nat.mul_dvd_mul had (Nat.minFac_dvd _)
  exact Nat.pow_succ_factorization_not_dvd hg.ne' hp (Nat.dvd_gcd hx hd)

/-- A composite with least prime p forces a failed supply before a power of p. -/
theorem composite_power_deadline {n : ℕ} (hn : 0 < n) (hlarge : 1 < c n) (hc : ¬ (c n).Prime) :
    ∃ p e : ℕ, p = (c n).minFac ∧ p.Prime ∧ p^(e+2) ≤ n ∧
      ¬ p^(e+1) ∣ x (p^(e+2)-1) := by
  obtain ⟨p,e,hp,hpr,hle,_,hx⟩ := composite_deadline_with_equality hn hlarge hc
  exact ⟨p,e,hp,hpr,hle,hx⟩

/-- A prime dividing an increment witnesses a power in the index still absent from the product. -/
theorem deficient_power {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ c n) :
    ∃ k : ℕ, 1 ≤ k ∧ p^k ∣ n ∧ ¬ p^k ∣ x (n-1) := by
  let g := Nat.gcd (x (n-1)) n
  let e := g.factorization p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have had : p^e ∣ g := (hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
  have he : g * c n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hk : p^(e+1) ∣ n := by
    rw [pow_succ,← he]
    exact Nat.mul_dvd_mul had hd
  exact ⟨e+1, by omega, hk, fun hx =>
    Nat.pow_succ_factorization_not_dvd hg.ne' hp (Nat.dvd_gcd hx hk)⟩

/-- Any occurrence of p as a divisor of an increment requires a missed power deadline. -/
theorem prime_power_deadline {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ c n) :
    ∃ k : ℕ, 1 ≤ k ∧ p^k ≤ n ∧ ¬ p^k ∣ x (p^k-1) := by
  obtain ⟨k,hk,hkn,hx⟩ := deficient_power hn hp hd
  have hbound := Nat.le_of_dvd hn hkn
  have hp2 := hp.two_le
  have hpow : 2 ≤ p^k := le_trans hp2 (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ p) hk)
  exact ⟨k,hk,hbound,fun h => hx (h.trans (x_dvd_of_le (by omega) (by omega)))⟩

/-- A finite table of stock times and an infinite tail bound certify a final search index. -/
theorem support_bound {p K B : ℕ} (hp : p.Prime) (u : ℕ → ℕ)
    (hs : ∀ k, 1 ≤ k → k ≤ K → 1 ≤ u k ∧ p^k ∣ x (u k))
    (hb : ∀ k, 1 ≤ k → k ≤ K → u k / p^k * p^k ≤ B)
    (ht : ∀ k, K < k → 1 ≤ k → p^k ∣ x (p^k-1))
    {n : ℕ} (hn : 0 < n) (hd : p ∣ c n) : n ≤ B := by
  obtain ⟨k,hk,hkn,hx⟩ := deficient_power hn hp hd
  by_cases h : k ≤ K
  · obtain ⟨hu, hstock⟩ := hs k hk h
    have hu' : n ≤ u k := by
      by_contra! hlt
      exact hx (hstock.trans (x_dvd_of_le hu (by omega)))
    calc
      n = n / p^k * p^k := (Nat.div_mul_cancel hkn).symm
      _ ≤ u k / p^k * p^k := Nat.mul_le_mul_right _ (Nat.div_le_div_right hu')
      _ ≤ B := hb k hk h
  · have hp2 := hp.two_le
    have hpow : 2 ≤ p^k := le_trans hp2 (by simpa using pow_le_pow_right₀ (by omega : 1 ≤ p) hk)
    have hle := Nat.le_of_dvd hn hkn
    exact (hx ((ht k (by omega) hk).trans (x_dvd_of_le (by omega) (by omega)))).elim

/-- A missed deadline produces a square factor at the exact prime-power index. -/
theorem square_dvd_of_missed {p e : ℕ} (hp : p.Prime) (hnx : ¬ p^(e+1) ∣ x (p^(e+2)-1)) :
    p^2 ∣ c (p^(e+2)) := by
  let d := Nat.gcd (x (p^(e+2)-1)) (p^(e+2))
  have hd : d ∣ p^(e+2) := Nat.gcd_dvd_right _ _
  obtain ⟨t,ht,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have ht' : t ≤ e := by
    by_contra! h
    apply hnx
    exact (pow_dvd_pow p (show e+1 ≤ t by omega)).trans
      (he ▸ (show d ∣ x (p^(e+2)-1) from Nat.gcd_dvd_left _ _))
  change p^2 ∣ p^(e+2) / d
  rw [he,Nat.pow_div ht hp.pos]
  exact pow_dvd_pow p (by omega)

/-- A composite increment forces a square divisor in an earlier increment at a pure prime power. -/
theorem composite_at_prime_power {n : ℕ} (hn : 0 < n) (hlarge : 1 < c n) (hc : ¬ (c n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ p^(e+2) ≤ n ∧ p^2 ∣ c (p^(e+2)) := by
  obtain ⟨p,e,_,hp,hle,hnx⟩ := composite_power_deadline hn hlarge hc
  exact ⟨p,e,hp,hle,square_dvd_of_missed hp hnx⟩

/-- Up to any N, checking only prime-power indices detects every composite increment. -/
theorem check_only_prime_powers (N : ℕ) :
    (∀ n, 2 ≤ n → n ≤ N → c n = 1 ∨ (c n).Prime) ↔
      (∀ p e : ℕ, p.Prime → p^(e+2) ≤ N → ¬ p^2 ∣ c (p^(e+2))) := by
  constructor
  · intro h p e hp hbound hd
    have h2 := hp.two_le
    have hs : 2 ≤ p^(e+2) := by
      rw [pow_succ]
      have hpos := pow_pos hp.pos (e+1)
      nlinarith
    rcases h _ hs hbound with h1 | hprime
    · rw [h1] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      nlinarith
    · have hpd : p ∣ c (p^(e+2)) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
      have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpd
      rw [← he] at hd
      have := Nat.le_of_dvd hp.pos hd
      nlinarith
  · intro h n hn hle
    by_contra! hb
    have hpos : 0 < c n := Nat.div_pos (Nat.le_of_dvd (by omega)
      (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ (by omega))
    obtain ⟨p,e,hp,hbound,hd⟩ := composite_at_prime_power (by omega) (by omega) hb.2
    exact h p e hp (hbound.trans hle) hd

/-- The first composite must equal p² at a pure power of the same prime p. -/
theorem first_composite {n : ℕ} (hn : 0 < n) (hlarge : 1 < c n) (hc : ¬ (c n).Prime)
    (hfirst : ∀ j, 2 ≤ j → j < n → c j = 1 ∨ (c j).Prime) :
    ∃ p e : ℕ, p.Prime ∧ n = p^(e+2) ∧ c n = p^2 := by
  obtain ⟨p,e,_,hp,hle,halt,hx⟩ := composite_deadline_with_equality hn hlarge hc
  have hnlt : ¬ p^(e+2) < n := by
    intro hlt
    have H := (check_only_prime_powers (n-1)).mp (fun j hj h => hfirst j hj (by omega))
    exact H p e hp (by omega) (square_dvd_of_missed hp hx)
  exact ⟨p,e,hp,by omega,halt.resolve_right hnlt⟩

/-- Above the linear deadline, completed prime-power deadlines give the first appearance at p. -/
theorem first_appearance_of_deadlines {p N : ℕ} (hp : p.Prime)
    (hs : ∀ k : ℕ, 2 ≤ k → p^k ≤ N → p^k ∣ x (p^k-1))
    {n : ℕ} (hn : 0 < n) (hle : n ≤ N) (hd : p ∣ c n) : c p = p := by
  obtain ⟨k,hk,hkn,hx⟩ := prime_power_deadline hn hp hd
  have he : k = 1 := by
    by_contra! h
    exact hx (hs k (by omega) (hkn.trans hle))
  apply c_eq_of_a hp.two_le
  apply a_prime_of_not_dvd hp
  simpa [he] using hx

/-- Once every power from the cube on meets the weak deadline, only squares need checking. -/
theorem check_only_squares (N : ℕ)
    (htail : ∀ p e : ℕ, p.Prime → 1 ≤ e → p^(e+2) ≤ N →
      p^(e+1) ∣ x (p^(e+2)-1)) :
    (∀ n, 2 ≤ n → n ≤ N → c n = 1 ∨ (c n).Prime) ↔
      (∀ p : ℕ, p.Prime → p^2 ≤ N → ¬ p^2 ∣ c (p^2)) := by
  constructor
  · intro h p hp hn
    exact (check_only_prime_powers N).mp h p 0 hp hn
  · intro hs n hn hle
    by_contra! hb
    have hpos : 0 < c n := Nat.div_pos (Nat.le_of_dvd (by omega)
      (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ (by omega))
    obtain ⟨p,e,_,hp,hle',hx⟩ := composite_power_deadline (by omega) (by omega) hb.2
    cases e with
    | zero => exact hs p hp (hle'.trans hle) (square_dvd_of_missed (e := 0) hp hx)
    | succ e => exact hx (htail p (e+1) hp (by omega) (hle'.trans hle))

/-- The first two stocked powers plus strong higher deadlines exclude a label at every index. -/
theorem exclude_of_two_initial_deadlines {p : ℕ} (hp : p.Prime)
    (hlin : p ∣ x (p-1)) (hsq : p^2 ∣ x (p^2-1))
    (htail : ∀ k : ℕ, 3 ≤ k → p^k ∣ x (p^k-1))
    {n : ℕ} (hn : 0 < n) : ¬ p ∣ c n := by
  intro hd
  obtain ⟨k,hk,_,hx⟩ := prime_power_deadline hn hp hd
  apply hx
  rcases Nat.lt_or_ge k 3 with h | h
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · simpa using hlin
    · exact hsq
  · exact htail k h


/-- At a pure power the prime divides the increment exactly when its stock is insufficient. -/
theorem dvd_at_pure_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ∣ c (p^k) ↔ ¬ p^k ∣ x (p^k-1) := by
  constructor
  · intro hd hx
    unfold c at hd
    rw [Nat.gcd_eq_right hx,Nat.div_self (pow_pos hp.pos _)] at hd
    exact hp.not_dvd_one hd
  · intro hn
    obtain ⟨t,ht,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (x (p^k-1)) (p^k))
    have hlt : t < k := by
      by_contra! h
      have heq : t = k := by omega
      exact hn (Nat.gcd_eq_right_iff_dvd.mp (heq ▸ he))
    unfold c
    rw [he,Nat.pow_div ht hp.pos]
    exact dvd_pow_self p (by omega)

/-- The first increment divisible by a prime is that prime itself at an exact power of it. -/
theorem first_divisible_is_label {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ c n)
    (hfirst : ∀ i, 0 < i → i < n → ¬ p ∣ c i) :
    ∃ k : ℕ, 1 ≤ k ∧ n = p^k ∧ c n = p := by
  obtain ⟨k,hk,hkn,hx⟩ := deficient_power hn hp hd
  have hle := Nat.le_of_dvd hn hkn
  have h2 : 2 ≤ p^k := hp.two_le.trans (by simpa using pow_le_pow_right₀ hp.one_le hk)
  have heq : n = p^k := by
    by_contra! h
    apply hfirst (p^k) (pow_pos hp.pos k) (by omega)
    apply (dvd_at_pure_power hp k).2
    exact fun h => hx (h.trans (x_dvd_of_le (by omega) (by omega)))
  subst n
  obtain ⟨t,ht,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (x (p^k-1)) (p^k))
  have hlt : t < k := by
    by_contra! h
    have e : t = k := by omega
    exact hx (Nat.gcd_eq_right_iff_dvd.mp (e ▸ he))
  have hgap : k-t = 1 := by
    by_contra! hgap
    have hs : t+1 < k := by omega
    have hslt := Nat.pow_lt_pow_right hp.one_lt hs
    have hsmall : 2 ≤ p^(t+1) :=
      hp.two_le.trans (by simpa using pow_le_pow_right₀ hp.one_le (show 1 ≤ t+1 by omega))
    have hbefore : p^(t+1) ∣ x (p^(t+1)-1) := by
      by_contra h
      exact hfirst _ (by omega) hslt ((dvd_at_pure_power hp _).2 h)
    have hstock := hbefore.trans (x_dvd_of_le (by omega) (show p^(t+1)-1 ≤ p^k-1 by omega))
    have hg := Nat.dvd_gcd hstock (pow_dvd_pow p hs.le)
    rw [he] at hg
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hg
    omega
  refine ⟨k,hk,rfl,?_⟩
  unfold c
  rw [he,Nat.pow_div ht hp.pos,hgap,pow_one]


private theorem stock_gcd_mono {i n : ℕ} (hi : 2 ≤ i) (hn : 0 < n) (hin : i ∣ n) :
    Nat.gcd (x (i-1)) i ∣ Nat.gcd (x (n-1)) n := by
  have hle := Nat.le_of_dvd hn hin
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (x_dvd_of_le (by omega) (by omega)))
    ((Nat.gcd_dvd_right _ _).trans hin)

/-- The positive indices whose increment is divisible by m are closed under gcd. -/
theorem dvd_at_gcd {m i n : ℕ} (hm : 2 ≤ m) (hi : 0 < i) (hn : 0 < n)
    (hmi : m ∣ c i) (hmn : m ∣ c n) : m ∣ c (Nat.gcd i n) := by
  let d := Nat.gcd i n
  have hmd : m ∣ d := Nat.dvd_gcd (hmi.trans (c_dvd i)) (hmn.trans (c_dvd n))
  have hd : 2 ≤ d := hm.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hi) hmd)
  apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)).2
  apply Nat.dvd_gcd
  · exact (Nat.mul_dvd_mul (stock_gcd_mono hd hi (Nat.gcd_dvd_left i n)) (dvd_refl m)).trans
      ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)).1 hmi)
  · exact (Nat.mul_dvd_mul (stock_gcd_mono hd hn (Nat.gcd_dvd_right i n)) (dvd_refl m)).trans
      ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)).1 hmn)

/-- The first increment divisible by m equals m, and its index divides every such index. -/
theorem first_multiple_of_label {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (h : m ∣ c n)
    (hfirst : ∀ i, 0 < i → i < n → ¬ m ∣ c i) :
    c n = m ∧ ∀ j, 0 < j → m ∣ c j → n ∣ j := by
  let g := Nat.gcd (x (n-1)) n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have hscaled : g*m ∣ n := (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)).1 h
  have htwo : 2 ≤ g*m := hm.trans (by simpa using Nat.mul_le_mul_right m hg)
  have heq : g*m = n := by
    have hle := Nat.le_of_dvd hn hscaled
    by_contra! hne
    apply hfirst (g*m) (by omega) (by omega)
    apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)).2
    exact Nat.mul_dvd_mul (stock_gcd_mono htwo hn hscaled) (dvd_refl m)
  constructor
  · change n / g = m
    conv_lhs => lhs; rw [← heq]
    exact Nat.mul_div_cancel_left _ hg
  · intro j hj hmj
    have hd := dvd_at_gcd hm hn hj h hmj
    have hpos := Nat.gcd_pos_of_pos_left j hn
    have hle := Nat.le_of_dvd hn (Nat.gcd_dvd_left n j)
    have he : Nat.gcd n j = n := by
      by_contra! hne
      exact hfirst _ hpos (by omega) hd
    exact he ▸ Nat.gcd_dvd_right n j

/-- The next divisibility test for a proposed label m at index i. -/
def nextLabelIndex (m i : ℕ) : ℕ := Nat.gcd (x (i-1)) i * m

theorem nextLabelIndex_dvd {m i j : ℕ} (hi : 2 ≤ i) (hj : 0 < j) (hij : i ∣ j) :
    nextLabelIndex m i ∣ nextLabelIndex m j :=
  Nat.mul_dvd_mul (stock_gcd_mono hi hj hij) (dvd_refl m)

theorem nextLabelIndex_fixed {m i : ℕ} (hi : 0 < i) :
    nextLabelIndex m i = i ↔ c i = m := by
  let g := Nat.gcd (x (i-1)) i
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hi
  have he : g * c i = i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change g*m = i ↔ c i = m
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hg (he.trans h.symm)
  · intro h
    rwa [h] at he

/-- If a power divides an index but is still missing from the product, its prime divides the increment. -/
theorem dvd_of_missing_at {i p k : ℕ} (hi : 0 < i) (hp : p.Prime)
    (hd : p^k ∣ i) (hx : ¬ p^k ∣ x (i-1)) : p ∣ c i := by
  let g := Nat.gcd (x (i-1)) i
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hi
  have he : g * c i = i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  by_contra h
  have hcop := (hp.coprime_iff_not_dvd.mpr h).pow_left k
  exact hx ((hcop.dvd_of_dvd_mul_right (he ▸ hd)).trans (Nat.gcd_dvd_left _ _))

/-- If p^a divides an increment, an entire initial progression of earlier indices has this property. -/
theorem power_progression {n p a : ℕ} (hn : 0 < n) (hp : p.Prime) (ha : 0 < a)
    (hd : p^a ∣ c n) :
    ∃ b : ℕ, p^(b+a) ∣ n ∧
      ∀ i, 0 < i → i ≤ n → p^(b+a) ∣ i → p^a ∣ c i := by
  let g := Nat.gcd (x (n-1)) n
  let b := g.factorization p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have he : g * c n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgb : p^b ∣ g := (hp.pow_dvd_iff_le_factorization hg.ne').2 le_rfl
  have hdn : p^(b+a) ∣ n := by
    rw [pow_add,← he]
    exact Nat.mul_dvd_mul hgb hd
  have hnext : ¬ p^(b+1) ∣ x (n-1) := fun h =>
    Nat.pow_succ_factorization_not_dvd hg.ne' hp
      (Nat.dvd_gcd h ((pow_dvd_pow p (by omega : b+1 ≤ b+a)).trans hdn))
  refine ⟨b,hdn,?_⟩
  intro i hi hle hdi
  have htwo : 2 ≤ i := hp.two_le.trans (Nat.le_of_dvd hi
    ((dvd_pow_self p (by omega : b+a ≠ 0)).trans hdi))
  let u := Nat.gcd (x (i-1)) i
  have hu : 0 < u := Nat.gcd_pos_of_pos_right _ hi
  have hui : u * c i = i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hub : u.factorization p ≤ b := by
    by_contra! h
    apply hnext
    exact ((hp.pow_dvd_iff_le_factorization hu.ne').2 h).trans
      ((Nat.gcd_dvd_left _ _).trans (x_dvd_of_le (by omega) (by omega)))
  have hci : c i ≠ 0 := by intro h; rw [h,mul_zero] at hui; omega
  apply (hp.pow_dvd_iff_le_factorization hci).2
  have hval := (hp.pow_dvd_iff_le_factorization hi.ne').1 hdi
  rw [← hui,Nat.factorization_mul hu.ne' hci,Finsupp.add_apply] at hval
  omega

/-- At a missed weak deadline every earlier multiple of the preceding power has the prime label
if all previous increments were 1 or prime. -/
theorem label_before_missed_deadline {p e : ℕ} (hp : p.Prime)
    (hx : ¬ p^(e+1) ∣ x (p^(e+2)-1))
    (hprior : ∀ i, 2 ≤ i → i < p^(e+2) → c i = 1 ∨ (c i).Prime)
    {j : ℕ} (hj : 0 < j) (hlt : j < p) : c (j*p^(e+1)) = p := by
  let i := j*p^(e+1)
  have hpow : 0 < p^(e+1) := pow_pos hp.pos _
  have hid : p^(e+1) ∣ i := Nat.dvd_mul_left _ _
  have hi : 0 < i := Nat.mul_pos hj hpow
  have ht : 2 ≤ i := hp.two_le.trans (Nat.le_of_dvd hi ((dvd_pow_self p (by omega)).trans hid))
  have hl : i < p^(e+2) := by
    change j*p^(e+1) < p^(e+1+1)
    rw [pow_succ,mul_comm j]
    exact Nat.mul_lt_mul_of_pos_left hlt hpow
  have hd := dvd_of_missing_at hi hp hid (fun h => hx (h.trans (x_dvd_of_le (by omega) (by omega))))
  rcases hprior i ht hl with h | h
  · exact (hp.not_dvd_one (h ▸ hd)).elim
  · exact ((Nat.prime_dvd_prime_iff_eq hp h).mp hd).symm

/-- Least common multiple of the increments at positive divisors of n. -/
def divisorLcm (n : ℕ) : ℕ := n.divisors.lcm c

theorem divisorLcm_dvd_self {n : ℕ} : divisorLcm n ∣ n := by
  apply Finset.lcm_dvd
  exact fun d hd => (c_dvd d).trans (Nat.mem_divisors.mp hd).1

/-- A prime power divides the divisor LCM exactly when it occurs at a pure power dividing n. -/
theorem power_dvd_divisorLcm {n p a : ℕ} (hn : 0 < n) (hp : p.Prime) (ha : 0 < a) :
    p^a ∣ divisorLcm n ↔ ∃ k : ℕ, p^k ∣ n ∧ p^a ∣ c (p^k) := by
  constructor
  · intro h
    have hl : divisorLcm n ≠ 0 := fun he => hn.ne' (zero_dvd_iff.mp (he ▸ divisorLcm_dvd_self))
    have hc : ∀ i ∈ n.divisors, c i ≠ 0 := by
      intro i hi hzero
      exact (Nat.pos_of_mem_divisors hi).ne' (zero_dvd_iff.mp (hzero ▸ c_dvd i))
    have hv := (hp.pow_dvd_iff_le_factorization hl).mp h
    change a ≤ (n.divisors.lcm c).factorization p at hv
    rw [Finset.factorization_lcm hc] at hv
    obtain ⟨i,hi,hle⟩ := (Finset.le_sup_iff ha).1 hv
    obtain ⟨b,hdi,hprog⟩ := power_progression (Nat.pos_of_mem_divisors hi) hp ha
      ((hp.pow_dvd_iff_le_factorization (hc i hi)).2 hle)
    exact ⟨b+a,hdi.trans (Nat.mem_divisors.mp hi).1,
      hprog _ (pow_pos hp.pos _) (Nat.le_of_dvd (Nat.pos_of_mem_divisors hi) hdi) dvd_rfl⟩
  · rintro ⟨k,hd,hc⟩
    exact hc.trans (Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩))

private theorem power_dvd_lcm_iff {p k m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    p^k ∣ Nat.lcm m n ↔ p^k ∣ m ∨ p^k ∣ n := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos hm hn).ne',Nat.factorization_lcm hm.ne' hn.ne',
    Finsupp.sup_apply,le_sup_iff,hp.pow_dvd_iff_le_factorization hm.ne',
    hp.pow_dvd_iff_le_factorization hn.ne']

/-- The divisor LCM preserves least common multiples. -/
theorem divisorLcm_lcm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    divisorLcm (Nat.lcm m n) = Nat.lcm (divisorLcm m) (divisorLcm n) := by
  have mono {u v : ℕ} (huv : u ∣ v) (hv : 0 < v) : divisorLcm u ∣ divisorLcm v := by
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans huv,hv.ne'⟩)
  apply Nat.dvd_antisymm
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
    intro p a hp h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    obtain ⟨k,hk,hc⟩ := (power_dvd_divisorLcm (Nat.lcm_pos hm hn) hp ha).1 h
    rcases (power_dvd_lcm_iff hp hm hn).1 hk with h | h
    · exact Nat.dvd_lcm_of_dvd_left ((power_dvd_divisorLcm hm hp ha).2 ⟨k,h,hc⟩) _
    · exact Nat.dvd_lcm_of_dvd_right ((power_dvd_divisorLcm hn hp ha).2 ⟨k,h,hc⟩) _
  · exact Nat.lcm_dvd (mono (Nat.dvd_lcm_left ..) (Nat.lcm_pos hm hn))
      (mono (Nat.dvd_lcm_right ..) (Nat.lcm_pos hm hn))

/-- The divisor LCM preserves greatest common divisors. -/
theorem divisorLcm_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    divisorLcm (Nat.gcd m n) = Nat.gcd (divisorLcm m) (divisorLcm n) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have h := (Nat.mem_divisors.mp hi).1
    exact Nat.dvd_gcd (Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨h.trans (Nat.gcd_dvd_left ..),hm.ne'⟩))
      (Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨h.trans (Nat.gcd_dvd_right ..),hn.ne'⟩))
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
    intro p a hp h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    obtain ⟨j,hj,hc⟩ := (power_dvd_divisorLcm hm hp ha).1 (h.trans (Nat.gcd_dvd_left ..))
    obtain ⟨k,hk,hd⟩ := (power_dvd_divisorLcm hn hp ha).1 (h.trans (Nat.gcd_dvd_right ..))
    apply (power_dvd_divisorLcm hg hp ha).2
    rcases le_total j k with h | h
    · exact ⟨j,Nat.dvd_gcd hj ((pow_dvd_pow p h).trans hk),hc⟩
    · exact ⟨k,Nat.dvd_gcd ((pow_dvd_pow p h).trans hj) hk,hd⟩


/-- The order on prime labels used to compute the transfer events without circular dependencies. -/
def supplyRank (p : ℕ) : ℕ := if p % 3 = 2 then p+3 else p

/-- Each prime label supplying a factor p ≥ 11 has strictly larger rank than p. -/
theorem supplyRank_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp11 : 11 ≤ p)
    (hr11 : 11 ≤ r) (hd : p ∣ r+2) : supplyRank p < supplyRank r := by
  by_cases he : r+2 = p
  · have nz (l : ℕ) (hl : l.Prime) (hle : 11 ≤ l) : l % 3 ≠ 0 := by
      intro h
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have := nz r hr hr11
    have := nz p hp hp11
    have hrmod : r % 3 = 2 := by omega
    have hpmod : p % 3 ≠ 2 := by omega
    simp [supplyRank,hrmod,hpmod]
    omega
  · obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      rcases t with _ | t
      · simp at ht
      · cases t with
        | zero => simp_all
        | succ t => omega
    have hb := Nat.mul_le_mul_left p ht2
    unfold supplyRank
    split <;> split <;> omega


theorem prime_dvd_iff_stock_lt {p i : ℕ} (hp : p.Prime) (hi : 2 ≤ i) :
    p ∣ c i ↔ (x (i-1)).factorization p < i.factorization p := by
  have hx := (x_pos (i-1) (by omega)).ne'
  constructor
  · intro hd
    obtain ⟨k,_,hid,hm⟩ := deficient_power (by omega) hp hd
    have := (hp.pow_dvd_iff_le_factorization (by omega : i ≠ 0)).1 hid
    have hh : ¬ k ≤ (x (i-1)).factorization p :=
      fun h => hm ((hp.pow_dvd_iff_le_factorization hx).2 h)
    omega
  · intro h
    let k := (x (i-1)).factorization p + 1
    apply dvd_of_missing_at (p := p) (k := k) (by omega) hp
    · exact (hp.pow_dvd_iff_le_factorization (by omega : i ≠ 0)).2 h
    · exact Nat.pow_succ_factorization_not_dvd hx hp

/-- Prime labels that can contribute to one of the arithmetic columns up to N. -/
def columnPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 11 N).filter Nat.Prime

private theorem mem_columnPrimes {p N : ℕ} :
    p ∈ columnPrimes N ↔ 11 ≤ p ∧ p ≤ N ∧ p.Prime := by
  simp [columnPrimes,and_assoc]

/-- At time i the surrogate contributes one multiplier for each predicted prime emission. -/
def columnGain (N : ℕ) (stock : ℕ → ℕ → ℕ) (p i : ℕ) : ℕ :=
  ∑ r ∈ columnPrimes N, if stock r (i-1) < i.factorization r then (2+r).factorization p else 0

/-- The arithmetic stock agrees through the last prime-only increment, including the stock
available immediately before a first composite. -/
theorem column_stock_correct {N : ℕ} (stock : ℕ → ℕ → ℕ)
    (hbase : ∀ p ∈ columnPrimes N, stock p 1 = 0)
    (hstep : ∀ i, 2 ≤ i → i ≤ N → ∀ p ∈ columnPrimes N,
      stock p i = stock p (i-1) + columnGain N stock p i)
    {t : ℕ} (ht : 1 ≤ t) (hN : t ≤ N)
    (hgood : ∀ i, 2 ≤ i → i ≤ t → c i = 1 ∨ (c i).Prime) :
    ∀ p ∈ columnPrimes N, stock p t = (x t).factorization p := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro p hp
    rw [hbase p hp]
    simp [x]
  | succ t ht ih =>
    have prev := ih (by omega) (fun i hi hle => hgood i hi (by omega))
    intro p hp
    let i := t+1
    have hi : 2 ≤ i := by dsimp [i]; omega
    have htime : i-1=t := by simp [i]
    have hstate := hgood i hi le_rfl
    have eqv (r : ℕ) (hr : r ∈ columnPrimes N) :
        stock r (i-1) < i.factorization r ↔ r = c i := by
      have hrp := (mem_columnPrimes.mp hr).2.2
      rw [htime,prev r hr,← htime,← prime_dvd_iff_stock_lt hrp hi]
      rcases hstate with h | h
      · rw [h]
        exact iff_of_false hrp.not_dvd_one hrp.ne_one
      · exact Nat.prime_dvd_prime_iff_eq hrp h
    have hgain : columnGain N stock p i = (2+c i).factorization p := by
      unfold columnGain
      by_cases hc : c i ∈ columnPrimes N
      · rw [Finset.sum_eq_single (c i)]
        · simp [(eqv _ hc).2 rfl]
        · intro r hr hn
          exact if_neg (fun h => hn ((eqv r hr).1 h))
        · simp [hc]
      · have hsmall : c i ≤ 7 := by
          rcases hstate with h | h
          · omega
          · have hle := (c_le i).trans hN
            have hlt : c i < 11 := by
              by_contra! hbig
              exact hc (mem_columnPrimes.mpr ⟨hbig,hle,h⟩)
            by_contra! hbig
            have cases : c i = 8 ∨ c i = 9 ∨ c i = 10 := by omega
            rcases cases with he | he | he <;> rw [he] at h <;> revert h <;> decide
        rw [Finset.sum_eq_zero (fun r hr => ?_),Nat.factorization_eq_zero_of_not_dvd]
        · intro hd
          have hp11 := (mem_columnPrimes.mp hp).1
          have := Nat.le_of_dvd (by omega : 0 < 2+c i) hd
          omega
        · have hn : r ≠ c i := fun h => hc (h ▸ hr)
          exact if_neg (fun h => hn ((eqv r hr).1 h))
    rw [hstep i hi hN p hp,htime,prev p hp,hgain,x_succ t ht,
      Nat.factorization_mul (x_pos t ht).ne' (by omega),Finsupp.add_apply]

/-- The arithmetic column deadlines characterize the full finite conjecture, given the four
small prime deadlines (for 2, 3, 5 and 7) and the defining equations of the columns. -/
theorem column_check_iff (N : ℕ) (stock : ℕ → ℕ → ℕ)
    (hbase : ∀ p ∈ columnPrimes N, stock p 1 = 0)
    (hstep : ∀ i, 2 ≤ i → i ≤ N → ∀ p ∈ columnPrimes N,
      stock p i = stock p (i-1) + columnGain N stock p i)
    (hsmall : ∀ p e : ℕ, p.Prime → p < 11 → p^(e+2) ≤ N → p^(e+1) ∣ x (p^(e+2)-1)) :
    (∀ i, 2 ≤ i → i ≤ N → c i = 1 ∨ (c i).Prime) ↔
      ∀ p ∈ columnPrimes N, ∀ e : ℕ, p^(e+2) ≤ N → e+1 ≤ stock p (p^(e+2)-1) := by
  have large {p : ℕ} (hp : p.Prime) (e : ℕ) : 2 ≤ p^(e+2) :=
    hp.two_le.trans (by simpa using pow_le_pow_right₀ hp.one_le (by omega : 1 ≤ e+2))
  constructor
  · intro hg p hp e hle
    have hprime := (mem_columnPrimes.mp hp).2.2
    have hlow := large hprime e
    have ht : 1 ≤ p^(e+2)-1 := by omega
    rw [column_stock_correct stock hbase hstep ht (by omega) (fun i hi h => hg i hi (by omega)) p hp]
    apply (hprime.pow_dvd_iff_le_factorization (x_pos _ ht).ne').1
    by_contra hm
    exact (check_only_prime_powers N).1 hg p e hprime hle (square_dvd_of_missed hprime hm)
  · intro hcheck i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hin
      by_contra! hbad
      have hci : c i ≠ 0 := fun h => (by omega : i ≠ 0) (zero_dvd_iff.mp (h ▸ c_dvd i))
      obtain ⟨p,e,_,hp,hle,hm⟩ := composite_power_deadline (by omega) (by omega) hbad.2
      have hlow := large hp e
      have ht : 1 ≤ p^(e+2)-1 := by omega
      apply hm
      by_cases h : p < 11
      · exact hsmall p e hp h (by omega)
      have hpn := Nat.le_of_dvd (pow_pos hp.pos (e+2)) (dvd_pow_self p (by omega : e+2 ≠ 0))
      have hmem := mem_columnPrimes.mpr (show 11 ≤ p ∧ p ≤ N ∧ p.Prime from ⟨by omega,by omega,hp⟩)
      apply (hp.pow_dvd_iff_le_factorization (x_pos _ ht).ne').2
      rw [← column_stock_correct stock hbase hstep ht (by omega)
        (fun j hj h => ih j (by omega) hj (by omega)) p hmem]
      exact hcheck p hmem e (by omega)

/-- Arithmetic column stocks, defined in chronological order using only prime factorizations. -/
def arithmeticColumns (N : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | t+1 => fun p => arithmeticColumns N t p +
      ∑ r ∈ columnPrimes N, if arithmeticColumns N t r < (t+1).factorization r
        then (2+r).factorization p else 0

/-- A concrete finite prime-arithmetic condition equivalent to the conjecture through N
once the four small-prime deadlines have been supplied. -/
theorem arithmetic_columns_iff (N : ℕ)
    (hsmall : ∀ p e : ℕ, p.Prime → p < 11 → p^(e+2) ≤ N → p^(e+1) ∣ x (p^(e+2)-1)) :
    (∀ i, 2 ≤ i → i ≤ N → c i = 1 ∨ (c i).Prime) ↔
      ∀ p ∈ columnPrimes N, ∀ e : ℕ, p^(e+2) ≤ N →
        e+1 ≤ arithmeticColumns N (p^(e+2)-1) p := by
  apply column_check_iff N (fun p i => arithmeticColumns N i p) _ _ hsmall
  · intro p _
    simp [arithmeticColumns]
  · intro i hi _ p _
    cases i with
    | zero => omega
    | succ i => simp [arithmeticColumns,columnGain]


/-- Below m times its least prime factor, a multiple of m in an increment forces all
primes dividing m to be absent from the previous product. -/
theorem coprime_stock_of_short_multiple {m n : ℕ} (hn : 0 < n)
    (hd : m ∣ c n) (hshort : n < m*m.minFac) : m.Coprime (x (n-1)) := by
  by_contra h
  obtain ⟨p,hp,hpm,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpn := (hpm.trans hd).trans (c_dvd n)
  have hpg := Nat.dvd_gcd hpx hpn
  have he : Nat.gcd (x (n-1)) n * c n = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hdiv : p*m ∣ n := he ▸ Nat.mul_dvd_mul hpg hd
  have hsize := Nat.le_of_dvd hn hdiv
  have hmin := Nat.minFac_le_of_dvd hp.two_le hpm
  have := Nat.mul_le_mul_right m hmin
  rw [Nat.mul_comm m] at hshort
  omega

/-- While m is coprime to the stock, each multiple of m has an increment divisible by m. -/
theorem label_dvd_of_absent {m i : ℕ} (hd : m ∣ i) (hcop : m.Coprime (x (i-1))) : m ∣ c i := by
  have hg := hcop.coprime_dvd_right (Nat.gcd_dvd_left (x (i-1)) i)
  apply hg.dvd_of_dvd_mul_left
  rw [show Nat.gcd (x (i-1)) i * c i = i from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

/-- All preceding multiples carry the divisor, and the first one carries exactly m. -/
theorem short_multiple_initial_segment {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (hd : m ∣ c n) (hshort : n < m*m.minFac) :
    c m = m ∧ ∀ i, 0 < i → i ≤ n → m ∣ i → m ∣ c i := by
  have hcop := coprime_stock_of_short_multiple hn hd hshort
  have allm {i : ℕ} (hi : 0 < i) (hle : i ≤ n) (hmi : m ∣ i) : m ∣ c i := by
    have htwo := hm.trans (Nat.le_of_dvd hi hmi)
    apply label_dvd_of_absent hmi
    exact hcop.coprime_dvd_right (x_dvd_of_le (by omega) (by omega))
  have hmpos : 0 < m := by omega
  have hmn := Nat.le_of_dvd hn (hd.trans (c_dvd n))
  exact ⟨Nat.dvd_antisymm (c_dvd m) (allm hmpos hmn dvd_rfl),
    fun _ hi hle hmi => allm hi hle hmi⟩


/-- While m stays coprime to the stock, each earlier integer supported on its prime
factors occurs at its own index, and its multiplier is coprime to m. -/
theorem fresh_supported_indices {m n d : ℕ} (hd : 2 ≤ d) (hlt : d < n)
    (hcop : m.Coprime (x (n-1)))
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) : c d = d ∧ m.Coprime (2+d) := by
  have hdstock := x_dvd_of_le (show 1 ≤ d-1 by omega) (show d-1 ≤ n-1 by omega)
  have hdc : d.Coprime (x (d-1)) := by
    by_contra h
    obtain ⟨p,hp,hpd,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hs p hp hpd,hpx.trans hdstock⟩) hcop
  have he : c d = d := by simp [c,hdc.symm.gcd_eq_one]
  refine ⟨he,hcop.coprime_dvd_right ?_⟩
  apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ d by omega) (by omega))
  have hx := x_succ (d-1) (show 1 ≤ d-1 by omega)
  rw [show d-1+1=d by omega,he] at hx
  rw [hx]
  exact Nat.dvd_mul_left _ _

/-- At a first entry satisfying the short-index criterion, the contributing increment is
equal to its index. This does not require the increment to be prime. -/
theorem first_transfer_at_own_index {q i : ℕ} (hi : 0 < i) (hc : 2 ≤ c i)
    (hprev : ¬ q ∣ x (i-1)) (hdiv : q ∣ 2+c i) (hshort : i < c i*(c i).minFac) :
    c i = i := by
  have he := (short_multiple_initial_segment hc hi (dvd_refl (c i)) hshort).1
  have hle := c_le i
  by_contra hn
  have hlt : c i < i := by omega
  have hx := x_succ (c i-1) (show 1 ≤ c i-1 by omega)
  rw [show c i-1+1=c i by omega,he] at hx
  apply hprev
  apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ c i by omega) (by omega))
  rw [hx]
  exact hdiv.trans (Nat.dvd_mul_left _ _)


/-- Deadlines at exponents at least three reduce every divisible index to its first
two stock thresholds. Both implications apply even when the increment is composite. -/
theorem two_thresholds {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (ht : ∀ k : ℕ, 3 ≤ k → p^k ∣ x (p^k-1)) :
    p ∣ c n ↔ (p ∣ n ∧ ¬ p ∣ x (n-1)) ∨ (p^2 ∣ n ∧ ¬ p^2 ∣ x (n-1)) := by
  constructor
  · intro hd
    obtain ⟨k,hk,hkn,hx⟩ := deficient_power hn hp hd
    have hle : k ≤ 2 := by
      by_contra! h
      have hpn := Nat.le_of_dvd hn hkn
      have ht' : 2 ≤ p^k := hp.two_le.trans
        (by simpa using pow_le_pow_right₀ hp.one_le hk)
      exact hx ((ht k (by omega)).trans (x_dvd_of_le (by omega) (by omega)))
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · exact Or.inl (by simpa using And.intro hkn hx)
    · exact Or.inr ⟨hkn,hx⟩
  · rintro (⟨h,hx⟩ | ⟨h,hx⟩)
    · exact dvd_of_missing_at (k:=1) hn hp (by simpa using h) (by simpa using hx)
    · exact dvd_of_missing_at hn hp h hx

/-- At the first entry of q, the contributing label has never appeared even as
a divisor of any earlier increment. -/
theorem first_transfer_is_first_divisor {q i : ℕ} (hi : 0 < i) (hd : 2 ≤ c i)
    (hab : ¬ q ∣ x (i-1)) (hdiv : q ∣ 2+c i) :
    ∀ j, 0 < j → j < i → ¬ c i ∣ c j := by
  intro j hj hji hh
  let first := Nat.find (show ∃ s, 0 < s ∧ c i ∣ c s from ⟨j,hj,hh⟩)
  have ex : ∃ s, 0 < s ∧ c i ∣ c s := ⟨j,hj,hh⟩
  have hf : 0 < first ∧ c i ∣ c first := Nat.find_spec ex
  have hfj : first ≤ j := Nat.find_min' ex ⟨hj,hh⟩
  have h2 := hd.trans (Nat.le_of_dvd hf.1 (hf.2.trans (c_dvd first)))
  have he := (first_multiple_of_label hd hf.1 hf.2 (by
    intro k hk hlt hdk
    exact Nat.find_min ex hlt ⟨hk,hdk⟩)).1
  have hx := x_succ (first-1) (show 1 ≤ first-1 by omega)
  rw [show first-1+1=first by omega,he] at hx
  apply hab
  apply Dvd.dvd.trans _ (x_dvd_of_le (show 1 ≤ first by omega) (show first ≤ i-1 by omega))
  rw [hx]
  exact hdiv.trans (Nat.dvd_mul_left _ _)

/-- A prime label that first transfers a factor after higher deadlines must occur
at its own index or at its square. -/
theorem first_transfer_prime_or_square {q i : ℕ} (hi : 0 < i) (hp : (c i).Prime)
    (hab : ¬ q ∣ x (i-1)) (hdiv : q ∣ 2+c i)
    (ht : ∀ k : ℕ, 3 ≤ k → (c i)^k ∣ x ((c i)^k-1)) :
    i = c i ∨ i = (c i)^2 := by
  obtain ⟨k,hk,he,_⟩ := first_divisible_is_label hp hi (dvd_refl (c i))
    (first_transfer_is_first_divisor hi hp.two_le hab hdiv)
  have hd : c i ∣ c ((c i)^k) := he ▸ dvd_refl (c i)
  have hmiss := (dvd_at_pure_power hp k).1 hd
  have hle : k ≤ 2 := by
    by_contra! h
    exact hmiss (ht k (by omega))
  rcases (show k=1 ∨ k=2 by omega) with h | h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

end LcmCompanionPrimes
