import A361190TableauGrowth
import Mathlib.Combinatorics.Enumerative.DyckWord

namespace LatticeDyckBounds
open OMA.S_oeis_a361190 LatticeWordSlacks DyckStep

abbrev DWords (n : ℕ) := {p : DyckWord // p.semilength=n}
def excursions (n : ℕ) := Finset.univ.filter (fun w : Fin (4*n) → Fin 3 =>
  (∀ k ≤ 4*n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w (4*n)=(0,0))

def outer (i : Fin 3) := if i=2 then D else U
def inner (i : Fin 3) : Option DyckStep := if i=2 then none else if i=0 then some U else some D

theorem prefix_filterMap {α β : Type*} (f : α → Option β) (w : List α) (i : ℕ) :
    ∃ k ≤ w.length, (w.filterMap f).take i=(w.take k).filterMap f := by
  induction w generalizing i with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a w ih =>
    cases e : f a with
    | none => obtain ⟨k,hk,h⟩ := ih i; exact ⟨k+1,by simp; omega,by simpa [List.filterMap_cons,e] using h⟩
    | some b =>
      cases i with
      | zero => exact ⟨0,by simp,by simp⟩
      | succ i =>
        obtain ⟨k,hk,h⟩ := ih i
        exact ⟨k+1,by simp; omega,by simp [List.filterMap_cons,e,h]⟩

private theorem counts (w : Word) :
    (w.map outer).count U=w.count 0+w.count 1 ∧ (w.map outer).count D=w.count 2 ∧
    (w.filterMap inner).count U=w.count 0 ∧ (w.filterMap inner).count D=w.count 1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    fin_cases a <;> simp [List.count_cons,outer,inner,h1,h2,h3,h4] <;> omega

private theorem unique_pair {w v : Word} (e : w.map outer=v.map outer) (h : w.filterMap inner=v.filterMap inner) : w=v := by
  induction w generalizing v with
  | nil => simpa using e.symm
  | cons a w ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      fin_cases a <;> fin_cases b <;> simp [outer,inner] at e h ⊢ <;> exact ih e h

private def pair (n : ℕ) (f : excursions n) : DWords (2*n) × DWords n := by
  let w := List.ofFn f.val
  have v :=  (registered_iff f.val).1 (Finset.mem_filter.mp f.property).2
  have leg := v.1
  have c := return_counts (n:=n) v.2 (by simp)
  have c0 := c.1; have c1 := c.2.1; have c2 := c.2.2
  change w.count 0=n at c0; change w.count 1=n at c1; change w.count 2=2*n at c2
  have valid (k : ℕ) : (w.take k).count 1 ≤ (w.take k).count 0 ∧
      (w.take k).count 2 ≤ (w.take k).count 0+(w.take k).count 1 := by
    have e := leg (min k w.length) (min_le_right ..)
    change good (0+shift (w.take (min k w.length))) at e
    rw [zero_add,←List.take_take,List.take_of_length_le (le_refl w.length)] at e
    obtain ⟨a,b⟩ := e
    dsimp [shift] at a b
    omega
  let p : DyckWord := ⟨w.map outer,by rw [(counts w).1,(counts w).2.1,c0,c1,c2]; omega,by
    intro k
    rw [←List.map_take,(counts _).1,(counts _).2.1]
    exact (valid k).2⟩
  let q : DyckWord := ⟨w.filterMap inner,by rw [(counts w).2.2.1,(counts w).2.2.2,c0,c1],by
    intro k; obtain ⟨j,_,e⟩ := prefix_filterMap inner w k
    rw [e,(counts _).2.2.1,(counts _).2.2.2]
    exact (valid j).1⟩
  exact (⟨p,by change (w.map outer).count U=2*n; rw [(counts w).1,c0,c1]; omega⟩,
    ⟨q,by change (w.filterMap inner).count U=n; rw [(counts w).2.2.1,c0]⟩)

theorem catalan_upper (n : ℕ) : a n ≤ catalan (2*n)*catalan n := by
  have inject : Function.Injective (pair n) := by
    intro f g he
    have p := congrArg (fun z : DWords (2*n) × DWords n => z.1.val.toList) he
    have q := congrArg (fun z : DWords (2*n) × DWords n => z.2.val.toList) he
    exact Subtype.ext (List.ofFn_injective (unique_pair p q))
  have h := Fintype.card_le_of_injective _ inject
  rw [Fintype.card_coe,Fintype.card_prod] at h
  simpa [DWords,DyckWord.card_dyckWord_semilength_eq_catalan,excursions,a] using h

end LatticeDyckBounds

namespace LatticeDyckBounds
open DyckStep OMA.S_oeis_a361190 FourRowBallot LatticeTableauProjection

def color (i : Fin 4) : Option DyckStep := if i=3 then some D else if i=2 then some U else none
def colors (w : FourRowBallot.Word) := w.reverse.filterMap color

structure Colored (c d : ℕ) (w : FourRowBallot.Word) : Prop where
  ups : (colors w).count U=c
  downs : (colors w).count D=d
  balance : ∀ k, ((colors w).take k).count D ≤ ((colors w).take k).count U

private theorem grow {c d : ℕ} {w : FourRowBallot.Word} (h : Colored c d w)
    (i : Fin 4) (a b : ℕ) (ha : a=c+(if i=2 then 1 else 0)) (hb : b=d+(if i=3 then 1 else 0))
    (ok : b≤a) : Colored a b (i::w) := by
  have s : colors (i::w)=colors w++([i].filterMap color) := by simp [colors]
  have u : (colors (i::w)).count U=a := by
    rw [s,List.count_append,h.ups,ha]; fin_cases i <;> simp [color]
  have v : (colors (i::w)).count D=b := by
    rw [s,List.count_append,h.downs,hb]; fin_cases i <;> simp [color]
  refine ⟨u,v,?_⟩
  intro k
  by_cases hk : k ≤ (colors w).length
  · rw [s,List.take_append_of_le_length hk]; exact h.balance k
  · have extra : ([i].filterMap color).length≤1 := by fin_cases i <;> decide
    have enough : (colors (i::w)).length ≤ k := by rw [s,List.length_append]; omega
    rw [List.take_of_length_le enough,u,v]; exact ok

private theorem prep {i : Fin 4} {s : Finset FourRowBallot.Word} {w} :
    w ∈ prependLetter i s ↔ ∃ l ∈ s, i::l=w := Finset.mem_map

theorem colored (a b c d : ℕ) (ab : b≤a) (bc : c≤b) (cd : d≤c)
    (w : FourRowBallot.Word) (hw : w∈words a b c d) : Colored c d w := by
  rw [words] at hw
  split at hw
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by omega
    simp only [Finset.mem_singleton] at hw
    subst w; exact ⟨rfl,rfl,by simp [colors]⟩
  simp only [Finset.mem_union,prep] at hw
  rcases hw with (((⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩)
  all_goals split at hl
  any_goals contradiction
  · apply grow (colored (a-1) b c d (by omega) bc cd l hl) 0 c d <;> simp_all
  · apply grow (colored a (b-1) c d (by omega) (by omega) cd l hl) 1 c d <;> simp_all
  · apply grow (colored a b (c-1) d ab (by omega) (by omega) l hl) 2 c d <;> simp_all <;> omega
  · apply grow (colored a b c (d-1) ab bc (by omega) l hl) 3 c d <;> simp_all <;> omega
termination_by a+b+c+d
decreasing_by all_goals omega

private theorem unique_color {u v : FourRowBallot.Word} (e : u.map merge=v.map merge)
    (c : u.filterMap color=v.filterMap color) : u=v := by
  induction u generalizing v with
  | nil => simpa using e.symm
  | cons i u ih =>
    cases v with
    | nil => simp at e
    | cons j v =>
      fin_cases i <;> fin_cases j <;> simp [merge,color] at e c ⊢ <;> exact ih e c

private def readWord (n : ℕ) (w : FourRowBallot.Word) (j : Fin (4*n)) : Fin 3 := (shadow w)[j.val]?.getD 0

private theorem readWord_ok (n : ℕ) (w : words n n n n) : List.ofFn (readWord n w.val)=shadow w.val := by
  have v := sound n n n n le_rfl le_rfl le_rfl w.val w.property
  have len : (shadow w.val).length=4*n := by simp [shadow]; have := v.length; omega
  apply List.ext_getElem
  · simp [len]
  · intro j hj hj'; simp [readWord,List.getElem?_eq_getElem hj']

private def coloredPair (n : ℕ) (w : words n n n n) : excursions n × DWords n := by
  have co := colored n n n n le_rfl le_rfl le_rfl w.val w.property
  have v := sound n n n n le_rfl le_rfl le_rfl w.val w.property
  refine (⟨readWord n w.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩,
    ⟨⟨colors w.val,co.ups.trans co.downs.symm,co.balance⟩,co.ups⟩)
  apply (LatticeWordSlacks.registered_iff _).2
  rw [readWord_ok]
  exact ⟨v.legalPath,by rw [v.endpoint]; ext <;> dsimp <;> ring⟩

theorem catalan_fiber (n : ℕ) : (words n n n n).card ≤ a n*catalan n := by
  have inj : Function.Injective (coloredPair n) := by
    intro u v he
    have ea := congrArg (fun z : excursions n × DWords n => List.ofFn z.1.val) he
    have eb := congrArg (fun z : excursions n × DWords n => z.2.val.toList) he
    change List.ofFn (readWord n u.val)=List.ofFn (readWord n v.val) at ea
    rw [readWord_ok n u,readWord_ok n v] at ea
    exact Subtype.ext (by simpa using congrArg List.reverse (unique_color ea eb))
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at h
  simpa [DWords,DyckWord.card_dyckWord_semilength_eq_catalan,excursions,a] using h

end LatticeDyckBounds

namespace LatticeBinomialEnvelope
open Nat

theorem upper (n : ℕ) : (3*n+1)*(centralBinom n)^2 ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0<(n+1)^2 by positivity)
    have h := succ_mul_centralBinom_succ n
    calc
      _ = (3*(n+1)+1)*((n+1)*centralBinom (n+1))^2 := by ring
      _ = (3*(n+1)+1)*(2*(2*n+1)*centralBinom n)^2 := by rw [h]
      _ ≤ 16*(n+1)^2*((3*n+1)*centralBinom n^2) := by ring_nf; omega
      _ ≤ 16*(n+1)^2*16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem lower (n : ℕ) (hn : 0<n) : 16^n ≤ (4*n)*(centralBinom n)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n; decide
    apply Nat.le_of_mul_le_mul_left _ (show 0<(n+1)^2 by positivity)
    calc
      _ = 16*(n+1)^2*16^n := by rw [pow_succ]; ring
      _ ≤ 16*(n+1)^2*((4*n)*centralBinom n^2) := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ (4*(n+1))*(2*(2*n+1)*centralBinom n)^2 := by ring_nf; omega
      _ = (4*(n+1))*((n+1)*centralBinom (n+1))^2 := by rw [succ_mul_centralBinom_succ]
      _ = _ := by ring

theorem pair_upper (n : ℕ) : (3*n+1)*(centralBinom (2*n)*centralBinom n) ≤ 64^n := by
  have h := Nat.mul_le_mul (upper (2*n)) (upper n)
  have h' : ((3*n+1)*(centralBinom (2*n)*centralBinom n))^2 ≤ (64^n)^2 := by
    calc
      _ ≤ ((3*(2*n)+1)*centralBinom (2*n)^2)*((3*n+1)*centralBinom n^2) := by
        rw [show ((3*n+1)*(centralBinom (2*n)*centralBinom n))^2=
          ((3*n+1)*centralBinom (2*n)^2)*((3*n+1)*centralBinom n^2) by ring]
        gcongr <;> omega
      _ ≤ _ := h
      _ = _ := by rw [pow_mul,←mul_pow,pow_right_comm]; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) h'

theorem pair_lower (n : ℕ) (hn : 0<n) : 64^n ≤ (6*n)*(centralBinom (2*n)*centralBinom n) := by
  have h := Nat.mul_le_mul (lower (2*n) (by omega)) (lower n hn)
  have h' : (64^n)^2 ≤ ((6*n)*(centralBinom (2*n)*centralBinom n))^2 := by
    calc
      _ = 16^(2*n)*16^n := by rw [pow_mul,←mul_pow,pow_right_comm]; norm_num
      _ ≤ _ := h
      _ ≤ _ := by ring_nf; omega
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) h'
end LatticeBinomialEnvelope

namespace LatticeDyckBounds
open FourRowBallot LatticeTableauProjection OMA.S_oeis_a361190
private theorem central_factorial (n : ℕ) :
    (2*n).choose n * n.factorial * n.factorial=(2*n).factorial := by
  simpa [show 2*n-n=n by omega] using Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)

/-- A polynomial lower bound for the registered walk count. -/
private theorem lower_aux (n : ℕ) : 12*((4*n).choose (2*n)*(2*n).choose n) ≤ a n * ((n+1)^2*(n+2)^2*(n+3)) := by
  have hh := FourRowBallot.rectangle n
  have hs : FourRowBallot.scale n n n n = ((denominator n * n.factorial^4 : ℕ) : ℚ) := by
    unfold FourRowBallot.scale denominator
    rw [Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n]
    push_cast
    ring
  rw [hs,←Nat.cast_mul] at hh
  have hrec : (words n n n n).card * (denominator n*n.factorial^4) = 12*(4*n).factorial := by exact_mod_cast hh
  have c1 := central_factorial n
  have c2 := central_factorial (2*n)
  rw [show 2*(2*n)=4*n by omega] at c2
  have ident : 12*((4*n).choose (2*n)*(2*n).choose n) * ((2*n).choose n * n.factorial^4)
      = (words n n n n).card * (denominator n * n.factorial^4) := by
    rw [hrec,←c2,←c1]; ring
  have pos : 0 < (2*n).choose n * n.factorial^4 := by
    have := Nat.choose_pos (show n≤2*n by omega)
    positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [ident]
  calc
    _ ≤ (a n*catalan n) * (denominator n * n.factorial^4) := Nat.mul_le_mul_right _ (catalan_fiber n)
    _ = _ := by
      have id : (n+1)*catalan n=(2*n).choose n := succ_mul_catalan_eq_centralBinom n
      unfold denominator
      rw [←id]; ring

/-- Relative to the unrestricted multinomial return count, the upper and lower bounds
save two and five powers of n respectively. -/
theorem finite_bounds (n : ℕ) :
    12*(Nat.centralBinom (2*n)*Nat.centralBinom n) ≤ a n*((n+1)^2*(n+2)^2*(n+3)) ∧
    a n*((n+1)*(2*n+1)) ≤ Nat.centralBinom (2*n)*Nat.centralBinom n := by
  refine ⟨by simpa [Nat.centralBinom,show 2*(2*n)=4*n by omega] using lower_aux n,?_⟩
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom n]
  calc
    _ ≤ (catalan (2*n)*catalan n)*((n+1)*(2*n+1)) := Nat.mul_le_mul_right _ (catalan_upper n)
    _ = _ := by ring

/-- Polynomial envelopes for the registered 4n-step excursion count at every positive n. -/
theorem polynomial_envelopes (n : ℕ) (hn : 0<n) :
    2*64^n ≤ a n*(n*(n+1)^2*(n+2)^2*(n+3)) ∧
    a n*((n+1)*(2*n+1)*(3*n+1)) ≤ 64^n := by
  obtain ⟨lo,hi⟩ := finite_bounds n
  constructor
  · calc
      _ ≤ 2*((6*n)*(Nat.centralBinom (2*n)*Nat.centralBinom n)) :=
        Nat.mul_le_mul_left _ (LatticeBinomialEnvelope.pair_lower n hn)
      _ = n*(12*(Nat.centralBinom (2*n)*Nat.centralBinom n)) := by ring
      _ ≤ n*(a n*((n+1)^2*(n+2)^2*(n+3))) := Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  · calc
      _ = (3*n+1)*(a n*((n+1)*(2*n+1))) := by ring
      _ ≤ (3*n+1)*(Nat.centralBinom (2*n)*Nat.centralBinom n) := Nat.mul_le_mul_left _ hi
      _ ≤ _ := LatticeBinomialEnvelope.pair_upper n
end LatticeDyckBounds

#print axioms LatticeDyckBounds.catalan_upper
#print axioms LatticeDyckBounds.catalan_fiber
#print axioms LatticeDyckBounds.finite_bounds
#print axioms LatticeDyckBounds.polynomial_envelopes
