import Mathlib

/-! Exact counts of covering windows in words of prescribed multiplicities
(MathOverflow 182948). Windows and inventory refer to labeled letters. -/
namespace BalancedWordWindows
open scoped BigOperators
variable {a : ℕ}

def HeadHit (w : ℕ) (p : List (Fin a)) : Prop :=
  (p.take w).length = w ∧ ∀ i : Fin a, i ∈ p.take w

instance (w : ℕ) (p : List (Fin a)) : Decidable (HeadHit w p) := by
  unfold HeadHit
  infer_instance

/-- Removing some prefix leaves a full length-w prefix containing every letter. -/
def HasWindow (w : ℕ) (l : List (Fin a)) : Prop :=
  ∃ u v, l = u ++ v ∧ HeadHit w v

private theorem window_cons {w : ℕ} {c : Fin a} {p : List (Fin a)} :
    HasWindow w (c :: p) ↔ HeadHit w (c :: p) ∨ HasWindow w p := by
  constructor
  · rintro ⟨u, v, h, hv⟩
    cases u with
    | nil => exact Or.inl (by simpa using h ▸ hv)
    | cons d u =>
      have ht : p = u ++ v := (List.cons.inj h).2
      exact Or.inr ⟨u, v, ht, hv⟩
  · rintro (h | ⟨u, v, h, hv⟩)
    · exact ⟨[], _, rfl, h⟩
    · exact ⟨c :: u, v, by simp [h], hv⟩

private theorem window_append_left {w : ℕ} {p : List (Fin a)} (xs : List (Fin a))
    (h : HasWindow w p) : HasWindow w (xs ++ p) := by
  obtain ⟨u,v,e,hv⟩ := h
  exact ⟨xs ++ u, v, by simp [e], hv⟩

private theorem cache_cons (w : ℕ) (c : Fin a) (p : List (Fin a)) :
    (c :: p.take w).take w = (c :: p).take w := by
  cases w with
  | zero => rfl
  | succ w => simp [List.take_take]

def spend (r : Fin a → ℕ) (c i : Fin a) := if i = c then r i - 1 else r i

def Fits (l : List (Fin a)) (r : Fin a → ℕ) : Prop := ∀ i, l.count i = r i

private theorem fits_cons (xs : List (Fin a)) (r : Fin a → ℕ) (c : Fin a) :
    Fits (c :: xs) r ↔ 0 < r c ∧ Fits xs (spend r c) := by
  constructor
  · intro h
    have hc := h c
    simp at hc
    refine ⟨by omega, fun i => ?_⟩
    by_cases e : c = i
    · subst i; simp [spend]; omega
    · simpa [spend, Ne.symm e, List.count_cons_of_ne e] using h i
  · rintro ⟨hc,h⟩ i
    have hi := h i
    by_cases e : c = i
    · subst i; simp [spend] at hi; simp; omega
    · simpa [spend, Ne.symm e, List.count_cons_of_ne e] using hi

/-- Count avoiding completions from a remaining inventory and a stored suffix boundary. -/
def avoid (w : ℕ) : ℕ → (Fin a → ℕ) → List (Fin a) → ℕ
  | 0, r, _ => if ∀ i, r i = 0 then 1 else 0
  | n+1, r, s => ∑ c : Fin a,
      if 0 < r c ∧ ¬ HeadHit w (c :: s) then
        avoid w n (spend r c) ((c :: s).take w)
      else 0

private theorem sum_words_succ {n : ℕ} (F : List (Fin a) → ℕ) :
    (∑ f : Fin (n+1) → Fin a, F (List.ofFn f)) =
    ∑ c : Fin a, ∑ f : Fin n → Fin a, F (c :: List.ofFn f) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Fin a)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

noncomputable section
open Classical in
def weight (w : ℕ) (r : Fin a → ℕ) (p xs : List (Fin a)) : ℕ :=
  if Fits xs r ∧ ¬ HasWindow w (xs.reverse ++ p) then 1 else 0

/-- The recursion equals a sum over all labeled words, tested directly for
their multiplicities and for the absence of a contiguous covering window. -/
theorem avoid_correct (w n : ℕ) (r : Fin a → ℕ) (p : List (Fin a))
    (hp : ¬ HasWindow w p) :
    avoid w n r (p.take w) =
      ∑ f : Fin n → Fin a, weight w r p (List.ofFn f) := by
  classical
  induction n generalizing r p with
  | zero =>
    simp [avoid, weight, Fits, hp, eq_comm]
  | succ n ih =>
    rw [avoid, sum_words_succ]
    apply Finset.sum_congr rfl
    intro c _
    have hcache : HeadHit w (c :: p.take w) ↔ HeadHit w (c :: p) := by
      simp only [HeadHit, cache_cons]
    simp only [hcache, cache_cons]
    by_cases h : 0 < r c ∧ ¬ HeadHit w (c :: p)
    · rw [if_pos h, ih _ _ (fun hw => (window_cons.mp hw).elim h.2 hp)]
      apply Finset.sum_congr rfl
      intro f _
      simp [weight, fits_cons, h.1, List.append_assoc]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro f _
      apply if_neg
      rintro ⟨hf, hn⟩
      apply h
      refine ⟨(fits_cons _ _ _).mp hf |>.1, fun hit => hn ?_⟩
      simpa using window_append_left (List.ofFn f).reverse (window_cons.mpr (Or.inl hit))


private theorem window_block (w : ℕ) (l : List (Fin a)) :
    HasWindow w l ↔ ∃ u t v, l = u ++ t ++ v ∧ t.length = w ∧ ∀ i : Fin a, i ∈ t := by
  constructor
  · rintro ⟨u, v, rfl, hw, hall⟩
    exact ⟨u, v.take w, v.drop w, by simp, hw, hall⟩
  · rintro ⟨u, t, v, rfl, rfl, hall⟩
    exact ⟨u, t ++ v, by simp, by simpa [HeadHit] using hall⟩

private theorem window_reverse_imp {w : ℕ} {l : List (Fin a)}
    (h : HasWindow w l) : HasWindow w l.reverse := by
  obtain ⟨u,t,v,rfl,hl,hm⟩ := (window_block _ _).mp h
  exact (window_block _ _).mpr ⟨v.reverse,t.reverse,u.reverse,by simp,by simpa,by simpa⟩

private theorem window_reverse (w : ℕ) (l : List (Fin a)) :
    HasWindow w l.reverse ↔ HasWindow w l := by
  exact ⟨fun h => by simpa using window_reverse_imp h, window_reverse_imp⟩

private theorem window_length {w : ℕ} {l : List (Fin a)} (h : HasWindow w l) :
    w ≤ l.length := by
  obtain ⟨u,t,v,rfl,rfl,_⟩ := (window_block _ _).mp h
  simp; omega

/-- Exact number of non-covering words, now in ordinary left-to-right order. -/
theorem avoid_from_empty (hw : 0 < w) (r : Fin a → ℕ) (n : ℕ) :
    avoid w n r [] = ∑ f : Fin n → Fin a,
      @ite ℕ (Fits (List.ofFn f) r ∧ ¬ HasWindow w (List.ofFn f)) (Classical.propDecidable _) 1 0 := by
  have hp : ¬ HasWindow w ([] : List (Fin a)) := by
    intro h; have := window_length h; simp at this; omega
  rw [show ([] : List (Fin a)) = ([] : List (Fin a)).take w by simp, avoid_correct w n r [] hp]
  apply Finset.sum_congr rfl
  intro f _
  unfold weight
  have he : HasWindow w ((List.ofFn f).reverse ++ ([] : List (Fin a))) ↔ HasWindow w (List.ofFn f) := by
    rw [List.append_nil, window_reverse]
  by_cases h : Fits (List.ofFn f) r ∧ ¬ HasWindow w (List.ofFn f)
  · exact (if_pos ⟨h.1, fun x => h.2 (he.mp x)⟩).trans (if_pos h).symm
  · exact (if_neg (fun x => h ⟨x.1, fun y => x.2 (he.mpr y)⟩)).trans (if_neg h).symm

/-- The numerator and denominator of the uniform probability are computed from
two applications of the same finite recursion. Width n+1 counts every word. -/
def probability (a b w : ℕ) : ℚ :=
  let n := a * b
  let total := avoid (n+1) n (fun _ : Fin a => b) []
  ((total - avoid w n (fun _ : Fin a => b) [] : ℕ) : ℚ) / total

open Classical in
theorem probability_correct (a b w : ℕ) (hw : 0 < w) :
    probability a b w =
    (((Finset.univ : Finset (Fin (a*b) → Fin a)).filter
      (fun f => Fits (List.ofFn f) (fun _ => b) ∧ HasWindow w (List.ofFn f))).card : ℚ) /
    (((Finset.univ : Finset (Fin (a*b) → Fin a)).filter
      (fun f => Fits (List.ofFn f) (fun _ => b))).card : ℚ) := by
  classical
  let r : Fin a → ℕ := fun _ => b
  have htotal : avoid (a*b+1) (a*b) r [] =
      ∑ f : Fin (a*b) → Fin a, if Fits (List.ofFn f) r then 1 else 0 := by
    rw [avoid_from_empty (by omega)]
    apply Finset.sum_congr rfl
    intro f _
    have h : ¬ HasWindow (a*b+1) (List.ofFn f) := by
      intro h; have := window_length h; simp at this
    simp [h]
  have hsplit : (∑ f : Fin (a*b) → Fin a,
      if Fits (List.ofFn f) r ∧ HasWindow w (List.ofFn f) then 1 else 0) +
      avoid w (a*b) r [] = avoid (a*b+1) (a*b) r [] := by
    rw [avoid_from_empty hw, htotal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : Fits (List.ofFn f) r <;> by_cases hh : HasWindow w (List.ofFn f) <;> simp [hf,hh]
  unfold probability
  change ((avoid (a*b+1) (a*b) r [] - avoid w (a*b) r [] : ℕ) : ℚ) / _ = _
  rw [show avoid (a*b+1) (a*b) r [] - avoid w (a*b) r [] = _ from Nat.sub_eq_of_eq_add hsplit.symm,
    htotal]
  simp only [Finset.card_filter]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem three_letters_twice : probability 3 2 3 = 13 / 15 ∧ probability 3 2 6 = 1 := by
  decide +kernel

end
#print axioms three_letters_twice
#print axioms avoid_correct
#print axioms probability_correct
end BalancedWordWindows
