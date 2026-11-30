import OMAStatements.S_oeis_a361190

open OMA.S_oeis_a361190
namespace LatticeWordSlacks
abbrev Word := List (Fin 3)
abbrev Point := ℤ × ℤ

def shift (w : Word) : Point := ((w.count 0:ℤ)-w.count 1,2*(w.count 1:ℤ)-w.count 2)
def slack (p : Point) : Point := (p.2,p.1-p.2)
def good (p : Point) := 0 ≤ p.1 ∧ 0 ≤ p.2
def legal (x : Point) (w : Word) := ∀ k, k ≤ w.length → good (x+shift (w.take k))

theorem shift_append (a b : Word) : shift (a++b)=shift a+shift b := by
  ext <;> simp [shift,List.count_append] <;> ring

theorem sum_shift (w : Word) : slack ((w.map step).sum)=shift w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : slack (step a+(w.map step).sum)=slack (step a)+slack ((w.map step).sum) := by
      ext <;> simp [slack] <;> ring
    change slack (step a+(w.map step).sum)=_
    rw [e,ih,show a::w=[a]++w by rfl,shift_append]
    congr 1; fin_cases a <;> decide

theorem registered {n : ℕ} (f : Fin n → Fin 3) (k : ℕ) : slack (pos f k)=shift ((List.ofFn f).take k) := by
  rw [←sum_shift,List.map_take,List.map_ofFn,List.sum_take_ofFn,pos,Finset.sum_filter]
  rfl

theorem length_counts (w : Word) : w.length=w.count 0+w.count 1+w.count 2 := by
  induction w with
  | nil => decide
  | cons a w ih => fin_cases a <;> simp [List.count_cons,ih] <;> omega

theorem return_counts {w : Word} {n : ℕ} (h : shift w=0) (len : w.length=4*n) :
    w.count 0=n ∧ w.count 1=n ∧ w.count 2=2*n := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change (w.count 0:ℤ)-w.count 1=0 at a
  change 2*(w.count 1:ℤ)-w.count 2=0 at b
  have := length_counts w
  omega

theorem legal_append (x : Point) (a b : Word) : legal x (a++b) ↔ legal x a ∧ legal (x+shift a) b := by
  constructor
  · intro hab
    constructor
    · intro k hk
      have h := hab k (by simp; omega)
      simpa only [List.take_append_of_le_length hk] using h
    · intro k hk
      have h := hab (a.length+k) (by simp [hk])
      simpa only [List.take_append,List.take_of_length_le (show a.length ≤ a.length+k by omega),
        Nat.add_sub_cancel_left,shift_append,add_assoc] using h
  · rintro ⟨ha,hb⟩ k hk
    by_cases less : k ≤ a.length
    · rw [List.take_append_of_le_length less]; exact ha k less
    · simp only [List.length_append] at hk
      simpa only [List.take_append,List.take_of_length_le (show a.length ≤ k by omega),shift_append,add_assoc]
        using hb (k-a.length) (by omega)

theorem registered_iff {n : ℕ} (w : Fin n → Fin 3) :
    ((∀ k ≤ n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w n=(0,0)) ↔
    legal (0,0) (List.ofFn w) ∧ shift (List.ofFn w)=0 := by
  have eq := registered w n
  rw [List.take_of_length_le (by simp)] at eq
  constructor
  · rintro ⟨p,e⟩
    refine ⟨?_,by rw [←eq,e]; rfl⟩
    intro k hk
    rw [←registered,show ((0,0):Point)=0 by rfl,zero_add]
    have h := p k (by simpa using hk)
    exact ⟨h.1,sub_nonneg.mpr h.2⟩
  · rintro ⟨p,e⟩
    constructor
    · intro k hk
      have h := p k (by simpa using hk)
      rw [show ((0,0):Point)=0 by rfl,zero_add,←registered] at h
      exact ⟨h.1,sub_nonneg.mp h.2⟩
    · rw [e] at eq
      have h1 := congrArg Prod.fst eq
      have h2 := congrArg Prod.snd eq
      change (pos w n).2=0 at h1
      change (pos w n).1-(pos w n).2=0 at h2
      exact Prod.ext (by dsimp; omega) h1
end LatticeWordSlacks

/-! Four-row ballot words and the rectangular hook formula, for the
quarter-plane excursions of OEIS A361190. Words are stored newest letter first. -/
namespace FourRowBallot
open Finset
abbrev Word := List (Fin 4)

def prependLetter (i : Fin 4) (s : Finset Word) : Finset Word :=
  s.map ⟨List.cons i, fun _ _ h => (List.cons.inj h).2⟩

private theorem prependLetter_disjoint {i j : Fin 4} (h : i ≠ j) (s t : Finset Word) :
    Disjoint (prependLetter i s) (prependLetter j t) := by
  rw [Finset.disjoint_left]; intro w hw hv
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨b,_,he⟩ := Finset.mem_map.mp hv
  exact h (List.cons.inj he).1.symm

def words (a b c d : ℕ) : Finset Word :=
  if a+b+c+d = 0 then {[]} else
    prependLetter 0 (if h : b < a then words (a-1) b c d else ∅) ∪
    prependLetter 1 (if h : c < b then words a (b-1) c d else ∅) ∪
    prependLetter 2 (if h : d < c then words a b (c-1) d else ∅) ∪
    prependLetter 3 (if h : 0 < d then words a b c (d-1) else ∅)
termination_by a+b+c+d
decreasing_by all_goals omega

private theorem four_card (s t u v : Finset Word) :
    (prependLetter 0 s ∪ prependLetter 1 t ∪ prependLetter 2 u ∪ prependLetter 3 v).card =
      s.card+t.card+u.card+v.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp [prependLetter]
  all_goals try simp only [Finset.disjoint_union_left]
  all_goals repeat' first | exact prependLetter_disjoint (by decide) _ _ | constructor

theorem card_step (a b c d : ℕ) (h : a+b+c+d ≠ 0) :
    (words a b c d).card =
      (if b < a then (words (a-1) b c d).card else 0) +
      (if c < b then (words a (b-1) c d).card else 0) +
      (if d < c then (words a b (c-1) d).card else 0) +
      (if 0 < d then (words a b c (d-1)).card else 0) := by
  rw [words, if_neg h, four_card]
  split_ifs <;> simp_all

def vand (x y z t : ℚ) : ℚ := (x-y)*(x-z)*(x-t)*(y-z)*(y-t)*(z-t)

private theorem vand_step (x y z t : ℚ) :
    x*vand (x-1) y z t + y*vand x (y-1) z t +
    z*vand x y (z-1) t + t*vand x y z (t-1) =
    (x+y+z+t-6)*vand x y z t := by unfold vand; ring

def scale (a b c d : ℕ) : ℚ :=
  (a+3).factorial * ((b+2).factorial : ℚ) * (c+1).factorial * d.factorial

def V (a b c d : ℕ) : ℚ := vand (a+3) (b+2) (c+1) d

/-- The four-row hook formula with all denominators cleared. -/
theorem hook (a b c d : ℕ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) :
    ((words a b c d).card : ℚ) * scale a b c d = ((a+b+c+d).factorial : ℚ) * V a b c d := by
  by_cases h0 : a+b+c+d = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by omega
    rw [words]; norm_num [scale,V,vand,Nat.factorial]
  let F : ℚ := (a+b+c+d-1).factorial
  let x : ℚ := a+3
  let y : ℚ := b+2
  let z : ℚ := c+1
  let t : ℚ := d
  have qa : ((if b < a then (words (a-1) b c d).card else 0 : ℕ) : ℚ) * scale a b c d =
      F * (x*vand (x-1) y z t) := by
    split_ifs with h
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      have ih := hook a b c d (by omega) hbc hcd
      have hs : scale (a+1) b c d = ((a:ℚ)+4) * scale a b c d := by
        unfold scale; rw [show a+1+3=(a+3)+1 by omega,Nat.factorial_succ]; push_cast; ring
      have e : a+1+b+c+d-1 = a+b+c+d := by omega
      simp only [Nat.add_one_sub_one, hs]
      rw [← mul_assoc, mul_comm _ ((a:ℚ)+4), mul_assoc, ih]
      dsimp [F,x,y,z,t,V]; try rw [e]
      push_cast; ring_nf
    · have e : a=b := by omega
      simp only [x,y,z,t,e,vand,Nat.cast_zero,zero_mul]; ring
  have qb : ((if c < b then (words a (b-1) c d).card else 0 : ℕ) : ℚ) * scale a b c d =
      F * (y*vand x (y-1) z t) := by
    split_ifs with h
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      have ih := hook a b c d (by omega) (by omega) hcd
      have hs : scale a (b+1) c d = ((b:ℚ)+3) * scale a b c d := by
        unfold scale; rw [show b+1+2=(b+2)+1 by omega,Nat.factorial_succ (b+2)]; push_cast; ring
      have e : a+(b+1)+c+d-1 = a+b+c+d := by omega
      simp only [Nat.add_one_sub_one, hs]
      rw [← mul_assoc, mul_comm _ ((b:ℚ)+3), mul_assoc, ih]
      dsimp [F,x,y,z,t,V]; try rw [e]
      push_cast; ring_nf
    · have e : b=c := by omega
      simp only [x,y,z,t,e,vand,Nat.cast_zero,zero_mul]; ring
  have qc : ((if d < c then (words a b (c-1) d).card else 0 : ℕ) : ℚ) * scale a b c d =
      F * (z*vand x y (z-1) t) := by
    split_ifs with h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
      have ih := hook a b c d hab (by omega) (by omega)
      have hs : scale a b (c+1) d = ((c:ℚ)+2) * scale a b c d := by
        unfold scale; rw [Nat.factorial_succ (c+1)]; push_cast; ring
      have e : a+b+(c+1)+d-1 = a+b+c+d := by omega
      simp only [Nat.add_one_sub_one, hs]
      rw [← mul_assoc, mul_comm _ ((c:ℚ)+2), mul_assoc, ih]
      dsimp [F,x,y,z,t,V]; try rw [e]
      push_cast; ring_nf
    · have e : c=d := by omega
      simp only [x,y,z,t,e,vand,Nat.cast_zero,zero_mul]; ring
  have qd : ((if 0 < d then (words a b c (d-1)).card else 0 : ℕ) : ℚ) * scale a b c d =
      F * (t*vand x y z (t-1)) := by
    split_ifs with h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      have ih := hook a b c d hab hbc (by omega)
      have hs : scale a b c (d+1) = ((d:ℚ)+1) * scale a b c d := by
        unfold scale; rw [Nat.factorial_succ d]; push_cast; ring
      have e : a+b+c+(d+1)-1 = a+b+c+d := by omega
      simp only [Nat.add_one_sub_one, hs]
      rw [← mul_assoc, mul_comm _ ((d:ℚ)+1), mul_assoc, ih]
      dsimp [F,x,y,z,t,V]; try rw [e]
      push_cast; ring_nf
    · have e : d=0 := by omega
      simp [t,e]
  have hfac : ((a+b+c+d).factorial : ℚ) = F*(x+y+z+t-6) := by
    have hn : a+b+c+d-1+1=a+b+c+d := by omega
    have hf := Nat.factorial_succ (a+b+c+d-1)
    rw [hn] at hf
    dsimp [F,x,y,z,t]; rw [hf]; push_cast; ring
  rw [card_step _ _ _ _ h0, Nat.cast_add,Nat.cast_add,Nat.cast_add,add_mul,add_mul,add_mul,qa,qb,qc,qd]
  rw [← mul_add,← mul_add,← mul_add,vand_step,hfac]
  simp [V,x,y,z,t,mul_assoc]
termination_by a+b+c+d
decreasing_by all_goals omega

theorem rectangle (n : ℕ) : ((words n n n n).card : ℚ) * scale n n n n =
    12 * ((4*n).factorial : ℚ) := by
  rw [hook n n n n le_rfl le_rfl le_rfl, show n+n+n+n=4*n by omega]
  unfold V vand
  ring

end FourRowBallot

namespace LatticeTableauProjection
open FourRowBallot LatticeWordSlacks
def merge (i : Fin 4) : Fin 3 := ![0,1,2,2] i
def shadow (w : FourRowBallot.Word) := w.reverse.map merge
structure Valid (a b c d : ℕ) (w : FourRowBallot.Word) : Prop where
  length : w.length = a+b+c+d
  fourth : w.count 3 = d
  endpoint : shift (shadow w) = ((a:ℤ)-b, 2*(b:ℤ)-c-d)
  legalPath : legal 0 (shadow w)

private theorem legal_snoc (l : LatticeWordSlacks.Word) (i : Fin 3)
    (h : legal 0 l) (e : good (shift (l++[i]))) : legal 0 (l++[i]) := by
  apply (legal_append _ _ _).2
  refine ⟨h, ?_⟩
  intro k hk
  have hk' : k ≤ 1 := hk
  have he := h l.length le_rfl
  have he' : good (shift l) := by simpa using he
  interval_cases k
  · simpa [shift] using he'
  · simpa [shift_append] using e

private theorem cons_valid {a b c d : ℕ} {w : FourRowBallot.Word} (v : Valid a b c d w)
    (i : Fin 4) (A B C D : ℕ)
    (da : A=a+(if i=0 then 1 else 0)) (db : B=b+(if i=1 then 1 else 0))
    (dc : C=c+(if i=2 then 1 else 0)) (dd : D=d+(if i=3 then 1 else 0))
    (ab : B≤A) (bc : C≤B) (cd : D≤C) : Valid A B C D (i::w) := by
  have sn : shadow (i::w)=shadow w++[merge i] := by simp [shadow]
  have ep : shift (shadow w++[merge i])=((A:ℤ)-B, 2*(B:ℤ)-C-D) := by
    rw [shift_append,v.endpoint]
    fin_cases i <;> simp_all [merge,shift,List.count_cons,Prod.ext_iff] <;> omega
  constructor
  · rw [List.length_cons,v.length]
    fin_cases i <;> simp_all <;> omega
  · fin_cases i <;> simp_all [List.count_cons,v.fourth]
  · rw [sn,ep]
  · rw [sn]
    apply legal_snoc _ _ v.legalPath
    rw [ep]
    constructor <;> dsimp <;> omega

private theorem mem_prepend {i : Fin 4} {s : Finset FourRowBallot.Word} {w} :
    w ∈ prependLetter i s ↔ ∃ l ∈ s, i::l=w := by exact Finset.mem_map

theorem sound (a b c d : ℕ) (ab : b≤a) (bc : c≤b) (cd : d≤c)
    (w : FourRowBallot.Word) (hw : w∈words a b c d) : Valid a b c d w := by
  rw [words] at hw
  split at hw
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by omega
    simp only [Finset.mem_singleton] at hw
    subst w
    exact ⟨rfl,rfl,by decide,by simp [legal,good,shadow,shift]⟩
  simp only [Finset.mem_union,mem_prepend] at hw
  rcases hw with (((⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩)
  all_goals split at hl
  any_goals contradiction
  · apply cons_valid (sound (a-1) b c d (by omega) bc cd l hl) 0 a b c d <;> simp_all <;> omega
  · apply cons_valid (sound a (b-1) c d (by omega) (by omega) cd l hl) 1 a b c d <;> simp_all <;> omega
  · apply cons_valid (sound a b (c-1) d ab (by omega) (by omega) l hl) 2 a b c d <;> simp_all <;> omega
  · apply cons_valid (sound a b c (d-1) ab bc (by omega) l hl) 3 a b c d <;> simp_all <;> omega
termination_by a+b+c+d
decreasing_by all_goals omega
end LatticeTableauProjection

namespace LatticeTableauProjection
open OMA.S_oeis_a361190 FourRowBallot LatticeWordSlacks
private def sites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :=
  Finset.univ.filter (fun j => f j=i)
private theorem nsites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :
    (sites f i).card = (List.ofFn f).count i := by
  induction m with
  | zero => simp [sites]
  | succ m ih =>
    rw [sites,Fin.card_filter_univ_succ,List.ofFn_succ,List.count_cons]
    change (if f 0=i then (sites (fun j => f j.succ) i).card+1 else _) = _
    have hrec := ih (fun j => f j.succ)
    unfold sites at hrec
    by_cases h : f 0=i <;> simp [h,sites,hrec]

private def reader (m : ℕ) (w : FourRowBallot.Word) (j : Fin m) : Fin 4 :=
  w.reverse[j.val]?.getD 0
private theorem read_back {m : ℕ} {w : FourRowBallot.Word} (h : w.length=m) :
    List.ofFn (reader m w) = w.reverse := by
  apply List.ext_getElem
  · simp [h]
  · intro j hj hj'
    simp [reader,List.getElem?_eq_getElem hj']

private def paths (n : ℕ) :=
  Finset.univ.filter (fun w : Fin (4*n) → Fin 3 =>
    (∀ k ≤ 4*n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w (4*n)=(0,0))

private def record (n : ℕ) (w : FourRowBallot.Word) :
    (Σ _ : Fin (4*n) → Fin 3, Finset (Fin (4*n))) :=
  ⟨merge ∘ reader (4*n) w, sites (reader (4*n) w) 3⟩

private theorem letter_unique {i j : Fin 4} (h : merge i=merge j) (h3 : i=3 ↔ j=3) : i=j := by
  fin_cases i <;> fin_cases j <;> simp_all [merge]

/-- Splitting the left steps of each registered excursion has at most C(2n,n) choices. -/
theorem fiber_bound (n : ℕ) : (words n n n n).card ≤ a n * (2*n).choose n := by
  let bundle := (paths n).sigma (fun f => (sites f 2).powersetCard n)
  have valid {w : FourRowBallot.Word} (hw : w∈words n n n n) := sound n n n n le_rfl le_rfl le_rfl w hw
  have len {w : FourRowBallot.Word} (hw : w∈words n n n n) : w.length=4*n := by
    have := (valid hw).length
    omega
  have cards {f : Fin (4*n) → Fin 3} (hf : f∈paths n) : (sites f 2).card=2*n := by
    have hp := (registered_iff f).1 (Finset.mem_filter.mp hf).2
    exact (nsites f 2).trans (return_counts hp.2 (by simp)).2.2
  have total : bundle.card = a n * (2*n).choose n := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _f ∈ paths n, (2*n).choose n := by
        apply Finset.sum_congr rfl
        intro f hf
        rw [Finset.card_powersetCard,cards hf]
      _ = _ := by simp [paths,a]
  rw [←total]
  apply Finset.card_le_card_of_injOn (record n)
  · intro w hw
    change w ∈ words n n n n at hw
    have back := read_back (len hw)
    have v := valid hw
    have p : List.ofFn (merge ∘ reader (4*n) w) = shadow w := by
      rw [←List.map_ofFn,back]; rfl
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(registered_iff _).2 ?_⟩
      change legal (0,0) (List.ofFn (merge ∘ reader (4*n) w)) ∧ shift (List.ofFn (merge ∘ reader (4*n) w))=0
      rw [p]
      exact ⟨v.legalPath,by rw [v.endpoint]; ext <;> dsimp <;> ring⟩
    · apply Finset.mem_powersetCard.mpr
      constructor
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,show merge (reader (4*n) w j)=2 by rw [hj']; decide⟩
      · change (sites (reader (4*n) w) 3).card=n
        rw [nsites,back,List.count_reverse,v.fourth]
  · intro u hu v hv h
    have e1 := congrArg Sigma.fst h
    have e2 := congrArg (fun z : Σ _ : Fin (4*n) → Fin 3, Finset (Fin (4*n)) => z.2) h
    have same : reader (4*n) u = reader (4*n) v := by
      funext j
      apply letter_unique (i := reader (4*n) u j) (j := reader (4*n) v j) (congrFun e1 j)
      have e := congrArg (fun t : Finset (Fin (4*n)) => j∈t) e2
      simpa [record,sites] using (Iff.of_eq e)
    have eq := congrArg List.ofFn same
    rw [read_back (len hu),read_back (len hv)] at eq
    simpa using congrArg List.reverse eq

/-- Counting all return words by their left-step and up-step positions. -/
theorem return_upper (n : ℕ) : a n ≤ (4*n).choose (2*n) * (2*n).choose n := by
  let allSets := (Finset.univ : Finset (Fin (4*n))).powersetCard (2*n)
  let bundle := allSets.sigma (fun L => (Finset.univ \ L).powersetCard n)
  let enc (f : Fin (4*n) → Fin 3) : (Σ _ : Finset (Fin (4*n)), Finset (Fin (4*n))) :=
    ⟨sites f 2, sites f 0⟩
  have total : bundle.card = (4*n).choose (2*n) * (2*n).choose n := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _L ∈ allSets, (2*n).choose n := by
        apply Finset.sum_congr rfl
        intro L hL
        have sz := (Finset.mem_powersetCard.mp hL).2
        rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ L),sz]
        simp [show 4*n-2*n=2*n by omega]
      _ = _ := by simp [allSets]
  rw [← total]
  change (paths n).card ≤ bundle.card
  apply Finset.card_le_card_of_injOn enc
  · intro f hf
    have h := (registered_iff f).1 (Finset.mem_filter.mp hf).2
    have c := return_counts (n := n) h.2 (by simp)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(nsites f 2).trans c.2.2⟩,
      Finset.mem_powersetCard.mpr ⟨?_,(nsites f 0).trans c.1⟩⟩
    intro j hj
    have eq := (Finset.mem_filter.mp hj).2
    simpa [enc,sites,eq]
  · intro u _ v _ he
    have e1 := congrArg Sigma.fst he
    have e2 := congrArg (fun z : Σ _ : Finset (Fin (4*n)), Finset (Fin (4*n)) => z.2) he
    funext j
    have eL : u j=2 ↔ v j=2 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e1)
    have eU : u j=0 ↔ v j=0 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e2)
    have small (x y : Fin 3) (a : x=0 ↔ y=0) (b : x=2 ↔ y=2) : x=y := by
      fin_cases x <;> fin_cases y <;> simp_all
    exact small _ _ eU eL

def denominator (n : ℕ) := (n+1)^3*(n+2)^2*(n+3)

private theorem central_factorial (n : ℕ) :
    (2*n).choose n * n.factorial * n.factorial=(2*n).factorial := by
  simpa [show 2*n-n=n by omega] using Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)

/-- A polynomial lower bound for the registered walk count. -/
theorem return_lower (n : ℕ) : 12*((4*n).choose (2*n)*(2*n).choose n) ≤ a n * denominator n := by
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
    _ ≤ (a n * (2*n).choose n) * (denominator n * n.factorial^4) := Nat.mul_le_mul_right _ (fiber_bound n)
    _ = _ := by ring

end LatticeTableauProjection

open Filter Topology OMA.S_oeis_a361190
namespace LatticeTableauProjection

theorem growth_upper (n : ℕ) : a n ≤ 64^n := by
  have h := Nat.mul_le_mul (Nat.centralBinom_le_four_pow (2*n)) (Nat.centralBinom_le_four_pow n)
  rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*n)=4*n by omega] at h
  calc
    _ ≤ _ := return_upper n
    _ ≤ _ := h
    _ = _ := by rw [pow_mul,←mul_pow]; norm_num

theorem growth_lower (n : ℕ) (hn : 128≤n) : 64^n ≤ a n * n^9 := by
  have h := Nat.mul_le_mul (Nat.four_pow_lt_mul_centralBinom (2*n) (by omega)).le
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).le
  rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*n)=4*n by omega] at h
  have den : denominator n ≤ (2*n)^3*(2*n)^2*(2*n) := by
    unfold denominator
    gcongr <;> omega
  calc
    64^n = 4^(2*n)*4^n := by rw [pow_mul,←mul_pow]; norm_num
    _ ≤ _ := h
    _ ≤ (2*n^2)*(12*((4*n).choose (2*n)*(2*n).choose n)) := by ring_nf; omega
    _ ≤ (2*n^2)*(a n*denominator n) := Nat.mul_le_mul_left _ (return_lower n)
    _ ≤ (2*n^2)*(a n*((2*n)^3*(2*n)^2*(2*n))) := by gcongr
    _ = (a n*n^8)*128 := by ring
    _ ≤ (a n*n^8)*n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

/-- The number of registered 4n-step excursions has exponential growth constant 64. -/
theorem growth_constant : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 64) := by
  have root : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have lower : Tendsto (fun n : ℕ => (64:ℝ) / (((n:ℝ) ^ (1/(n:ℝ)))^9)) atTop (𝓝 64) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (64:ℝ))).div (root.pow 9) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  all_goals filter_upwards [eventually_ge_atTop 128] with n hn
  all_goals have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  all_goals
    have undo : ((64:ℝ)^n)^(1/(n:ℝ))=64 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤64)]
      simp [hp.ne']
  · have h : (64:ℝ)^n ≤ (a n:ℝ)*(n:ℝ)^9 := by exact_mod_cast growth_lower n hn
    have r := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1/(n:ℝ))
    rw [undo,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hp.le,
      mul_comm ((9:ℕ):ℝ) (1/(n:ℝ)),Real.rpow_mul hp.le,Real.rpow_natCast] at r
    exact (div_le_iff₀ (by positivity)).2 r
  · have h : (a n:ℝ) ≤ (64:ℝ)^n := by exact_mod_cast growth_upper n
    simpa only [undo] using Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1/(n:ℝ))
end LatticeTableauProjection

#print axioms LatticeTableauProjection.return_lower
#print axioms LatticeTableauProjection.return_upper
#print axioms LatticeTableauProjection.growth_constant
