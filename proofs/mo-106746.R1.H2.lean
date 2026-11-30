import OMAReductions.R_mo_106746_R1


/-! Orbit counts and face lengths for combinatorial orientable embeddings. -/
namespace JohnsonCycleCounts

open Equiv
variable {D B : Type*} [Finite D]

theorem same_label (f : Perm D) (label : D → B) (step : ∀ x, label (f x) = label x)
    {x y : D} (h : f.SameCycle x y) : label x = label y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Perm.mul_apply, step, ← ih]

theorem sameCycle_iff (f : Perm D) (label : D → B) (rep : B → D)
    (step : ∀ x, label (f x) = label x)
    (reach : ∀ x, ∃ n : ℕ, (f^n) x = rep (label x)) (x y : D) :
    f.SameCycle x y ↔ label x = label y := by
  refine ⟨same_label f label step, ?_⟩
  intro h
  have path (x : D) : f.SameCycle x (rep (label x)) := by
    obtain ⟨n, hn⟩ := reach x
    exact ⟨(n : ℤ), by simpa using hn⟩
  exact (h ▸ path x).trans (path y).symm

theorem cycle_count_of_labels (f : Perm D) (label : D → B) (hs : Function.Surjective label)
    (he : ∀ x y, f.SameCycle x y ↔ label x = label y) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card B := by
  have ht : Perm.SameCycle.setoid f = Setoid.ker label := Setoid.ext he
  rw [ht]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective label hs)

variable {V : Type*} {G : SimpleGraph V}
open OMA.S_mo_106746

theorem rotate_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    (r d).fst = d.fst := by
  apply (hr _ _).mp
  exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl r d)

theorem face_tail {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    ((r * reverseDart G) d).fst = d.snd := rotate_tail hr d.symm

theorem face_ne {r : Perm G.Dart} (hr : isRotation G r) (d : G.Dart) :
    (r * reverseDart G) d ≠ d := by
  intro h
  have hv := congrArg (fun e : G.Dart ↦ e.fst) h
  rw [face_tail hr] at hv
  exact d.snd_ne_fst hv

theorem face_two_ne {r : Perm G.Dart} (hr : isRotation G r)
    (degree : ∀ d : G.Dart, ∃ e : G.Dart, e.fst = d.fst ∧ e ≠ d) (d : G.Dart) :
    (r * reverseDart G) ((r * reverseDart G) d) ≠ d := by
  let f := r * reverseDart G
  intro hf
  have hs : (f d).snd = d.fst := (face_tail hr (f d)).symm.trans (congrArg (fun e : G.Dart ↦ e.fst) hf)
  have he : f d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext (face_tail hr d) hs)
  have fix : r d.symm = d.symm := he
  obtain ⟨e, hfst, hne⟩ := degree d.symm
  have hc := (hr d.symm e).mpr hfst.symm
  exact hne (hc.eq_of_left fix).symm

end JohnsonCycleCounts


/-! A simple graph of minimum degree two has no faces of length one or two. -/
namespace JohnsonCycleCounts
open Equiv
variable {D : Type*} [Finite D] (f : Perm D)

def classOf (x : D) : (Quotient (Perm.SameCycle.setoid f)) := Quotient.mk _ x

theorem class_step (x : D) : classOf f (f x) = classOf f x := by
  apply Quotient.sound
  change f.SameCycle (f x) x
  exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f x)

theorem three_per_face (none : ∀ x, f x ≠ x) (ntwo : ∀ x, f (f x) ≠ x)
    (c : (Quotient (Perm.SameCycle.setoid f))) : 3 ≤ Nat.card {x : D // classOf f x = c} := by
  induction c using Quotient.inductionOn with
  | _ x =>
    let p : Fin 3 → {y : D // classOf f y = classOf f x} :=
      ![⟨x,rfl⟩, ⟨f x,class_step f x⟩, ⟨f (f x),(class_step f _).trans (class_step f _)⟩]
    have hinj : Function.Injective p := by
      intro i j h
      have hv := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all [p, (none x).symm, (ntwo x).symm, (none (f x)).symm]
    change 3 ≤ Nat.card {y : D // classOf f y = classOf f x}
    simpa using Nat.card_le_card_of_injective p hinj

theorem dart_count_eq [Fintype (Quotient (Perm.SameCycle.setoid f))] :
    Nat.card D = ∑ c : (Quotient (Perm.SameCycle.setoid f)), Nat.card {x : D // classOf f x = c} := by
  classical
  letI := Fintype.ofFinite D
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (classOf f))]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem face_bound (none : ∀ x, f x ≠ x) (ntwo : ∀ x, f (f x) ≠ x) :
    3 * Nat.card (Quotient (Perm.SameCycle.setoid f)) ≤ Nat.card D := by
  classical
  letI := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid f))
  rw [dart_count_eq f]
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using
    (Finset.sum_le_sum (s := Finset.univ) (fun (i : (Quotient (Perm.SameCycle.setoid f))) _ ↦ three_per_face f none ntwo i))

open OMA.S_mo_106746
theorem rotation_euler_bound {V : Type*} {G : SimpleGraph V} [Finite G.Dart]
    (r : Perm G.Dart) (hr : isRotation G r)
    (degree : ∀ d : G.Dart, ∃ e : G.Dart, e.fst = d.fst ∧ e ≠ d)
    {g : ℕ} (hE : 2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r)
    (heven : Even (Nat.card G.Dart)) :
    12 + Nat.card G.Dart ≤ 12*g + 6*Nat.card V := by
  have h := face_bound (r * reverseDart G) (face_ne hr) (face_two_ne hr degree)
  change 3 * faces G r ≤ _ at h
  obtain ⟨a, ha⟩ := heven
  omega

end JohnsonCycleCounts


/-! Exact numbers of vertices and darts in J(n,k), and Euler's bound for each rotation. -/
namespace JohnsonDegree
open OMA.S_mo_106746

variable {n k : ℕ} (S : Vertex n k)

theorem vertex_card : Nat.card (Vertex n k) = n.choose k := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_finset_len k).trans (by rw [Fintype.card_fin])

abbrev Swap := (↥S.val) × (↥S.valᶜ)

def newSet (ab : Swap S) := insert ab.2.val (S.val.erase ab.1.val)

theorem added_outside (ab : Swap S) : ab.2.val ∉ S.val := Finset.mem_compl.mp ab.2.property

theorem card_new (ab : Swap S) : (newSet S ab).card = k := by
  have ha := ab.1.property
  have hb := added_outside S ab
  rw [newSet, Finset.card_insert_of_notMem (by simpa [hb] using (show ab.2.val ∉ S.val.erase ab.1.val from fun h ↦ hb (Finset.mem_of_mem_erase h))),
    Finset.card_erase_of_mem ha, S.property]
  have := Finset.card_pos.mpr ⟨_,ha⟩
  omega

theorem old_minus_new (ab : Swap S) : S.val \ newSet S ab = {ab.1.val} := by
  have ha := ab.1.property
  have hb := added_outside S ab
  ext x
  simp [newSet, Finset.mem_sdiff,Finset.mem_erase]
  grind

theorem new_minus_old (ab : Swap S) : newSet S ab \ S.val = {ab.2.val} := by
  have hb := added_outside S ab
  ext x
  simp [newSet,Finset.mem_sdiff,Finset.mem_erase]
  grind

theorem adjacent_new (ab : Swap S) : (johnson n k).Adj S ⟨newSet S ab,card_new S ab⟩ := by
  constructor
  · intro h
    have hs := congrArg Subtype.val h
    change S.val = newSet S ab at hs
    have hb := added_outside S ab
    apply hb
    exact (show newSet S ab ⊆ S.val from hs.ge) (Finset.mem_insert_self ..)
  · have hi : S.val ∩ newSet S ab = S.val.erase ab.1.val := by
      ext x
      have hb := added_outside S ab
      simp [newSet,Finset.mem_erase]
      grind
    change (S.val ∩ newSet S ab).card + 1 = k
    rw [hi,Finset.card_erase_of_mem ab.1.property, S.property]
    have := Finset.card_pos.mpr ⟨_,ab.1.property⟩
    omega

def neighbor (ab : Swap S) : (johnson n k).neighborSet S :=
  ⟨⟨newSet S ab,card_new S ab⟩,adjacent_new S ab⟩

theorem injective_neighbor : Function.Injective (neighbor S) := by
  intro a b h
  have hs : newSet S a = newSet S b := congrArg (fun t : (johnson n k).neighborSet S ↦ t.val.val) h
  have h1 := (old_minus_new S a).symm.trans ((congrArg (fun s ↦ S.val \ s) hs).trans (old_minus_new S b))
  have h2 := (new_minus_old S a).symm.trans ((congrArg (fun s ↦ s \ S.val) hs).trans (new_minus_old S b))
  exact Prod.ext (Subtype.ext (Finset.singleton_inj.mp h1)) (Subtype.ext (Finset.singleton_inj.mp h2))

theorem surjective_neighbor : Function.Surjective (neighbor S) := by
  rintro ⟨T,hT⟩
  have hi := hT.2
  have hst := Finset.card_sdiff_add_card_inter S.val T.val
  have hts := Finset.card_sdiff_add_card_inter T.val S.val
  rw [Finset.inter_comm T.val] at hts
  have hc := S.property
  have hc' := T.property
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (S.val \ T.val).card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (T.val \ S.val).card = 1 by omega)
  have ha' : a ∈ S.val \ T.val := ha ▸ Finset.mem_singleton_self _
  have hb' : b ∈ T.val \ S.val := hb ▸ Finset.mem_singleton_self _
  refine ⟨(⟨a,(Finset.mem_sdiff.mp ha').1⟩,⟨b,Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb').2⟩),?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext x
  have h1 : (x ∈ S.val ∧ x ∉ T.val) ↔ x = a := by simpa [← Finset.mem_sdiff,ha]
  have h2 : (x ∈ T.val ∧ x ∉ S.val) ↔ x = b := by simpa [← Finset.mem_sdiff,hb]
  change x ∈ insert b (S.val.erase a) ↔ x ∈ T.val
  simp only [Finset.mem_insert,Finset.mem_erase]
  grind

theorem neighbor_card : Nat.card ((johnson n k).neighborSet S) = k*(n-k) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨injective_neighbor S,surjective_neighbor S⟩)]
  simp [Swap, Nat.card_prod, Nat.card_eq_fintype_card, S.property,Finset.card_compl]

end JohnsonDegree


/-! The Euler lower bound for every candidate Johnson rotation, and the bounds once
a rotation attaining the clique-gluing bound is supplied. -/
namespace JohnsonDegree
open Equiv OMA.S_mo_106746 JohnsonCycleCounts

local instance (n k : ℕ) : DecidableRel (johnson n k).Adj := fun s t ↦
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card + 1 = k))

theorem dart_card (n k : ℕ) : Nat.card (johnson n k).Dart = n.choose k * (k*(n-k)) := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  have h (v : Vertex n k) : (johnson n k).degree v = k*(n-k) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact neighbor_card v
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, vertex_card]

theorem enough_neighbors {n k : ℕ} (hd : 2 ≤ k*(n-k)) (d : (johnson n k).Dart) :
    ∃ e : (johnson n k).Dart, e.fst = d.fst ∧ e ≠ d := by
  let S := d.fst
  let u : (johnson n k).neighborSet S := ⟨d.snd,d.adj⟩
  have hn : 1 < Nat.card ((johnson n k).neighborSet S) := (neighbor_card S) ▸ hd
  haveI := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨w, hw⟩ := exists_ne u
  refine ⟨(johnson n k).dartOfNeighborSet S w,rfl,?_⟩
  intro he
  apply hw
  exact Subtype.ext (congrArg (fun e : (johnson n k).Dart ↦ e.snd) he)

def realizes {n k : ℕ} (g : ℕ) : Prop :=
  ∃ r : Equiv.Perm (johnson n k).Dart, isRotation _ r ∧
    2 + Nat.card (johnson n k).Dart / 2 = 2*g + Nat.card (Vertex n k) + faces _ r

theorem realized_euler {n k g : ℕ} (hd : 2 ≤ k*(n-k)) (hg : realizes (n := n) (k := k) g) :
    12 + n.choose k * k * (n-k) ≤ 12*g + 6*n.choose k := by
  classical
  obtain ⟨r,hr,hg⟩ := hg
  have heven : Even (Nat.card (johnson n k).Dart) := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.dart_card_eq_twice_card_edges]
    exact even_two_mul _
  have h := rotation_euler_bound r hr (enough_neighbors hd) hg heven
  simpa only [dart_card,vertex_card,Nat.mul_assoc] using h

theorem min_parameters {n k : ℕ} (hk : k ≤ n) :
    n.choose (min k (n-k)) = n.choose k ∧
    min k (n-k) * (n-min k (n-k)) = k*(n-k) := by
  rcases le_total k (n-k) with h|h
  · simp [Nat.min_eq_left h]
  · simp only [Nat.min_eq_right h,Nat.sub_sub_self hk,Nat.choose_symm hk,Nat.mul_comm, and_self]

theorem genus_zero_of_min_zero {n k : ℕ} (hk : k ≤ n) (hz : min k (n-k) = 0) :
    genus n k = 0 := by
  have h := (min_parameters hk).2
  rw [hz,zero_mul] at h
  have hc : Nat.card (johnson n k).Dart = 0 := by rw [dart_card, ← h, Nat.mul_zero]
  exact if_pos hc

theorem bounds_of_witness {n k : ℕ} (hk : k ≤ n) (ht : 0 < min k (n-k))
    {g : ℕ} (hg : realizes (n := n) (k := k) g) :
    genus n k ≤ g ∧
      (3 ≤ n → 12 + n.choose (min k (n-k)) * min k (n-k) * (n-min k (n-k)) ≤
        12*genus n k + 6*n.choose (min k (n-k))) := by
  have hv := Nat.choose_pos hk
  have h1 : 0 < k := lt_of_lt_of_le ht (min_le_left ..)
  have h2 : 0 < n-k := lt_of_lt_of_le ht (min_le_right ..)
  have hc : Nat.card (johnson n k).Dart ≠ 0 := by rw [dart_card]; positivity
  let S := {g : ℕ | realizes (n := n) (k := k) g}
  have hmin : genus n k = sInf S := if_neg hc
  have hreal : realizes (n := n) (k := k) (genus n k) := hmin ▸ Nat.sInf_mem (show S.Nonempty from ⟨_,hg⟩)
  constructor
  · rw [hmin]; exact Nat.sInf_le (show g ∈ S from hg)
  · intro hn
    have hd : 2 ≤ k*(n-k) := by
      by_cases h : k = 1
      · subst k; omega
      · calc
          2 ≤ k := by omega
          _ ≤ k*(n-k) := Nat.le_mul_of_pos_right _ h2
    obtain ⟨hv',hd'⟩ := min_parameters hk
    rw [hv',Nat.mul_assoc,hd',← Nat.mul_assoc]
    exact realized_euler hd hreal

end JohnsonDegree


/-! Merging cycles at a vertex changes the number of face cycles by at most one. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts
variable {D : Type*} [Finite D]
abbrev Cycles (f : Perm D) := Quotient (Perm.SameCycle.setoid f)
noncomputable abbrev count (f : Perm D) := Nat.card (Cycles f)

omit [Finite D] in
theorem swap_label {B : Type*} [DecidableEq D] (label : D → B) {a b : D}
    (hab : label a = label b) (x : D) : label (swap a b x) = label x := by
  by_cases ha : x = a
  · simpa [ha] using hab.symm
  by_cases hb : x = b
  · simpa [hb] using hab
  rw [swap_apply_of_ne_of_ne ha hb]

theorem count_le_swap [DecidableEq D] (f : Perm D) (a b : D) :
    count f ≤ count (swap a b * f) + 1 := by
  classical
  let f' := swap a b * f
  let A := classOf f a
  let B := classOf f b
  let collapse (q : Cycles f) := if q = B then A else q
  have eqAB : collapse A = collapse B := by simp [collapse]
  let label (x : D) := collapse (classOf f x)
  have step (x : D) : label (f' x) = label x := by
    change label (swap a b (f x)) = _
    rw [swap_label label eqAB]
    exact congrArg collapse (class_step f x)
  let through : Cycles f' → Cycles f := Quotient.lift label (fun _ _ h ↦ same_label f' label step h)
  let cover : Option (Cycles f') → Cycles f := Option.elim' B through
  have onto : Function.Surjective cover := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      by_cases hx : classOf f x = B
      · exact ⟨none, hx.symm⟩
      · refine ⟨some (classOf f' x), ?_⟩
        change (if classOf f x = B then A else _) = _
        exact if_neg hx
  simpa [Finite.card_option] using Nat.card_le_card_of_surjective cover onto

theorem swapped_cycle [DecidableEq D] (f : Perm D) {a b : D} (hab : ¬ f.SameCycle a b) :
    (swap a b * f).SameCycle a b := by
  let g := swap a b * f
  have walk (i : ℕ) : g.SameCycle a ((f^i) a) := by
    induction i with
    | zero => simpa using Perm.SameCycle.refl g a
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases ha : f ((f^i) a) = a
      · rw [ha]
      have hb : f ((f^i) a) ≠ b := by
        intro h
        exact hab (h ▸ ((Perm.SameCycle.refl f a).pow_right.apply_right))
      have he : g ((f^i) a) = f ((f^i) a) := swap_apply_of_ne_of_ne ha hb
      exact he ▸ ih.apply_right
  obtain ⟨i,hi⟩ := (Perm.SameCycle.refl f a).symm_apply_right.exists_nat_pow_eq
  have hpre : g.SameCycle a (f.symm a) := hi ▸ walk i
  have he : g (f.symm a) = b := by simp [g]
  exact (congrArg (g.SameCycle a) he).mp hpre.apply_right

theorem merge_count [DecidableEq D] (f : Perm D) {a b : D} (hab : ¬ f.SameCycle a b) :
    count (swap a b * f) + 1 = count f := by
  let g := swap a b * f
  have joined : classOf g a = classOf g b := Quotient.sound (swapped_cycle f hab)
  have step (x : D) : classOf g (f x) = classOf g x :=
    (swap_label (classOf g) joined (f x)).symm.trans (class_step g x)
  let q : Cycles f → Cycles g := Quotient.lift (classOf g) (fun _ _ h ↦ same_label f _ step h)
  have onto : Function.Surjective q := by
    intro z; induction z using Quotient.inductionOn with | _ x => exact ⟨classOf f x,rfl⟩
  have noninj : ¬ Function.Injective q := fun inj ↦ hab (Quotient.exact (inj (a₁ := classOf f a) (a₂ := classOf f b) joined))
  letI := Fintype.ofFinite (Cycles f)
  letI := Fintype.ofFinite (Cycles g)
  have strict : count g < count f := by
    simpa only [count,Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective q onto noninj
  exact le_antisymm strict (count_le_swap f a b)

end JohnsonSplice


/-! A family of rotations on pieces of a graph can be joined at common vertices.
Each join removes one source orbit and costs at most one face. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts
variable {D V : Type*} [Finite D]

theorem glue_rotations (tail : D → V) (onto : Function.Surjective tail)
    (flip r : Perm D) (step : ∀ x, tail (r x) = tail x) :
    ∃ R : Perm D, (∀ x y, R.SameCycle x y ↔ tail x = tail y) ∧
      count (r * flip) + Nat.card V ≤ count (R * flip) + count r := by
  classical
  by_cases full : ∀ x y, tail x = tail y → r.SameCycle x y
  · have he (x y : D) : r.SameCycle x y ↔ tail x = tail y :=
      ⟨same_label r tail step,full x y⟩
    have hc : count r = Nat.card V := cycle_count_of_labels r tail onto he
    exact ⟨r,he,by rw [hc]⟩
  push Not at full
  obtain ⟨a,b,ht,hab⟩ := full
  let r' := swap a b * r
  have hstep (x : D) : tail (r' x) = tail x :=
    (swap_label tail ht (r x)).trans (step x)
  have hc : count r' + 1 = count r := merge_count r hab
  obtain ⟨R,hR,hF⟩ := glue_rotations tail onto flip r' hstep
  have hcost : count (r * flip) ≤ count (r' * flip) + 1 := by
    simpa only [r',mul_assoc] using count_le_swap (r * flip) a b
  exact ⟨R,hR,by omega⟩
termination_by count r
decreasing_by classical exact (merge_count r hab).le

end JohnsonSplice


/-! The sign of a finite permutation, counting singleton orbits as cycles. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem count_le_size (f : Perm D) : count f ≤ Nat.card D :=
  Nat.card_le_card_of_surjective (classOf f) (fun q ↦ Quotient.exists_rep q)

theorem count_identity : count (1 : Perm D) = Nat.card D := by
  apply cycle_count_of_labels (1 : Perm D) id Function.surjective_id
  simp [Perm.SameCycle]

theorem sign_eq_cycles (f : Perm D) : Perm.sign f = (-1 : ℤˣ) ^ (Nat.card D - count f) := by
  classical
  by_cases hid : f = 1
  · rw [hid,count_identity,Nat.sub_self,pow_zero,map_one]
  have hm : ∃ x, f x ≠ x := by
    by_contra! h; exact hid (Perm.ext fun x ↦ h x)
  obtain ⟨x,hx⟩ := hm
  let t := swap x (f x)
  let g := t * f
  have hxf : g x = x := by simp [g,t]
  have hdist : ¬ g.SameCycle x (f x) := fun h ↦ hx (h.eq_of_left hxf).symm
  have hundo : t*g = f := by simp [g,t,← mul_assoc]
  have hc := merge_count g hdist
  change count (t*g) + 1 = count g at hc
  rw [hundo] at hc
  have hbound := count_le_size g
  have hdiff : Nat.card D - count f = (Nat.card D - count g) + 1 := by omega
  have hsg := sign_eq_cycles g
  calc
    Perm.sign f = Perm.sign (t*g) := congrArg Perm.sign hundo.symm
    _ = (-1 : ℤˣ) * Perm.sign g := by simp [t, Perm.sign_swap hx.symm]
    _ = (-1 : ℤˣ) ^ (Nat.card D - count f) := by rw [hsg,hdiff,pow_succ']
termination_by Nat.card D - count f
decreasing_by exact hdiff ▸ Nat.lt_succ_self _

end JohnsonSplice


/-! Counts for connected components of a pair of permutations. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts
variable {D : Type*} [Finite D]

abbrev joint (f h : Perm D) : Setoid D :=
  Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid h
noncomputable abbrev components (f h : Perm D) := Nat.card (Quotient (joint f h))
def componentOf (f h : Perm D) (x : D) : Quotient (joint f h) := Quotient.mk _ x

theorem joint_label {B : Type*} (f h : Perm D) (label : D → B)
    (sf : ∀ x, label (f x) = label x) (sh : ∀ x, label (h x) = label x) :
    joint f h ≤ Setoid.ker label :=
  sup_le (fun _ _ hab ↦ same_label f label sf hab) (fun _ _ hab ↦ same_label h label sh hab)

theorem left_step (f h : Perm D) (x : D) : componentOf f h (f x) = componentOf f h x := by
  apply Quotient.sound
  exact Setoid.le_def.mp (show Perm.SameCycle.setoid f ≤ joint f h from le_sup_left) (Perm.SameCycle.refl f x).apply_left

theorem right_step (f h : Perm D) (x : D) : componentOf f h (h x) = componentOf f h x := by
  apply Quotient.sound
  exact Setoid.le_def.mp (show Perm.SameCycle.setoid h ≤ joint f h from le_sup_right) (Perm.SameCycle.refl h x).apply_left

theorem product_orbit (f h : Perm D) {a b : D} (hab : (f*h).SameCycle a b) :
    componentOf f h a = componentOf f h b :=
  same_label (f*h) _ (fun x ↦ (left_step f h (h x)).trans (right_step f h x)) hab

theorem component_le_swap_same [DecidableEq D] (f h : Perm D) {a b : D}
    (hab : componentOf f h a = componentOf f h b) :
    components f h ≤ components (swap a b * f) h := by
  let label := componentOf f h
  have step (x : D) : label ((swap a b * f) x) = label x :=
    (swap_label label hab (f x)).trans (left_step f h x)
  let proj : Quotient (joint (swap a b * f) h) → Quotient (joint f h) :=
    Quotient.lift label (joint_label _ _ label step (right_step f h))
  apply Nat.card_le_card_of_surjective proj
  intro q
  induction q using Quotient.inductionOn with | _ x => exact ⟨Quotient.mk _ x,rfl⟩

theorem component_le_swap [DecidableEq D] (f h : Perm D) (a b : D) :
    components f h ≤ components (swap a b * f) h + 1 := by
  classical
  let g := swap a b * f
  let A := componentOf f h a
  let B := componentOf f h b
  let collapse (q : Quotient (joint f h)) := if q = B then A else q
  let label (x : D) := collapse (componentOf f h x)
  have he : label a = label b := by change collapse A = collapse B; simp [collapse]
  have step (x : D) : label (g x) = label x :=
    (swap_label label he (f x)).trans (congrArg collapse (left_step f h x))
  let through : Quotient (joint g h) → Quotient (joint f h) := Quotient.lift label
    (joint_label _ _ label step (fun x ↦ congrArg collapse (right_step f h x)))
  let cover : Option (Quotient (joint g h)) → Quotient (joint f h) := Option.elim' B through
  have onto : Function.Surjective cover := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      by_cases hx : componentOf f h x = B
      · exact ⟨none,hx.symm⟩
      · exact ⟨some (componentOf g h x),if_neg hx⟩
  simpa only [Finite.card_option] using Nat.card_le_card_of_surjective cover onto

theorem components_one (h : Perm D) : components 1 h = count h := by
  have hle : Perm.SameCycle.setoid (1 : Perm D) ≤ Perm.SameCycle.setoid h := by
    intro x y hxy
    change (1 : Perm D).SameCycle x y at hxy
    exact (hxy.eq_of_left rfl) ▸ Perm.SameCycle.refl h x
  unfold components joint
  rw [sup_eq_right.mpr hle]

end JohnsonSplice


/-! The Euler characteristic inequality and parity for a finite orientable map. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem euler_inequality (f h : Perm D) :
    count f + count h + count (f*h) ≤ Nat.card D + 2 * components f h := by
  classical
  by_cases hid : f = 1
  · subst f; rw [count_identity,one_mul,components_one]; omega
  have hm : ∃ x, f x ≠ x := by
    by_contra! hh; exact hid (Perm.ext fun x ↦ hh x)
  obtain ⟨x,hx⟩ := hm
  let t := swap x (f x)
  let g := t*f
  have hxf : g x = x := by simp [g,t]
  have hdist : ¬ g.SameCycle x (f x) := fun hs ↦ hx (hs.eq_of_left hxf).symm
  have undo : t*g = f := by simp [g,t,← mul_assoc]
  have hc := merge_count g hdist
  change count (t*g) + 1 = count g at hc
  rw [undo] at hc
  have bound := count_le_size g
  have dec : Nat.card D - count g < Nat.card D - count f := by omega
  have ih := euler_inequality g h
  by_cases hj : componentOf g h x = componentOf g h (f x)
  · have comp := component_le_swap_same g h hj
    change components g h ≤ components (t*g) h at comp
    rw [undo] at comp
    have face := count_le_swap (f*h) x (f x)
    change count (f*h) ≤ count (t*(f*h)) + 1 at face
    rw [← mul_assoc] at face
    change count (f*h) ≤ count (g*h)+1 at face
    omega
  · have sep : ¬ (g*h).SameCycle x (f x) := fun hs ↦ hj (product_orbit g h hs)
    have face := merge_count (g*h) sep
    change count (t*(g*h))+1 = count (g*h) at face
    rw [← mul_assoc,undo] at face
    have comp := component_le_swap g h x (f x)
    change components g h ≤ components (t*g) h + 1 at comp
    rw [undo] at comp
    omega
termination_by Nat.card D - count f
decreasing_by exact dec

theorem euler_genus (f h : Perm D) :
    ∃ g : ℕ, 2 * components f h + Nat.card D =
      2*g + count f + count h + count (f*h) := by
  have upper := euler_inequality f h
  have hf := count_le_size f
  have hh := count_le_size h
  have hfh := count_le_size (f*h)
  have sign := map_mul Perm.sign f h
  rw [sign_eq_cycles,sign_eq_cycles,sign_eq_cycles,← pow_add] at sign
  have z := congrArg (fun x : ℤˣ ↦ (x : ℤ)) sign
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] at z
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two
    ((Nat.card D - count f) + (Nat.card D - count h))] at z
  have modEq : (Nat.card D - count (f*h)) % 2 =
      ((Nat.card D - count f) + (Nat.card D - count h)) % 2 := by
    have m1 := Nat.mod_lt (Nat.card D - count (f*h)) (by decide : 0 < 2)
    have m2 := Nat.mod_lt ((Nat.card D - count f) + (Nat.card D - count h)) (by decide : 0 < 2)
    interval_cases (Nat.card D - count (f*h)) % 2 <;>
      interval_cases ((Nat.card D - count f) + (Nat.card D - count h)) % 2 <;> norm_num at *
  exact ⟨(2 * components f h + Nat.card D - (count f + count h + count (f*h))) / 2,by omega⟩

end JohnsonSplice


/-! Exchanging an element outside a target subset for a missing one builds a walk. -/
namespace JohnsonDegree
open OMA.S_mo_106746

theorem reachable {n k : ℕ} (S T : Vertex n k) : (johnson n k).Reachable S T := by
  classical
  by_cases he : S = T
  · subst T; exact .rfl
  have hn : (S.val \ T.val).Nonempty := by
    by_contra! empty
    have hs := Finset.sdiff_eq_empty_iff_subset.mp empty
    exact he (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [S.property,T.property])))
  have hc := Finset.card_sdiff_comm (S.property.trans T.property.symm)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (T.val \ S.val).card from hc ▸ Finset.card_pos.mpr ⟨a,ha⟩)
  let ab : Swap S := (⟨a,(Finset.mem_sdiff.mp ha).1⟩,⟨b,Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb).2⟩)
  let U : Vertex n k := ⟨newSet S ab,card_new S ab⟩
  have hdiff : U.val \ T.val = (S.val \ T.val).erase a := by
    change insert b (S.val.erase a) \ T.val = _
    rw [Finset.insert_sdiff_of_mem _ (Finset.mem_sdiff.mp hb).1,Finset.erase_sdiff_comm]
  have dec : (U.val \ T.val).card < (S.val \ T.val).card := by
    rw [hdiff]; exact Finset.card_erase_lt_of_mem ha
  exact (adjacent_new S ab).reachable.trans (reachable U T)
termination_by (S.val \ T.val).card
decreasing_by exact dec

end JohnsonDegree


/-! Euler's formula gives a nonnegative integral genus for every rotation of a
finite connected simple graph with edges. -/
namespace JohnsonSplice
open Equiv JohnsonCycleCounts OMA.S_mo_106746
variable {V : Type*} {G : SimpleGraph V}

theorem flip_cycles [Finite G.Dart] :
    count (reverseDart G) = Nat.card G.edgeSet := by
  let edge (d : G.Dart) : G.edgeSet := ⟨d.edge,d.edge_mem⟩
  have onto : Function.Surjective edge := by
    rintro ⟨e,he⟩
    obtain ⟨v,w⟩ := e
    exact ⟨⟨(v,w),he⟩,rfl⟩
  have he (d e : G.Dart) : (reverseDart G).SameCycle d e ↔ edge d = edge e := by
    constructor
    · apply same_label _ edge (fun d ↦ Subtype.ext d.edge_symm)
    · intro h
      rcases (SimpleGraph.dart_edge_eq_iff d e).mp (congrArg Subtype.val h) with rfl | rfl
      · exact .refl _ _
      · exact (Perm.SameCycle.refl (reverseDart G) e).apply_left
  exact cycle_count_of_labels _ edge onto he

theorem components_connected [Finite G.Dart] [Nonempty G.Dart]
    (r : Perm G.Dart) (hr : isRotation G r) (hc : G.Preconnected)
    (onto : Function.Surjective (fun d : G.Dart ↦ d.fst)) : components r (reverseDart G) = 1 := by
  classical
  let component := componentOf r (reverseDart G)
  have eq_tail {d e : G.Dart} (h : d.fst = e.fst) : component d = component e :=
    Quotient.sound (Setoid.le_def.mp (show Perm.SameCycle.setoid r ≤ joint r (reverseDart G)
      from le_sup_left) ((hr d e).mpr h))
  let label (v : V) := component (onto v).choose
  have label_tail (d : G.Dart) : label d.fst = component d := eq_tail (onto d.fst).choose_spec
  have across {v w : V} (h : G.Adj v w) : label v = label w := by
    let d : G.Dart := ⟨(v,w),h⟩
    exact (label_tail d).trans ((right_step r (reverseDart G) d).symm.trans (label_tail d.symm).symm)
  have along {v w : V} (p : G.Walk v w) : label v = label w := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (across h).trans ih
  haveI : Subsingleton (Quotient (joint r (reverseDart G))) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with
    | _ d =>
      induction b using Quotient.inductionOn with
      | _ e =>
        exact (label_tail d).symm.trans ((along (hc d.fst e.fst).some).trans (label_tail e))
  have : Nonempty (Quotient (joint r (reverseDart G))) := ⟨component (Classical.choice (inferInstance : Nonempty G.Dart))⟩
  exact Nat.card_unique

theorem rotation_has_genus [Fintype V] [Nonempty G.Dart] (r : Perm G.Dart) (hr : isRotation G r)
    (hc : G.Preconnected) (onto : Function.Surjective (fun d : G.Dart ↦ d.fst)) :
    ∃ g : ℕ, 2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r := by
  classical
  have hR : count r = Nat.card V := cycle_count_of_labels _ _ onto hr
  have hE := flip_cycles (G := G)
  have hD : Nat.card G.Dart = 2*Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,G.dart_card_eq_twice_card_edges,G.edgeFinset_card]
  obtain ⟨g,hg⟩ := euler_genus r (reverseDart G)
  rw [components_connected r hr hc onto,hR,hE] at hg
  change 2*1+Nat.card G.Dart = 2*g+Nat.card V+Nat.card G.edgeSet+faces G r at hg
  exact ⟨g,by omega⟩

end JohnsonSplice


/-! Unconditional lower bound for the orientable genus, and an upper bound
obtained from any permutation that preserves dart tails. -/
namespace JohnsonDegree
open Equiv OMA.S_mo_106746 JohnsonCycleCounts JohnsonSplice

theorem sharp_bounds_from_pieces {n k : ℕ} (hk : k ≤ n) (ht : 0 < min k (n-k))
    (r : Perm (johnson n k).Dart) (step : ∀ d, (r d).fst = d.fst) :
    (3 ≤ n → 12 + n.choose (min k (n-k)) * min k (n-k) * (n-min k (n-k)) ≤
      12*genus n k + 6*n.choose (min k (n-k))) ∧
    2*genus n k + 2*n.choose k + count (r * reverseDart (johnson n k)) ≤
      2 + Nat.card (johnson n k).Dart / 2 + count r := by
  classical
  have h1 : 0 < k := lt_of_lt_of_le ht (min_le_left ..)
  have h2 : 0 < n-k := lt_of_lt_of_le ht (min_le_right ..)
  have onto : Function.Surjective (fun d : (johnson n k).Dart ↦ d.fst) := by
    intro S
    have hN : 0 < Nat.card ((johnson n k).neighborSet S) := by rw [neighbor_card]; positivity
    let u := Classical.choice (Finite.card_pos_iff.mp hN)
    exact ⟨(johnson n k).dartOfNeighborSet S u,rfl⟩
  have : Nonempty (johnson n k).Dart := by
    apply Finite.card_pos_iff.mp
    rw [dart_card]; exact Nat.mul_pos (Nat.choose_pos hk) (Nat.mul_pos h1 h2)
  obtain ⟨R,hR,hF⟩ := glue_rotations _ onto (reverseDart (johnson n k)) r step
  obtain ⟨g,hg⟩ := rotation_has_genus R hR reachable onto
  obtain ⟨hmin,hlow⟩ := bounds_of_witness hk ht (show realizes _ from ⟨R,hR,hg⟩)
  refine ⟨hlow,?_⟩
  change count (r * reverseDart _) + Nat.card (Vertex n k) ≤ faces _ R + count r at hF
  rw [vertex_card] at hF hg
  omega

theorem genus_lower {n k : ℕ} (hk : k ≤ n) (ht : 0 < min k (n-k)) (hn : 3 ≤ n) :
    12 + n.choose (min k (n-k)) * min k (n-k) * (n-min k (n-k)) ≤
      12*genus n k + 6*n.choose (min k (n-k)) :=
  (sharp_bounds_from_pieces hk ht 1 (fun _ ↦ rfl)).1 hn

end JohnsonDegree

theorem OMA.solution : OMA.R_mo_106746_R1.H2 := by
  intro n k
  refine ⟨JohnsonDegree.dart_card n k,?_⟩
  intro hd
  have hk : k ≤ n := by by_contra! h; rw [Nat.sub_eq_zero_of_le h.le,Nat.mul_zero] at hd; omega
  have ht : 0 < min k (n-k) := by
    apply lt_min
    · by_contra! h; have hk0 : k = 0 := by omega
      rw [hk0,zero_mul] at hd; omega
    · by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hd; omega
  have hn : 3 ≤ n := by
    by_contra! h
    interval_cases n <;> interval_cases k <;> norm_num at hd
  obtain ⟨hc,hm⟩ := JohnsonDegree.min_parameters hk
  have low := JohnsonDegree.genus_lower hk ht hn
  rw [hc,Nat.mul_assoc,hm] at low
  rwa [JohnsonDegree.dart_card]
