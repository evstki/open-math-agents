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


/-! Equality in the triangular face bound forces every boundary to have length three. -/
namespace JohnsonCycleCounts
open Equiv
variable {D : Type*} [Finite D] (f : Perm D)

theorem four_if_nontriangle (none : ∀ x, f x ≠ x) (ntwo : ∀ x, f (f x) ≠ x)
    {x : D} (h : f (f (f x)) ≠ x) :
    4 ≤ Nat.card {y : D // classOf f y = classOf f x} := by
  let p : Fin 4 → {y : D // classOf f y = classOf f x} :=
    ![⟨x,rfl⟩, ⟨f x,class_step f x⟩, ⟨f (f x),(class_step f _).trans (class_step f _)⟩,
      ⟨f (f (f x)),(class_step f _).trans ((class_step f _).trans (class_step f _))⟩]
  have hinj : Function.Injective p := by
    intro i j h'
    have hv := congrArg Subtype.val h'
    fin_cases i <;> fin_cases j <;>
      simp_all [p, (none x).symm, (none (f x)).symm, (none (f (f x))).symm, (ntwo x).symm,
        (ntwo (f x)).symm, h.symm]
  simpa using Nat.card_le_card_of_injective p hinj

theorem triangular_of_face_count (none : ∀ x, f x ≠ x) (ntwo : ∀ x, f (f x) ≠ x)
    (h : Nat.card D ≤ 3*Nat.card (Quotient (Perm.SameCycle.setoid f))) (x : D) : f (f (f x)) = x := by
  classical
  letI := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid f))
  by_contra h3
  have h4 := four_if_nontriangle f none ntwo h3
  have hlt : (∑ _ : (Quotient (Perm.SameCycle.setoid f)), 3) < ∑ c : (Quotient (Perm.SameCycle.setoid f)), Nat.card {y : D // classOf f y = c} :=
    Finset.sum_lt_sum (fun c _ ↦ three_per_face f none ntwo c)
      ⟨classOf f x, Finset.mem_univ _, by omega⟩
  rw [← dart_count_eq f] at hlt
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  rw [Nat.card_eq_fintype_card (α := (Quotient (Perm.SameCycle.setoid f)))] at h
  omega

end JohnsonCycleCounts


/-! A Hamiltonian cycle of the triangular prism crosses between its two triangles twice. -/
namespace JohnsonPrism

def rail (i : Fin 6) : ℕ := i.val / 3

def side (i : Fin 6) (a : Fin 3) : Fin 6 :=
  if a.val = 2 then Fin.ofNat 6 (i.val+3)
  else Fin.ofNat 6 (3*rail i + (i.val+1+a.val)%3)

def crossing (i j : Fin 6) : ℕ := if rail i = rail j then 0 else 1

def total (s : Fin 6 → Fin 6) : ℕ := ∑ i, crossing i (s i)

def seen (s : Fin 6 → Fin 6) (j : Fin 6) : Prop :=
  ∃ t : Fin 6, s^[t.val] 0 = j
instance (s : Fin 6 → Fin 6) (j : Fin 6) : Decidable (seen s j) :=
  inferInstanceAs (Decidable (∃ t : Fin 6, s^[t.val] 0 = j))

def check (c : Fin 6 → Fin 3) : Prop :=
  let s := fun i ↦ side i (c i)
  total s = 2 ∨ ¬Function.Injective s ∨
    ((∃ j, ¬seen s j) ∧ seen s 0 ∧ ∀ i, seen s i → seen s (s i))

instance (c : Fin 6 → Fin 3) : Decidable (check c) := by unfold check; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem all_checked : ∀ c : Fin 6 → Fin 3, check c := by decide

theorem two_crossings (s : Fin 6 → Fin 6) (hinj : Function.Injective s)
    (hadj : ∀ i, ∃ a : Fin 3, s i = side i a)
    (reach : ∀ j, ∃ n : ℕ, s^[n] 0 = j) : total s = 2 := by
  choose c hc using hadj
  have he : (fun i ↦ side i (c i)) = s := funext fun i ↦ (hc i).symm
  have h := all_checked c
  unfold check at h
  dsimp only at h
  rw [he] at h
  rcases h with h|h|⟨⟨j,hj⟩,hz,hs⟩
  · exact h
  · exact False.elim (h hinj)
  · obtain ⟨n, hn⟩ := reach j
    apply False.elim
    apply hj
    rw [← hn]
    clear hn
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply', hc]; exact hs _ ih

end JohnsonPrism


/-! The number of darts in any union of triangular faces is divisible by three. -/
namespace JohnsonCycleCounts
open Equiv
theorem three_dvd_flags {D : Type*} [Finite D] (f : Perm D) (flag : D → Prop)
    (stable : ∀ x, flag x → flag (f x)) (h3 : ∀ x, f (f (f x)) = x)
    (h1 : ∀ x, f x ≠ x) : 3 ∣ Nat.card {x // flag x} := by
  classical
  let A := {x // flag x}
  letI := Fintype.ofFinite A
  let s : Perm A := {
    toFun := fun x ↦ ⟨f x.val,stable _ x.property⟩
    invFun := fun x ↦ ⟨f (f x.val),stable _ (stable _ x.property)⟩
    left_inv := fun x ↦ Subtype.ext (h3 x.val)
    right_inv := fun x ↦ Subtype.ext (h3 x.val) }
  have hpow : s^(3^1) = 1 := by
    ext x
    exact congrArg Subtype.val (show s (s (s x)) = x from Subtype.ext (h3 x.val))
  have hsup : s.supportᶜ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he : s x = x := by simpa using hx
    exact h1 x.val (congrArg Subtype.val he)
  have h := Perm.card_compl_support_modEq (p := 3) (n := 1) hpow
  rw [hsup, Finset.card_empty] at h
  rw [Nat.card_eq_fintype_card (α := A)]
  exact Nat.modEq_zero_iff_dvd.mp h.symm

end JohnsonCycleCounts


/-! A concrete 18-face rotation of the 10-vertex Johnson graph. The finite tables
are checked from their definitions, including the graph isomorphism. -/
namespace JohnsonFive
open Equiv OMA.S_mo_106746 JohnsonCycleCounts
abbrev V := Vertex 5 2
abbrev G := johnson 5 2
abbrev D := G.Dart
local instance : DecidableRel G.Adj := fun s t ↦
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card + 1 = 2))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertex : Fin 10 → V := ![⟨{0,1}, by decide⟩, ⟨{0,2}, by decide⟩, ⟨{0,3}, by decide⟩, ⟨{0,4}, by decide⟩, ⟨{1,2}, by decide⟩, ⟨{1,3}, by decide⟩, ⟨{1,4}, by decide⟩, ⟨{2,3}, by decide⟩, ⟨{2,4}, by decide⟩, ⟨{3,4}, by decide⟩]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertexCode (v : V) : Fin 10 :=
  Fin.ofNat 10 ((List.ofFn vertex).idxOf v)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem vertex_decode : ∀ v : V, vertex (vertexCode v) = v := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem vertex_encode : ∀ i, vertexCode (vertex i) = i := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertexEquiv : Fin 10 ≃ V := ⟨vertex, vertexCode, vertex_encode, vertex_decode⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def src : Fin 60 → Fin 10 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def dst : Fin 60 → Fin 10 := ![1, 2, 3, 4, 5, 6, 0, 2, 3, 4, 7, 8, 0, 1, 3, 5, 7, 9, 0, 1, 2, 6, 8, 9, 0, 1, 5, 6, 7, 8, 0, 2, 4, 6, 7, 9, 0, 3, 4, 5, 8, 9, 1, 2, 4, 5, 8, 9, 1, 3, 4, 6, 7, 9, 2, 3, 5, 6, 7, 8]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem dart_valid : ∀ i, G.Adj (vertex (src i)) (vertex (dst i)) := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def dart (i : Fin 60) : D := ⟨⟨vertex (src i), vertex (dst i)⟩, dart_valid i⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def pairCode : Fin 100 → Fin 60 := ![0, 0, 1, 2, 3, 4, 5, 0, 0, 0, 6, 0, 7, 8, 9, 0, 0, 10, 11, 0, 12, 13, 0, 14, 0, 15, 0, 16, 0, 17, 18, 19, 20, 0, 0, 0, 21, 0, 22, 23, 24, 25, 0, 0, 0, 26, 27, 28, 29, 0, 30, 0, 31, 0, 32, 0, 33, 34, 0, 35, 36, 0, 0, 37, 38, 39, 0, 0, 40, 41, 0, 42, 43, 0, 44, 45, 0, 0, 46, 47, 0, 48, 0, 49, 50, 0, 51, 52, 0, 53, 0, 0, 54, 55, 0, 56, 57, 58, 59, 0]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def dartCode (d : D) : Fin 60 := pairCode (Fin.ofNat 100 (10*(vertexCode d.fst).val + (vertexCode d.snd).val))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem dart_encode : ∀ i, dartCode (dart i) = i := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem dart_decode : ∀ d : D, dart (dartCode d) = d := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def dartEquiv : Fin 60 ≃ D := ⟨dart, dartCode, dart_encode, dart_decode⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def nextAt : Fin 60 → Fin 60 := ![2, 4, 5, 0, 3, 1, 9, 10, 6, 7, 11, 8, 15, 12, 16, 17, 13, 14, 19, 22, 23, 18, 20, 21, 26, 24, 27, 29, 25, 28, 34, 33, 30, 32, 35, 31, 37, 41, 39, 36, 38, 40, 43, 47, 46, 44, 42, 45, 52, 48, 51, 53, 50, 49, 56, 54, 58, 55, 59, 57]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def previousAt : Fin 60 → Fin 60 := ![3, 5, 0, 4, 1, 2, 8, 9, 11, 6, 7, 10, 13, 16, 17, 12, 14, 15, 21, 18, 22, 23, 19, 20, 25, 28, 24, 26, 29, 27, 32, 35, 33, 31, 30, 34, 39, 36, 40, 38, 41, 37, 46, 42, 45, 47, 44, 43, 49, 53, 52, 50, 48, 51, 55, 57, 54, 59, 56, 58]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def indexedRotation : Perm (Fin 60) :=
  ⟨nextAt, previousAt, by decide, by decide⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def rotation : Perm D := dartEquiv.permCongr indexedRotation
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def face : Perm D := rotation * reverseDart G
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertexRep : Fin 10 → Fin 60 := ![0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertexLabel : Fin 60 → Fin 10 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def vertexSteps : Fin 60 → ℕ := ![0, 3, 5, 1, 2, 4, 0, 4, 1, 5, 3, 2, 0, 1, 3, 5, 2, 4, 0, 5, 3, 1, 4, 2, 0, 1, 5, 4, 2, 3, 0, 3, 1, 2, 5, 4, 0, 5, 2, 1, 3, 4, 0, 5, 2, 3, 1, 4, 0, 1, 4, 3, 5, 2, 0, 1, 5, 2, 4, 3]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def faceRep : Fin 18 → Fin 60 := ![0, 1, 2, 3, 4, 5, 8, 10, 11, 14, 16, 17, 21, 27, 28, 29, 35, 40]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def faceLabel : Fin 60 → Fin 18 := ![0, 1, 2, 3, 4, 5, 2, 4, 6, 0, 7, 8, 4, 7, 9, 1, 10, 11, 5, 2, 10, 12, 6, 9, 0, 4, 3, 13, 14, 15, 3, 11, 13, 1, 4, 16, 1, 5, 15, 13, 17, 12, 8, 7, 4, 16, 14, 10, 6, 10, 14, 15, 8, 17, 9, 12, 11, 17, 16, 10]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def faceSteps : Fin 60 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 1, 1, 0, 3, 0, 0, 1, 2, 1, 0, 2, 2, 1, 3, 2, 0, 0, 0, 1, 1, 1, 2, 5, 0, 1, 2, 1, 2, 0, 2, 1, 2, 4, 1, 2, 4, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 3]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem rotation_step : ∀ i, vertexLabel (dartCode (rotation (dart i))) = vertexLabel i := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem rotation_reach : ∀ i, (rotation ^ vertexSteps i) (dart i) = dart (vertexRep (vertexLabel i)) := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem face_step : ∀ i, faceLabel (dartCode (face (dart i))) = faceLabel i := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem face_reach : ∀ i, (face ^ faceSteps i) (dart i) = dart (faceRep (faceLabel i)) := by decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem rotation_ok : isRotation G rotation := by
  intro d e
  let label (v : D) := vertexLabel (dartCode v)
  have he := sameCycle_iff rotation label (fun j ↦ dart (vertexRep j))
    (fun x ↦ by obtain ⟨i,rfl⟩ := dartEquiv.surjective x; simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using rotation_step i)
    (fun x ↦ by obtain ⟨i,rfl⟩ := dartEquiv.surjective x; exact ⟨_, by simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using rotation_reach i⟩) d e
  rw [he]
  have hlabel : ∀ x : D, label x = vertexCode x.fst := by
    intro x; obtain ⟨i,rfl⟩ := dartEquiv.surjective x
    have h : ∀ j, vertexLabel j = vertexCode (dart j).fst := by decide
    simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using h i
  rw [hlabel,hlabel]
  exact vertexEquiv.symm.injective.eq_iff

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem face_count : faces G rotation = 18 := by
  let label (d : D) := faceLabel (dartCode d)
  have hs : Function.Surjective label := by
    intro j; refine ⟨dart (faceRep j), ?_⟩
    have h : ∀ i, faceLabel (faceRep i) = i := by decide
    simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using h j
  have h := cycle_count_of_labels face label hs (sameCycle_iff face label (fun j ↦ dart (faceRep j))
    (fun x ↦ by obtain ⟨i,rfl⟩ := dartEquiv.surjective x; simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using face_step i)
    (fun x ↦ by obtain ⟨i,rfl⟩ := dartEquiv.surjective x; exact ⟨_, by simpa only [label, show ∀ j, dartEquiv j = dart j from fun _ ↦ rfl, dart_encode] using face_reach i⟩))
  exact h.trans (Nat.card_fin _)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem genus_at_most_two : genus 5 2 ≤ 2 := by
  have hv : Nat.card V = 10 := (Nat.card_congr vertexEquiv.symm).trans (Nat.card_fin _)
  have hd : Nat.card D = 60 := (Nat.card_congr dartEquiv.symm).trans (Nat.card_fin _)
  unfold genus orientableGenus
  rw [if_neg (show Nat.card D ≠ 0 by omega)]
  apply Nat.sInf_le
  exact ⟨rotation,rotation_ok,by rw [hv,hd,face_count]⟩

end JohnsonFive


/-! The neighborhood of each vertex is the triangular prism. -/
namespace JohnsonFive
open Equiv OMA.S_mo_106746 JohnsonCycleCounts JohnsonPrism
local instance : DecidableRel G.Adj := fun s t ↦
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card + 1 = 2))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def coordTab : Fin 60 → Fin 60 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 25, 28, 29, 30, 32, 33, 31, 34, 35, 36, 38, 39, 37, 40, 41, 42, 44, 46, 43, 45, 47, 48, 50, 52, 49, 51, 53, 54, 56, 58, 55, 57, 59]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def indexTab : Fin 60 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 3, 1, 2, 4, 5, 0, 3, 1, 2, 4, 5, 0, 3, 1, 2, 4, 5, 0, 3, 1, 4, 2, 5, 0, 3, 1, 4, 2, 5, 0, 3, 1, 4, 2, 5]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def revTab : Fin 60 → Fin 60 := ![6, 12, 18, 24, 30, 36, 0, 13, 19, 25, 42, 48, 1, 7, 20, 31, 43, 54, 2, 8, 14, 37, 49, 55, 3, 9, 32, 38, 44, 50, 4, 15, 26, 39, 45, 56, 5, 21, 27, 33, 51, 57, 10, 16, 28, 34, 52, 58, 11, 22, 29, 40, 46, 59, 17, 23, 35, 41, 47, 53]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def codeAt (v : Fin 10) (i : Fin 6) := coordTab (Fin.ofNat 60 (6*v.val+i.val))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def coord (v : Fin 10) (i : Fin 6) := dart (codeAt v i)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def index (d : D) := indexTab (dartCode d)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def tail (d : D) := vertexCode d.fst

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem coord_tail : ∀ v i, tail (coord v i) = v := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem coord_index : ∀ v i, index (coord v i) = i := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem coord_inverse (d : D) : coord (tail d) (index d) = d := by
  obtain ⟨j, rfl⟩ := dartEquiv.surjective d
  exact (by decide : ∀ j, coord (tail (dart j)) (index (dart j)) = dart j) j

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
def coordEquiv : (Fin 10 × Fin 6) ≃ D where
  toFun x := coord x.1 x.2
  invFun d := (tail d,index d)
  left_inv x := Prod.ext (coord_tail ..) (coord_index ..)
  right_inv := coord_inverse

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem coord_source (v : Fin 10) (i : Fin 6) : (coord v i).fst = vertex v := by
  apply vertexEquiv.symm.injective
  exact (coord_tail v i).trans (vertex_encode v).symm

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem prism_adj : ∀ v i j, G.Adj (coord v i).snd (coord v j).snd →
    ∃ a, j = side i a := by decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem euler_degree (d : D) : ∃ e : D, e.fst = d.fst ∧ e ≠ d := by
  obtain ⟨⟨v,i⟩,rfl⟩ := coordEquiv.surjective d
  refine ⟨coord v (i+1), (coord_source ..).trans (coord_source ..).symm, ?_⟩
  intro h
  have hi := congrArg index h
  change index (coord v (i+1)) = index (coord v i) at hi
  simp only [coord_index] at hi
  exact (by decide : ∀ i : Fin 6, i+1 ≠ i) i hi

/- An oriented triangle switches ground labels either at every corner or at none. -/
set_option maxRecDepth 120000 in
set_option maxHeartbeats 2000000 in
theorem corner_cyclic (d e t : D)
    (hd : d.snd = e.fst) (he : e.snd = t.fst) (ht : t.snd = d.fst) :
    crossing (index d.symm) (index e) = crossing (index e.symm) (index t) := by
  have table : ∀ v i j, ∀ k : Fin 6,
      let x := coord v i
      let y := coord (tail x.symm) j
      let z := coord (tail y.symm) k
      z.snd = x.fst → crossing (index x.symm) (index y) = crossing (index y.symm) (index z) := by decide
  have hde : tail d.symm = tail e := congrArg vertexCode hd
  have het : tail e.symm = tail t := congrArg vertexCode he
  have h := table (tail d) (index d) (index e) (index t)
  dsimp only at h
  rw [coord_inverse, hde, coord_inverse, het, coord_inverse] at h
  exact h ht

end JohnsonFive


/-! Counting the two matching corners at every vertex rules out a triangulation. -/
namespace JohnsonFive
open Equiv OMA.S_mo_106746 JohnsonCycleCounts JohnsonPrism

local instance : DecidableRel G.Adj := fun s t ↦
  inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card+1=2))

variable (r : Perm D) (hr : isRotation G r)

def along (r : Perm D) (v : Fin 10) (i : Fin 6) : Fin 6 := index (r (coord v i))

include hr in
theorem move_at (v : Fin 10) (i : Fin 6) :
    r (coord v i) = coord v (along r v i) := by
  have ht : tail (r (coord v i)) = v :=
    (congrArg vertexCode (rotate_tail hr (coord v i))).trans (coord_tail ..)
  exact (ht ▸ coord_inverse (r (coord v i))).symm

include hr in
theorem move_iter (v : Fin 10) (i : Fin 6) (n : ℕ) :
    (r^n) (coord v i) = coord v ((along r v)^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,Function.iterate_succ_apply',move_at r hr]

include hr in
theorem prism_total (tri : ∀ d, (r * reverseDart G) ((r * reverseDart G) ((r * reverseDart G) d)) = d) (v : Fin 10) :
    total (along r v) = 2 := by
  apply two_crossings
  · intro i j h
    have he := (move_at r hr v i).trans ((congrArg (coord v) h).trans (move_at r hr v j).symm)
    simpa only [coord_index] using congrArg index (r.injective he)
  · intro i
    let d := coord v i
    have hed : (r * reverseDart G) d.symm = r d := by change r d.symm.symm = r d; rw [d.symm_symm]
    have hw := (face_tail hr ((r * reverseDart G) ((r * reverseDart G) d.symm))).symm.trans
      (congrArg (fun t : D ↦ t.fst) (tri d.symm))
    rw [hed] at hw
    have hfirst := face_tail hr (r d)
    have hA := ((r * reverseDart G) (r d)).adj
    change G.Adj ((r * reverseDart G) (r d)).fst ((r * reverseDart G) (r d)).snd at hA
    rw [hfirst,hw] at hA
    have hm := move_at r hr v i
    change r d = coord v (along r v i) at hm
    rw [hm] at hA
    exact prism_adj v i _ hA.symm
  · intro j
    have hh : r.SameCycle (coord v 0) (coord v j) :=
      (hr _ _).mpr ((coord_source ..).trans (coord_source ..).symm)
    obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [move_iter r hr] at hn
    simpa only [coord_index] using congrArg index hn

def mark (r : Perm D) (d : D) : ℕ := crossing (index d.symm) (index (r d.symm))

include hr in
theorem mark_stable (tri : ∀ d, (r * reverseDart G) ((r * reverseDart G) ((r * reverseDart G) d)) = d) (d : D) :
    mark r d = mark r ((r * reverseDart G) d) := by
  exact corner_cyclic d ((r * reverseDart G) d) ((r * reverseDart G) ((r * reverseDart G) d)) (face_tail hr d).symm (face_tail hr ((r * reverseDart G) d)).symm
    ((face_tail hr ((r * reverseDart G) ((r * reverseDart G) d))).symm.trans (congrArg (fun x : D ↦ x.fst) (tri d)))


include hr in
theorem mark_count (tri : ∀ d, (r * reverseDart G) ((r * reverseDart G) ((r * reverseDart G) d)) = d) :
    Nat.card {d : D // mark r d = 1} = 20 := by
  classical
  let equiv := coordEquiv.trans (reverseDart G)
  have hm (v : Fin 10) (i : Fin 6) :
      mark r (equiv (v,i)) = crossing i (along r v i) := by
    change crossing (index (coord v i).symm.symm) (index (r (coord v i).symm.symm)) = _
    rw [SimpleGraph.Dart.symm_symm,coord_index]
    rfl
  calc
    _ = ∑ d : D, (if mark r d = 1 then 1 else 0) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ d : D, mark r d := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [mark,crossing]; split <;> decide
    _ = ∑ w : Fin 10 × Fin 6, crossing w.2 (along r w.1 w.2) :=
      Fintype.sum_equiv equiv.symm _ _ (fun d ↦ by
        obtain ⟨⟨v,i⟩,rfl⟩ := equiv.surjective d
        simpa using hm v i)
    _ = ∑ v : Fin 10, total (along r v) := Fintype.sum_prod_type ..
    _ = 20 := by simp [prism_total r hr tri]

include hr in
theorem no_triangulation : ¬∀ d, (r * reverseDart G) ((r * reverseDart G) ((r * reverseDart G) d)) = d := by
  intro tri
  have h := three_dvd_flags (r * reverseDart G) (fun d ↦ mark r d = 1)
    (fun d h ↦ (mark_stable r hr tri d) ▸ h) tri (face_ne hr)
  rw [mark_count r hr tri] at h
  omega

theorem genus_eq_two : genus 5 2 = 2 := by
  have hd : Nat.card D = 60 := (Nat.card_congr dartEquiv.symm).trans (Nat.card_fin _)
  have hv : Nat.card V = 10 := (Nat.card_congr vertexEquiv.symm).trans (Nat.card_fin _)
  let S := {g : ℕ | ∃ r : Perm D, isRotation G r ∧ 2 + Nat.card D / 2 = 2*g + Nat.card V + faces G r}
  have hm : 2 ∈ S := ⟨rotation,rotation_ok,by rw [hd,hv,face_count]⟩
  have hgen : genus 5 2 = sInf S := if_neg (by omega : Nat.card D ≠ 0)
  have hle := genus_at_most_two
  by_contra! hn
  have hlt : genus 5 2 < 2 := by omega
  obtain ⟨r,hr,h⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2,hm⟩)
  have he : 60 ≤ 3 * faces G r := by rw [hd,hv,← hgen] at h; omega
  apply no_triangulation r hr
  apply triangular_of_face_count _ (face_ne hr) (face_two_ne hr euler_degree)
  change Nat.card D ≤ 3 * faces G r
  rwa [hd]

end JohnsonFive

theorem OMA.solution : OMA.R_mo_106746_R1.H1 := JohnsonFive.genus_eq_two
