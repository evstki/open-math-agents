import Mathlib

/-! Replacing one generator of a free group by a commutator of two fresh
letters is injective. This is the terminal substitution used when truncating
the second group presentation of MathOverflow 379512. -/

namespace KuroshFresh
open FreeGroup

/-- Act by left translations separately on the two coordinates. -/
private def translations {K : Type*} [Group K] : (K × K) →* Equiv.Perm (K × K) where
  toFun g := (Equiv.mulLeft g.1).prodCongr (Equiv.mulLeft g.2)
  map_one' := by ext x <;> simp
  map_mul' a b := by ext x <;> simp [mul_assoc]

private theorem swap_comm {K : Type*} [Group K] (g : K) :
    translations (g,1) * Equiv.prodComm K K * (translations (g,1))⁻¹ *
        (Equiv.prodComm K K)⁻¹ = translations (g,g⁻¹) := by
  ext x <;> simp [translations, Equiv.Perm.mul_apply]
  rfl

/-- The designated letter is `none`. All letters indexed by α remain unchanged. -/
def insertCommutator (α : Type*) : FreeGroup (Option α) →* FreeGroup (α ⊕ Bool) :=
  lift fun
    | some i => of (Sum.inl i)
    | none =>
        let u : FreeGroup (α ⊕ Bool) := of (Sum.inr false)
        let v : FreeGroup (α ⊕ Bool) := of (Sum.inr true)
        u * v * u⁻¹ * v⁻¹

private def second (α : Type*) : FreeGroup (Option α) →* FreeGroup (Option α) :=
  lift fun | some _ => 1 | none => (of none)⁻¹

private def action (α : Type*) :
    FreeGroup (α ⊕ Bool) →* Equiv.Perm (FreeGroup (Option α) × FreeGroup (Option α)) :=
  lift fun
    | Sum.inl i => translations (of (some i),1)
    | Sum.inr false => translations (of none,1)
    | Sum.inr true => Equiv.prodComm _ _

private theorem decode (α : Type*) :
    (action α).comp (insertCommutator α) =
      translations.comp ((MonoidHom.id _).prod (second α)) := by
  apply FreeGroup.ext_hom
  intro x
  cases x with
  | none => simpa [insertCommutator, action, second] using swap_comm (of (none : Option α))
  | some i => simp [insertCommutator, action, second]

theorem insertCommutator_injective (α : Type*) : Function.Injective (insertCommutator α) := by
  intro x y h
  have h' := congrArg (action α) h
  change ((action α).comp (insertCommutator α)) x = ((action α).comp (insertCommutator α)) y at h'
  rw [decode] at h'
  have he := congrArg (fun f : Equiv.Perm (FreeGroup (Option α) × FreeGroup (Option α)) =>
    (f (1,1)).1) h'
  simpa [translations] using he

end KuroshFresh
#print axioms KuroshFresh.insertCommutator_injective

namespace KuroshH
open FreeGroup Filter
open scoped Filter

abbrev B := ℕ × Fin 3
abbrev Stage := FreeGroup (Option B)
abbrev Target := FreeGroup (B ⊕ Bool)

def comm {K : Type*} [Group K] (x y : K) := x * y * x⁻¹ * y⁻¹

def relH : Set (FreeGroup (ℕ ⊕ B)) :=
  Set.range fun n : ℕ =>
    comm (of (Sum.inl (n+1))) (of (Sum.inr (n,0))) *
    comm (of (Sum.inr (n,1))) (of (Sum.inr (n,2))) * (of (Sum.inl n))⁻¹

abbrev H := PresentedGroup relH
private def a (i : ℕ) : H := PresentedGroup.of (Sum.inl i)
private def b (i : ℕ) (j : Fin 3) : H := PresentedGroup.of (Sum.inr (i,j))

private theorem relation (i : ℕ) :
    comm (a (i+1)) (b i 0) * comm (b i 1) (b i 2) = a i := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relH) (Set.mem_range_self i)
  have push {K L : Type} [Group K] [Group L] (f : K →* L) (u v w z : K) :
      comm (f u) (f v) * comm (f w) (f z) = f (comm u v * comm w z) := by
    simp [comm]
  exact (push (PresentedGroup.mk relH) (of (Sum.inl (i+1))) (of (Sum.inr (i,0)))
    (of (Sum.inr (i,1))) (of (Sum.inr (i,2)))).trans h

private def chain (i : ℕ) : ℕ → Stage
  | 0 => of none
  | d+1 =>
      comm (chain (i+1) d) (of (some (i,0))) *
        comm (of (some (i,1))) (of (some (i,2)))

private def stageEval (N : ℕ) : Stage →* H :=
  lift fun | none => a N | some (i,j) => b i j

private theorem eval_chain (i d : ℕ) : stageEval (i+d) (chain i d) = a i := by
  induction d generalizing i with
  | zero => simp [chain, stageEval]
  | succ d ih =>
    have e : i + (d+1) = (i+1)+d := by omega
    simpa [chain, comm, e, ih, stageEval, FreeGroup.lift_apply_of] using
      (show stageEval ((i+1)+d) (chain (i+1) d) * b i 0 *
        (stageEval ((i+1)+d) (chain (i+1) d))⁻¹ * (b i 0)⁻¹ *
        comm (b i 1) (b i 2) = a i by rw [ih]; exact relation i)

private abbrev ins := KuroshFresh.insertCommutator B

private def cutA (N i : ℕ) : Target :=
  if i ≤ N then ins (chain i (N-i)) else 1

private def cutB (N i : ℕ) (j : Fin 3) : Target :=
  if i < N then of (Sum.inl (i,j)) else
    if i = N then if j = 1 then of (Sum.inr false) else if j = 2 then of (Sum.inr true) else 1
    else 1

private theorem cut_relation (N i : ℕ) :
    comm (cutA N (i+1)) (cutB N i 0) * comm (cutB N i 1) (cutB N i 2) = cutA N i := by
  rcases lt_trichotomy i N with h | rfl | h
  · have e : N-i = (N-(i+1))+1 := by omega
    simp [cutA, cutB, h, h.le, show i+1 ≤ N by omega, e, chain, comm,
      KuroshFresh.insertCommutator]
  · simp [cutA, cutB, chain, comm, KuroshFresh.insertCommutator]
  · simp [cutA, cutB, h.not_ge, h.ne', h.not_gt, show ¬i+1 ≤ N by omega, comm]

private def assign (N : ℕ) : ℕ ⊕ B → Target
  | .inl i => cutA N i
  | .inr (i,j) => cutB N i j

def cut (N : ℕ) : H →* Target :=
  PresentedGroup.toGroup (f := assign N) (by
    rintro _ ⟨i,rfl⟩
    simpa [comm, assign] using (mul_inv_eq_one.mpr (cut_relation N i)))

private theorem cut_generator (N : ℕ) (j : ℕ ⊕ B) :
    cut N (PresentedGroup.of j) = assign N j := PresentedGroup.toGroup.of _

private def approximable : Subgroup H where
  carrier := {g | ∀ᶠ N : ℕ in atTop, ∃ w : Stage, stageEval N w = g ∧ cut N g = ins w}
  one_mem' := .of_forall fun _ => ⟨1, map_one _, by simp⟩
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with N ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    exact ⟨u*v, by simp [hu,hv], by simp [eu,ev]⟩
  inv_mem' := by
    intro x hx
    filter_upwards [hx] with N ⟨u,hu,eu⟩
    exact ⟨u⁻¹,by simp [hu],by simp [eu]⟩

private theorem approx_generators (j : ℕ ⊕ B) : PresentedGroup.of j ∈ approximable := by
  cases j with
  | inl i =>
    apply Filter.eventually_atTop.mpr
    refine ⟨i, fun N h => ⟨chain i (N-i), ?_, ?_⟩⟩
    · have e := eval_chain i (N-i)
      simpa [Nat.add_sub_of_le h, a] using e
    · rw [cut_generator]; simp [assign,cutA,h]
  | inr v =>
    obtain ⟨i,j⟩ := v
    apply Filter.eventually_atTop.mpr
    refine ⟨i+1, fun N h => ⟨of (some (i,j)), ?_, ?_⟩⟩
    · simp [stageEval,b]
    · rw [cut_generator]; simp [assign,cutB,show i < N by omega,KuroshFresh.insertCommutator]

/-- Every nonidentity element of the second presentation has nonidentity
image under one of the explicitly constructed homomorphisms to a free group. -/
theorem eventually_detected (x : H) (hx : x ≠ 1) : ∀ᶠ N in atTop, cut N x ≠ 1 := by
  have h := PresentedGroup.generated_by relH approximable approx_generators x
  change ∀ᶠ N : ℕ in atTop, ∃ w : Stage, stageEval N w = x ∧ cut N x = ins w at h
  filter_upwards [h] with N ⟨w,hw,he⟩
  intro hc
  apply hx
  have h1 : w = 1 := KuroshFresh.insertCommutator_injective B (by simpa [← he] using hc)
  simp [← hw,h1]

theorem residually_free (x : H) (hx : x ≠ 1) : ∃ N, cut N x ≠ 1 :=
  (eventually_detected x hx).exists

/-- One truncation simultaneously detects any given finite set of nonidentity elements. -/
theorem fully_residually_free (s : Finset H) (hs : 1 ∉ s) :
    ∃ N, ∀ x ∈ s, cut N x ≠ 1 := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ x ∈ s, cut N x ≠ 1 :=
    (Filter.eventually_all_finset s).mpr fun x hx =>
      eventually_detected x (fun e => hs (e ▸ hx))
  exact h.exists

end KuroshH
#print axioms KuroshH.fully_residually_free
#print axioms KuroshH.residually_free

namespace KuroshComparison
open FreeGroup (of lift_apply_of)

def relG : Set (FreeGroup (ℕ ⊕ ℕ)) :=
  Set.range fun n : ℕ => KuroshH.comm (of (Sum.inl (n+1))) (of (Sum.inr n)) * (of (Sum.inl n))⁻¹

abbrev G := PresentedGroup relG

def a (n : ℕ) : G := PresentedGroup.of (.inl n)
def b (n : ℕ) : G := PresentedGroup.of (.inr n)

private theorem relation (i : ℕ) : KuroshH.comm (a (i+1)) (b i) = a i := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relG) (Set.mem_range_self i)
  have push {K L : Type} [Group K] [Group L] (f : K →* L) (u v : K) :
      KuroshH.comm (f u) (f v) = f (KuroshH.comm u v) := by simp [KuroshH.comm]
  exact (push (PresentedGroup.mk relG) (of (Sum.inl (i+1))) (of (Sum.inr i))).trans h

private abbrev cycle : Equiv.Perm (Fin 3) := finRotate 3
private abbrev flip : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def witness : ℕ ⊕ ℕ → Equiv.Perm (Fin 3)
  | .inl n => if n % 2 = 0 then cycle else cycle⁻¹
  | .inr _ => flip

private def toS3 : G →* Equiv.Perm (Fin 3) :=
  PresentedGroup.toGroup (f := witness) (by
    rintro _ ⟨i,rfl⟩
    by_cases h : i % 2 = 0
    · have h' : (i+1) % 2 ≠ 0 := by omega
      simp only [KuroshH.comm, map_mul, map_inv, lift_apply_of, witness, if_pos h, if_neg h']
      decide
    · have h' : (i+1) % 2 = 0 := by omega
      simp only [KuroshH.comm, map_mul, map_inv, lift_apply_of, witness, if_pos h', if_neg h]
      decide)

theorem first_nontrivial : a 0 ≠ 1 := by
  intro h
  have hh := congrArg toS3 h
  change toS3 (PresentedGroup.of (Sum.inl 0)) = toS3 1 at hh
  rw [map_one] at hh
  have hw : toS3 (PresentedGroup.of (Sum.inl 0)) = witness (Sum.inl 0) :=
    PresentedGroup.toGroup.of _
  rw [hw] at hh
  exact (by decide : cycle ≠ 1) hh

/-- The image of each distinguished generator lies in every lower central term. -/
theorem image_in_all_terms {K : Type*} [Group K] (f : G →* K) (d i : ℕ) :
    f (a i) ∈ (⊤ : Subgroup K).lowerCentralSeries d := by
  induction d generalizing i with
  | zero => exact Subgroup.mem_top _
  | succ d ih =>
    rw [← relation i, KuroshH.comm, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact Subgroup.commutator_mem_commutator (ih (i+1)) (Subgroup.mem_top _)

/-- Residual nilpotence of the one countable free target is sufficient, even for nonembedding. -/
theorem no_embedding_of_separation
    (sep : ∀ x : KuroshH.Target, (∀ d, x ∈ (⊤ : Subgroup KuroshH.Target).lowerCentralSeries d) → x = 1)
    (e : G →* KuroshH.H) : ¬ Function.Injective e := by
  intro hinj
  have he : e (a 0) ≠ 1 := fun h => first_nontrivial (hinj (h.trans (map_one e).symm))
  obtain ⟨N,hN⟩ := KuroshH.residually_free _ he
  let f := (KuroshH.cut N).comp e
  exact hN (sep _ (fun d => image_in_all_terms f d 0))

end KuroshComparison
#print axioms KuroshComparison.no_embedding_of_separation
