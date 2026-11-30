import Mathlib

/-! A local invariant of the Tutte zero curve for MathOverflow 222201.
For a finite matroid (in particular, a graphic matroid), restrict the rank-sum
polynomial to (x-1)(y-1)=1. The intersection multiplicity at (0,0) counts
ground elements. The auxiliary finite set E also permits arbitrary restrictions. -/
namespace TutteHyperbola
open Finset Polynomial
variable {α : Type*} (M : Matroid α)

noncomputable def rank (A : Finset α) : ℕ := (M.eRk (A : Set α)).toNat

private theorem rank_mono {A E : Finset α} (h : A ⊆ E) : rank M A ≤ rank M E := by
  exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h))
    (M.isRkFinite_of_finite E.finite_toSet).eRk_lt_top.ne

private theorem rank_le_card (A : Finset α) : rank M A ≤ A.card := by
  have h : M.eRk (A : Set α) ≤ (A.card : ENat) := by simpa using M.eRk_le_encard (A : Set α)
  simpa [rank] using ENat.toNat_le_toNat h (by simp)

variable (r : Finset α → ℕ)

noncomputable def tutte (E : Finset α) (x y : ℝ) : ℝ :=
  ∑ A ∈ E.powerset, (x-1)^(r E - r A) * (y-1)^(A.card-r A)

/-- Substitute y=X/(X-1) and multiply by (X-1)^|E| to clear denominators.
Every occurrence of y-1 thereby contributes the numerator 1. -/
noncomputable def restriction (E : Finset α) : ℝ[X] :=
  ∑ A ∈ E.powerset, (X-1)^(r E-r A) * (X-1)^(E.card-(A.card-r A))

theorem restriction_eval (E : Finset α) (x : ℝ) (hx : x ≠ 1) :
    (restriction r E).eval x = (x-1)^E.card * tutte r E x (x/(x-1)) := by
  classical
  unfold restriction tutte
  rw [Finset.mul_sum]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
  apply Finset.sum_congr rfl
  intro A hA
  have hb : A.card - r A ≤ E.card := (Nat.sub_le _ _).trans (Finset.card_le_card (Finset.mem_powerset.mp hA))
  have hne : x-1 ≠ 0 := sub_ne_zero.mpr hx
  have he : x/(x-1)-1 = (x-1)⁻¹ := by field_simp; ring
  rw [he, inv_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hb, pow_add]
  field_simp

theorem restriction_factor (hmono : Monotone r) (hcard : ∀ A, r A ≤ A.card) (E : Finset α) :
    restriction r E = (X-1)^(r E) * X^E.card := by
  classical
  unfold restriction
  calc
    _ = ∑ A ∈ E.powerset, (X-1)^(r E) * ((1:ℝ[X])^A.card * (X-1)^(E.card-A.card)) := by
      apply Finset.sum_congr rfl
      intro A hA
      have hsub := Finset.mem_powerset.mp hA
      have := Finset.card_le_card hsub
      have := hmono hsub
      have := hcard A
      simp only [one_pow, one_mul, ← pow_add]
      congr 1; omega
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
      ring_nf

theorem contact_order (hmono : Monotone r) (hcard : ∀ A, r A ≤ A.card) (E : Finset α) : (restriction r E).rootMultiplicity 0 = E.card := by
  rw [restriction_factor r hmono hcard]
  have hn : ((X : ℝ[X])-1)^(r E) ≠ 0 := by
    exact pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℝ))
  have h := rootMultiplicity_mul_X_sub_C_pow (a := (0:ℝ)) (n := E.card) hn
  simpa [rootMultiplicity_eq_zero (show ¬ IsRoot (((X : ℝ[X])-1)^(r E)) 0 by
    simp [Polynomial.IsRoot])] using h


theorem matroid_contact_order (E : Finset α) :
    (restriction (rank M) E).rootMultiplicity 0 = E.card :=
  contact_order _ (fun _ _ h => rank_mono M h) (rank_le_card M) _

open Classical in
/-- The graphic rank of an edge set is its maximum forest size. -/
noncomputable def forestRank {V : Type*} (A : Finset (Sym2 V)) : ℕ :=
  A.powerset.sup fun F => if (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then F.card else 0

private theorem forestRank_mono {V : Type*} : Monotone (forestRank (V := V)) := by
  intro A B h
  exact Finset.sup_mono (Finset.powerset_mono.mpr h)

private theorem forestRank_le {V : Type*} (A : Finset (Sym2 V)) : forestRank A ≤ A.card := by
  classical
  unfold forestRank
  apply Finset.sup_le
  intro F hF
  split_ifs
  · exact Finset.card_le_card (Finset.mem_powerset.mp hF)
  · exact Nat.zero_le _

/-- On the zero curve of the graph Tutte polynomial the contact with the
fixed hyperbola, counted with multiplicity, recovers the edge count. -/
theorem graph_contact_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (restriction forestRank G.edgeFinset).rootMultiplicity 0 = G.edgeFinset.card :=
  contact_order _ forestRank_mono forestRank_le _

end TutteHyperbola
#print axioms TutteHyperbola.graph_contact_order
#print axioms TutteHyperbola.matroid_contact_order
#print axioms TutteHyperbola.restriction_eval
#print axioms TutteHyperbola.restriction_factor
#print axioms TutteHyperbola.contact_order
