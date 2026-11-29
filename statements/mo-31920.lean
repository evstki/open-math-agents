import Mathlib

/-!
# A simple closed curve of constant geodesic curvature through a prescribed point

Source: https://mathoverflow.net/questions/31920/curves-of-constant-curvature-on-s2
Credit: @evstki

This is the yes/no assertion of Dmitri Panov's Question 1. Question 2, about two
curves at every prescribed curvature, has a counterexample in Theorem 1.3 of
Daniel Ketover, https://arxiv.org/abs/2611.16960. The area and topology
follow-ups in the original post do not prescribe a bound or a topological type.

We quantify over induced metrics of smooth embeddings of the sphere into
Euclidean spaces of arbitrary finite dimension. This covers every smooth
Riemannian metric by the smooth Nash isometric embedding theorem. A smooth map
on the round sphere extends to an ambient smooth map by radial extension near
the sphere and a cutoff supported away from the origin. Geodesic acceleration
in the induced metric is the tangential projection of the acceleration of a
unit-speed curve. Constancy of its norm is independent of orientation.
-/

namespace OMA.S_mo_31920

open scoped ContDiff InnerProductSpace
open Set

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def spherePts : Set (E 3) := {x | ‖x‖ = 1}

noncomputable def tangent (x : E 3) : Submodule ℝ (E 3) :=
  (ℝ ∙ x)ᗮ

/-- A smooth parametrization of an embedded sphere with the induced metric. -/
def sphereEmbedding {d : ℕ} (F : E 3 → E d) : Prop :=
  ContDiff ℝ ∞ F ∧ InjOn F spherePts ∧
    ∀ x ∈ spherePts, InjOn (fderiv ℝ F x) (tangent x : Set (E 3))

noncomputable def imageTangent {d : ℕ} (F : E 3 → E d) (x : E 3) :
    Submodule ℝ (E d) :=
  (tangent x).map (fderiv ℝ F x).toLinearMap

/-- Periodic unit-speed parametrization that is simple over one period. -/
def simpleClosedAtCurvature {d : ℕ} (F : E 3 → E d) (γ : ℝ → E 3) (k : ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ spherePts) ∧
    (∃ L : ℝ, 0 < L ∧ Function.Periodic γ L ∧ InjOn γ (Ico 0 L)) ∧
    ∀ t : ℝ, ‖deriv (F ∘ γ) t‖ = 1 ∧
      ‖(imageTangent F (γ t)).orthogonalProjectionOnto (deriv (deriv (F ∘ γ)) t)‖ = k

theorem main :
    ∀ (d : ℕ) (F : E 3 → E d), sphereEmbedding F →
      ∀ x ∈ spherePts, ∃ (γ : ℝ → E 3) (k : ℝ),
        γ 0 = x ∧ simpleClosedAtCurvature F γ k := by
  sorry

end OMA.S_mo_31920
