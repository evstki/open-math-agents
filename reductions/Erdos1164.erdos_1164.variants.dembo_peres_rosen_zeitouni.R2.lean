import FormalConjectures.ErdosProblems.«1164»
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2

open MeasureTheory Filter Erdos1164 Erdos1165
open scoped ProbabilityTheory Topology

/-- Spatial covering law. The walk covers the inner disc before leaving a much
larger disc. Its outer radius has logarithm asymptotic to a/2 times log² n. -/
def H1 : Prop :=
  ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X → ∀ a : ℝ, 0 < a →
    Tendsto (fun n : ℕ ↦ (ℙ {ω | ∃ m : ℕ, Covers X m ω (openDisc n) ∧
      ∀ k ≤ m, position X k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊}).toReal)
      atTop (𝓝 (Real.exp (-4 / a)))

/-- Diffusive scale of the maximum displacement. By the given deadline the walk
has exited the smaller outer disc and stayed inside the larger one with
probability tending to one. This estimate involves no covering event. -/
def H2 : Prop :=
  ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X → ∀ a t b : ℝ,
    0 < a → a < t → t < b →
    Tendsto (fun n : ℕ ↦ (ℙ {ω |
      (∀ k ≤ ⌊Real.exp (t * Real.log n ^ 2)⌋₊,
        position X k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊) ∨
      (∃ k ≤ ⌊Real.exp (t * Real.log n ^ 2)⌋₊,
        position X k ω ∉ openDisc ⌊Real.exp (b / 2 * Real.log n ^ 2)⌋₊)}).toReal)
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni := by
  intro hSpace hScale Ω _ _ X hX t ht
  let deadline (n : ℕ) := ⌊Real.exp (t * Real.log n ^ 2)⌋₊
  let inside (a : ℝ) (n k : ℕ) (ω : Ω) :=
    position X k ω ∈ openDisc ⌊Real.exp (a / 2 * Real.log n ^ 2)⌋₊
  let spatial (a : ℝ) (n : ℕ) : Set Ω :=
    {ω | ∃ m : ℕ, Covers X m ω (openDisc n) ∧ ∀ k ≤ m, inside a n k ω}
  let timed (n : ℕ) : Set Ω := {ω | Covers X (deadline n) ω (openDisc n)}
  let bad (a b : ℝ) (n : ℕ) : Set Ω :=
    {ω | (∀ k ≤ deadline n, inside a n k ω) ∨ (∃ k ≤ deadline n, ¬ inside b n k ω)}
  let F (s : ℝ) := Real.exp (-4 / s)
  change Tendsto (fun n ↦ (ℙ (timed n)).toReal) atTop (𝓝 (F t))
  have cont : ContinuousAt F t :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id ht.ne')
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp cont (ε / 4) (by linarith)
  let d := min (t / 2) (δ / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdt : d ≤ t / 2 := min_le_left _ _
  have hδd : d < δ := lt_of_le_of_lt (show d ≤ δ / 2 from min_le_right _ _) (by linarith)
  let a := t - d
  let b := t + d
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hFa := hclose (x := a) (by rw [Real.dist_eq, abs_lt]; dsimp [a]; constructor <;> linarith)
  have hFb := hclose (x := b) (by rw [Real.dist_eq, abs_lt]; dsimp [b]; constructor <;> linarith)
  have lo : Tendsto (fun n ↦ (ℙ (spatial a n)).toReal) atTop (𝓝 (F a)) := hSpace hX a ha
  have hi : Tendsto (fun n ↦ (ℙ (spatial b n)).toReal) atTop (𝓝 (F b)) :=
    hSpace hX b (lt_trans ht htb)
  have err : Tendsto (fun n ↦ (ℙ (bad a b n)).toReal) atTop (𝓝 0) := hScale hX a t b ha hat htb
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp lo (ε / 4) (by linarith)
  obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp hi (ε / 4) (by linarith)
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp err (ε / 4) (by linarith)
  refine ⟨max (max L U) B, fun n hn => ?_⟩
  have hl := hL n (by omega)
  have hu := hU n (by omega)
  have he := hB n (by omega)
  have inclLo : spatial a n ⊆ timed n ∪ bad a b n := by
    rintro ω ⟨m, hcov, hstay⟩
    by_cases hm : m ≤ deadline n
    · left
      intro x hx
      obtain ⟨k, hk, heq⟩ := hcov x hx
      exact ⟨k, hk.trans hm, heq⟩
    · exact Or.inr (Or.inl fun k hk => hstay k (hk.trans (by omega)))
  have inclHi : timed n ⊆ spatial b n ∪ bad a b n := by
    intro ω hcov
    by_cases hstay : ∀ k ≤ deadline n, inside b n k ω
    · exact Or.inl ⟨deadline n, hcov, hstay⟩
    · push_neg at hstay
      exact Or.inr (Or.inr hstay)
  have probBound {A C D : Set Ω} (h : A ⊆ C ∪ D) :
      (ℙ A).toReal ≤ (ℙ C).toReal + (ℙ D).toReal := by
    exact (measureReal_mono (μ := ℙ) h).trans (measureReal_union_le _ _)
  have hpLo := probBound inclLo
  have hpHi := probBound inclHi
  rw [Real.dist_eq, abs_lt] at hl hu he hFa hFb ⊢
  constructor <;> linarith

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R2
