import OMAReductions.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R3
import Mathlib

/-! Distribution of the completed planar excursions by a deterministic time. -/

/-
# Logarithmic barriers for a planar nearest-neighbor walk
The functions log(x²+y²+1) and log(x²+y²-1) give opposite inequalities
under one step of the walk. They bound annulus crossing probabilities.
-/
namespace LatticeAnnulus
noncomputable section

def energy (x y : ℝ) := x^2 + y^2

def avg (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1)) / 4

def lower (x y : ℝ) := Real.log (energy x y + 1)
def upper (x y : ℝ) := Real.log (energy x y - 1)

private lemma log4 (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    Real.log (A*B*C*D) = Real.log A + Real.log B + Real.log C + Real.log D := by
  rw [Real.log_mul (by positivity) hD.ne', Real.log_mul (by positivity) hC.ne', Real.log_mul hA.ne' hB.ne']

/-- The lower barrier is subharmonic even at the origin. -/
theorem lower_subharmonic (x y : ℝ) : lower x y ≤ avg lower x y := by
  let E := energy x y
  have hE : 0 ≤ E := by dsimp [E, energy]; positivity
  have positive (x y : ℝ) : 0 < energy x y + 1 := by unfold energy; positivity
  have prodBound : (E+1)^4 ≤ (energy (x+1) y + 1)*(energy (x-1) y + 1)*
      (energy x (y+1) + 1)*(energy x (y-1) + 1) := by
    have identity : (energy (x+1) y + 1)*(energy (x-1) y + 1)*
        (energy x (y+1) + 1)*(energy x (y-1) + 1) - (E+1)^4 =
        2*E^2 + 12*E + 15 + 16*(x*y)^2 := by dsimp [E, energy]; ring
    linarith [sq_nonneg E, sq_nonneg (x*y)]
  have h := Real.log_le_log (by positivity) prodBound
  rw [log4 _ _ _ _ (positive _ _) (positive _ _) (positive _ _) (positive _ _), Real.log_pow] at h
  unfold avg lower
  change Real.log (E+1) ≤ _
  push_cast at h
  linarith

private lemma positive_neighbor {x y : ℝ} (h : 4 < energy x y) :
    0 < energy (x+1) y - 1 ∧ 0 < energy (x-1) y - 1 ∧
    0 < energy x (y+1) - 1 ∧ 0 < energy x (y-1) - 1 := by
  unfold energy at *
  have h1 (u v : ℝ) (hu : 4 < u^2 + v^2) : 0 < u^2 + v^2 - 2*u := by
    by_cases hle : u ≤ 2
    · linarith
    · nlinarith [mul_pos (show 0 < u by linarith) (show 0 < u - 2 by linarith), sq_nonneg v]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h1 x y h, h1 (-x) y (by nlinarith),
    h1 y x (by nlinarith), h1 (-y) x (by nlinarith)]

/-- Outside radius two the upper barrier is superharmonic. -/
theorem upper_superharmonic {x y : ℝ} (hin : 4 < energy x y) : avg upper x y ≤ upper x y := by
  let E := energy x y
  have hE : 4 < E := hin
  obtain ⟨hA,hB,hC,hD⟩ := positive_neighbor hin
  have prodBound : (energy (x+1) y - 1)*(energy (x-1) y - 1)*
      (energy x (y+1) - 1)*(energy x (y-1) - 1) ≤ (E-1)^4 := by
    have identity : (E-1)^4 - (energy (x+1) y - 1)*(energy (x-1) y - 1)*
        (energy x (y+1) - 1)*(energy x (y-1) - 1) =
        2*(E-1)^2 - 1 + 4*(x^2-y^2)^2 := by dsimp [E, energy]; ring
    nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (E-4)]
  have h := Real.log_le_log (mul_pos (mul_pos (mul_pos hA hB) hC) hD) prodBound
  rw [log4 _ _ _ _ hA hB hC hD, Real.log_pow] at h
  unfold avg upper
  change _ ≤ Real.log (E-1)
  push_cast at h
  linarith

/-- Each neighbor of a point in the annulus lies in the annulus enlarged by one. -/
private lemma neighbor_range {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hlo : r^2 < energy x y) (hhi : energy x y < R^2) :
    ∀ d ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℝ × ℝ)),
      (r-1)^2 ≤ energy (x+d.1) (y+d.2) ∧ energy (x+d.1) (y+d.2) ≤ (R+1)^2 := by
  classical
  have shift (u v : ℝ) (s : ℝ) (hs : 0 ≤ s) (he : energy u v ≤ s^2) :
      energy (u+1) v ≤ (s+1)^2 ∧ energy (u-1) v ≤ (s+1)^2 := by
    unfold energy at *
    have hsq : u^2 ≤ s^2 := by linarith [sq_nonneg v]
    have habs : |u| ≤ s := (sq_le_sq₀ (abs_nonneg u) hs).mp (by simpa using hsq)
    rw [abs_le] at habs
    constructor <;> nlinarith
  have hR : 0 ≤ R := by linarith
  have hsmall : 0 ≤ r-1 := by linarith
  have hswap : ∀ u v, energy u v = energy v u := by intros; unfold energy; ring
  have lo (u v : ℝ) (hu : r^2 < energy u v) :
      (r-1)^2 ≤ energy (u+1) v ∧ (r-1)^2 ≤ energy (u-1) v := by
    constructor <;> by_contra! h
    · have h' := (shift (u+1) v _ hsmall h.le).2
      simp only [add_sub_cancel_right, sub_add_cancel] at h'
      linarith
    · have h' := (shift (u-1) v _ hsmall h.le).1
      simp only [sub_add_cancel] at h'
      linarith
  have hx := shift x y R hR hhi.le
  have hy := shift y x R hR (by rw [hswap y x]; exact hhi.le)
  have lx := lo x y hlo
  have ly := lo y x (by rwa [hswap y x])
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp only [add_zero, ← sub_eq_add_neg]
  · exact ⟨lx.1,hx.1⟩
  · exact ⟨lx.2,hx.2⟩
  · rw [hswap]; exact ⟨ly.1,hy.1⟩
  · rw [hswap]; exact ⟨ly.2,hy.2⟩

/-- Upper-exit probability by time m. Setting the unresolved payoff to one
also counts paths that have reached neither boundary at the deadline. -/
def cross (r R unresolved : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => if R^2 ≤ energy x y then 1 else if energy x y ≤ r^2 then 0 else unresolved
  | m+1, x, y => if R^2 ≤ energy x y then 1 else if energy x y ≤ r^2 then 0
      else avg (cross r R unresolved m) x y

private def band (f : ℝ → ℝ → ℝ) (x y : ℝ) (l u : ℝ) :=
  l + (u-l) * f x y

private lemma avg_band (f : ℝ → ℝ → ℝ) (x y l u : ℝ) :
    avg (fun a b => band f a b l u) x y = band (avg f) x y l u := by
  unfold avg band
  ring

private lemma avg_compare {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : ∀ d ∈ ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℝ × ℝ)),
      f (x+d.1) (y+d.2) ≤ g (x+d.1) (y+d.2)) : avg f x y ≤ avg g x y := by
  have h1 := h (1,0) (by simp)
  have h2 := h (-1,0) (by simp)
  have h3 := h (0,1) (by simp)
  have h4 := h (0,-1) (by simp)
  simp only [add_zero, ← sub_eq_add_neg] at h1 h2 h3 h4
  unfold avg
  linarith

/-- The lower logarithmic barrier bounds the probability of reaching the
outer boundary plus the probability of surviving to the deadline. -/
theorem lower_crossing_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    lower x y ≤ Real.log (r^2+1) +
      (Real.log ((R+1)^2+1) - Real.log (r^2+1)) * cross r R 1 m x y := by
  let l := Real.log (r^2+1)
  let u := Real.log ((R+1)^2+1)
  change lower x y ≤ band (cross r R 1 m) x y l u
  induction m generalizing x y with
  | zero =>
    have h1 : lower x y ≤ u := Real.log_le_log (by unfold energy; positivity) (by dsimp [energy] at *; linarith)
    by_cases hR : R^2 ≤ energy x y
    · simpa [band, cross, hR] using h1
    by_cases h0 : energy x y ≤ r^2
    · have hl : lower x y ≤ l := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR, h0] using hl
    · simpa [band, cross, hR, h0] using h1
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : lower x y ≤ u := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR] using hu
    by_cases h0 : energy x y ≤ r^2
    · have hl : lower x y ≤ l := Real.log_le_log (by unfold energy; positivity) (by linarith)
      simpa [band, cross, hR, h0] using hl
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg lower x y ≤ avg (fun a b => band (cross r R 1 m) a b l u) x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    rw [avg_band] at hh
    simpa [band, cross, hR, h0] using (lower_subharmonic x y).trans hh

/-- The upper logarithmic barrier bounds the probability of reaching the
outer boundary first by any fixed deadline. -/
theorem upper_crossing_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    Real.log ((r-1)^2-1) +
      (Real.log (R^2-1) - Real.log ((r-1)^2-1)) * cross r R 0 m x y ≤ upper x y := by
  let l := Real.log ((r-1)^2-1)
  let u := Real.log (R^2-1)
  have pos : 0 < (r-1)^2-1 := by nlinarith [sq_nonneg (r-2)]
  have posR : 0 < R^2-1 := by nlinarith [sq_nonneg (R-2)]
  change band (cross r R 0 m) x y l u ≤ upper x y
  induction m generalizing x y with
  | zero =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : u ≤ upper x y := Real.log_le_log posR (by linarith)
      simpa [band, cross, hR] using hu
    · have hl : l ≤ upper x y := Real.log_le_log pos (by linarith)
      simpa [band, cross, hR] using hl
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · have hu : u ≤ upper x y := Real.log_le_log posR (by linarith)
      simpa [band, cross, hR] using hu
    by_cases h0 : energy x y ≤ r^2
    · have hl : l ≤ upper x y := Real.log_le_log pos (by linarith)
      simpa [band, cross, hR, h0] using hl
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg (fun a b => band (cross r R 0 m) a b l u) x y ≤ avg upper x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    rw [avg_band] at hh
    have hs := upper_superharmonic (x := x) (y := y) (by nlinarith [sq_nonneg (r-2)])
    simpa [band, cross, hR, h0] using hh.trans hs
private lemma cross_range (r R v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (m : ℕ) (x y : ℝ) :
    0 ≤ cross r R v m x y ∧ cross r R v m x y ≤ 1 := by
  induction m generalizing x y with
  | zero => simp only [cross]; split <;> (try split) <;> first | exact hv | norm_num
  | succ m ih =>
    simp only [cross]
    split
    · norm_num
    split
    · norm_num
    unfold avg
    constructor <;> linarith [(ih (x+1) y).1, (ih (x-1) y).1, (ih x (y+1)).1,
      (ih x (y-1)).1, (ih (x+1) y).2, (ih (x-1) y).2, (ih x (y+1)).2, (ih x (y-1)).2]

/-- The probability of observing neither boundary through m steps is bounded
by the available squared radius divided by the deadline. -/
theorem unresolved_bound {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) (m : ℕ) :
    m * (cross r R 1 m x y - cross r R 0 m x y) ≤ (R+1)^2 - energy x y := by
  induction m generalizing x y with
  | zero => simp; linarith
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR, hX]
    by_cases h0 : energy x y ≤ r^2
    · simp [cross, hR, h0, hX]
    have range := neighbor_range hr hrR (lt_of_not_ge h0) (lt_of_not_ge hR)
    have hh : avg (fun a b => m * (cross r R 1 m a b - cross r R 0 m a b)) x y ≤
        avg (fun a b => (R+1)^2 - energy a b) x y :=
      avg_compare (fun d hd => ih (range d hd).1 (range d hd).2)
    have h1 := (cross_range r R 1 (by norm_num) (m+1) x y).2
    have h2 := (cross_range r R 0 (by norm_num) (m+1) x y).1
    have drift : avg energy x y = energy x y + 1 := by unfold avg energy; ring
    simp only [cross, if_neg hR, if_neg h0, Nat.cast_succ] at h1 h2 ⊢
    unfold avg at hh h1 h2 drift ⊢
    nlinarith

private lemma cross_mono (r R x y : ℝ) : Monotone (fun m => cross r R 0 m x y) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m generalizing x y with
  | zero =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR]
    · simpa [cross, hR] using (cross_range r R 0 (by norm_num) 1 x y).1
  | succ m ih =>
    by_cases hR : R^2 ≤ energy x y
    · simp [cross, hR]
    by_cases h0 : energy x y ≤ r^2
    · simp [cross, hR, h0]
    · simp only [cross, if_neg hR, if_neg h0]
      exact avg_compare (fun _ _ => ih _ _)

/-- Limit of the increasing finite-horizon outer-first probabilities. -/
def outerFirst (r R x y : ℝ) := ⨆ m : ℕ, cross r R 0 m x y

private lemma cross_limit (r R x y : ℝ) : Filter.Tendsto (fun m => cross r R 0 m x y)
    Filter.atTop (nhds (outerFirst r R x y)) := by
  apply tendsto_atTop_ciSup (cross_mono r R x y)
  exact ⟨1, by rintro _ ⟨m,rfl⟩; exact (cross_range _ _ _ (by norm_num) m x y).2⟩


/-- Explicit two-sided bounds on the probability of reaching radius R before
returning to the closed radius-r disc. The unit margins account for overshoot. -/
theorem annulus_hitting_bounds {r R x y : ℝ} (hr : 2 < r) (hrR : r < R)
    (hx : (r-1)^2 ≤ energy x y) (hX : energy x y ≤ (R+1)^2) :
    (lower x y - Real.log (r^2+1)) / (Real.log ((R+1)^2+1) - Real.log (r^2+1)) ≤
      outerFirst r R x y ∧
    outerFirst r R x y ≤ (upper x y - Real.log ((r-1)^2-1)) /
      (Real.log (R^2-1) - Real.log ((r-1)^2-1)) := by
  let l := Real.log (r^2+1)
  let u := Real.log ((R+1)^2+1)
  let l' := Real.log ((r-1)^2-1)
  let u' := Real.log (R^2-1)
  have hgap : 0 < u-l := sub_pos.mpr (Real.log_lt_log (by positivity)
    (by nlinarith [mul_pos (show 0 < R+1-r by linarith) (show 0 < R+1+r by linarith)]))
  have hgap' : 0 < u'-l' := sub_pos.mpr (Real.log_lt_log (by nlinarith [sq_nonneg (r-2)])
    (by nlinarith [mul_pos (show 0 < R-(r-1) by linarith) (show 0 < R+(r-1) by linarith)]))
  have hc := cross_limit r R x y
  constructor
  · apply (div_le_iff₀ hgap).mpr
    have hl : lower x y ≤ l + (u-l) * outerFirst r R x y := by
      have hlim := hc.add (tendsto_const_div_atTop_nhds_zero_nat ((R+1)^2 - energy x y))
      rw [add_zero] at hlim
      apply le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim))
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have he := unresolved_bound hr hrR hx hX m
      have hs : cross r R 1 m x y - cross r R 0 m x y ≤ ((R+1)^2 - energy x y)/m :=
        (le_div_iff₀ hm').mpr (by simpa [mul_comm] using he)
      exact (lower_crossing_bound hr hrR hx hX m).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hgap.le) l)
    linarith
  · apply (le_div_iff₀ hgap').mpr
    have hu : l' + (u'-l') * outerFirst r R x y ≤ upper x y := by
      apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (tendsto_const_nhds.mul hc))
        tendsto_const_nhds
      exact upper_crossing_bound hr hrR hx hX
    linarith
open MeasureTheory Erdos1164 Erdos1165
open scoped ENNReal

private abbrev Site := ℤ × ℤ
private abbrev stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = steps := by simp [moves, steps]
private lemma count_moves : Measure.count steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have hc : moves.card = 4 := by decide
  simp [hc]
private instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [count_moves]; norm_num)
    (by rw [count_moves]; norm_num)

private lemma stepLaw_eq : stepLaw = (4 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (1,0) + Measure.dirac (-1,0) + Measure.dirac (0,1) + Measure.dirac (0,-1)) := by
  unfold stepLaw ProbabilityTheory.cond
  rw [count_moves]
  congr 1
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : z ∈ steps
  · have he : {z} ∩ steps = {z} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [he, Measure.count_singleton]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [Measure.add_apply, Measure.dirac_apply_of_mem, Measure.dirac_apply']
  · have he : {z} ∩ steps = ∅ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)
    rw [he, measure_empty]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp [Measure.add_apply, Measure.dirac_apply', eq_comm, h.1, h.2.1, h.2.2.1, h.2.2.2]

private abbrev paths (m : ℕ) := Fin m → Site
private abbrev pathsLaw (m : ℕ) : Measure (paths m) := Measure.pi fun _ => stepLaw

private lemma step_prod (m : ℕ) (s : Set (Site × paths m)) (hs : MeasurableSet s) :
    ((stepLaw.prod (pathsLaw m)) s).toReal =
    (((pathsLaw m) (Prod.mk (1,0) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (-1,0) ⁻¹' s)).toReal +
     ((pathsLaw m) (Prod.mk (0,1) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (0,-1) ⁻¹' s)).toReal) / 4 := by
  conv_lhs => rw [stepLaw_eq, Measure.prod_smul_left]
  simp only [Measure.add_prod, Measure.dirac_prod, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply measurable_prodMk_left hs, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp [ENNReal.toReal_add, measure_ne_top]
  ring


private def latticeEnergy (z : Site) := energy z.1 z.2

private lemma latticeEnergy_eq (z : Site) : latticeEnergy z = energy z.1 z.2 := rfl

private def hit (r R : ℝ) : (m : ℕ) → Site → Set (paths m)
  | 0, z => {_w | R^2 ≤ latticeEnergy z}
  | m+1, z => {w | R^2 ≤ latticeEnergy z ∨
      (r^2 < latticeEnergy z ∧ (fun i => w i.succ) ∈ hit r R m (z + w 0))}

private lemma hit_mass (r R : ℝ) (m : ℕ) (z : Site) :
    ((pathsLaw m) (hit r R m z)).toReal = cross r R 0 m z.1 z.2 := by
  classical
  induction m generalizing z with
  | zero =>
    by_cases ho : R^2 ≤ latticeEnergy z <;> by_cases hi : latticeEnergy z ≤ r^2 <;>
      simp [hit, cross, ← latticeEnergy_eq z, ho, hi]
  | succ m ih =>
    by_cases ho : R^2 ≤ latticeEnergy z
    · simp [hit, cross, ← latticeEnergy_eq z, ho]
    by_cases hi : latticeEnergy z ≤ r^2
    · simp [hit, cross, ← latticeEnergy_eq z, ho, hi, not_lt_of_ge hi]
    let s : Set (Site × paths m) := {p | p.2 ∈ hit r R m (z+p.1)}
    have hs : MeasurableSet s := (Set.to_countable s).measurableSet
    have pre : hit r R (m+1) z = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Site) 0) ⁻¹' s := by
      ext w
      simp [hit, ho, lt_of_not_ge hi, s, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rfl
    rw [pre, (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => stepLaw) 0).measure_preimage hs.nullMeasurableSet, step_prod m s hs]
    change (((pathsLaw m) (hit r R m (z+(1,0)))).toReal + ((pathsLaw m) (hit r R m (z+(-1,0)))).toReal +
        ((pathsLaw m) (hit r R m (z+(0,1)))).toReal + ((pathsLaw m) (hit r R m (z+(0,-1)))).toReal) / 4 = _
    simp [ih, cross, ← latticeEnergy_eq z, ho, hi, avg, sub_eq_add_neg]

private abbrev coord (k : ℕ) (w : ℕ → Site) := w k
private abbrev μ := Measure.infinitePi (fun _ : ℕ => stepLaw)

private def hitBy (r R : ℝ) (z : Site) (m : ℕ) : Set (ℕ → Site) :=
  {w | ∃ k ≤ m, R^2 ≤ latticeEnergy (z + position coord k w) ∧
       ∀ j < k, r^2 < latticeEnergy (z + position coord j w)}

private lemma hit_pre (r R : ℝ) (m : ℕ) (z : Site) :
    hitBy r R z m = (fun (w : ℕ → Site) (i : Fin m) => w i) ⁻¹' hit r R m z := by
  induction m generalizing z with
  | zero =>
    ext w
    simp [hitBy, hit, position_zero]
  | succ m ih =>
    ext w
    let tail := fun k : ℕ => w (k+1)
    have shift (k : ℕ) : z + position coord (k+1) w = z + w 0 + position coord k tail := by
      simp only [position, coord, tail, Finset.sum_range_succ' w k]
      abel
    have ht := Set.ext_iff.mp (ih (z+w 0)) tail
    change (_ ↔ (fun i : Fin m => tail i) ∈ hit r R m (z+w 0)) at ht
    change _ ↔ R^2 ≤ latticeEnergy z ∨ (r^2 < latticeEnergy z ∧
      (fun i : Fin m => tail i) ∈ hit r R m (z+w 0))
    rw [← ht]
    constructor
    · rintro ⟨(_|k), hk, ho, hi⟩
      · exact Or.inl (by simpa [position_zero] using ho)
      · right
        refine ⟨by simpa [position_zero] using hi 0 (by omega), k, by omega, ?_, ?_⟩
        · simpa only [shift] using ho
        · intro j hj
          rw [← shift]
          exact hi _ (by omega)
    · rintro (ho | ⟨hi,k,hk,ho,hprior⟩)
      · exact ⟨0, by omega, by simpa [position_zero] using ho, by omega⟩
      · refine ⟨k+1, by omega, by rw [shift]; exact ho, ?_⟩
        rintro (_|j) hj
        · simpa [position_zero] using hi
        · rw [shift]; exact hprior _ (by omega)

private lemma finite_outer_law (r R : ℝ) (z : Site) (m : ℕ) :
    μ.real (hitBy r R z m) = cross r R 0 m z.1 z.2 := by
  have hm : μ.map (fun (w : ℕ → Site) (i : Fin m) => w i) = pathsLaw m :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [measureReal_def, hit_pre, ← Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet, hm]
  exact hit_mass r R m z

/-- The recurrence limit is the probability of hitting the outer radius before
the closed inner disc on the canonical iid increment space. -/
theorem canonical_outer_law (r R : ℝ) (z : ℤ × ℤ) :
    ((Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps))
      {w | ∃ k : ℕ, R^2 ≤ energy (z + position coord k w).1 (z + position coord k w).2 ∧
       ∀ j < k, r^2 < energy (z + position coord j w).1 (z + position coord j w).2}).toReal =
      outerFirst r R z.1 z.2 := by
  have mono : Monotone (hitBy r R z) := by
    intro m n h w
    rintro ⟨k,hk,ho,hi⟩
    exact ⟨k,hk.trans h,ho,hi⟩
  have hm := ENNReal.tendsto_toReal (measure_ne_top μ (⋃ m, hitBy r R z m)) |>.comp
    (tendsto_measure_iUnion_atTop (μ := μ) mono)
  have hc := cross_limit r R z.1 z.2
  have eq := tendsto_nhds_unique (hm.congr (fun m => finite_outer_law r R z m)) hc
  convert eq using 3
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hitBy]
  change (∃ k, _ ∧ _) ↔ (∃ m k, k ≤ m ∧ _ ∧ _)
  constructor
  · rintro ⟨k,ho,hi⟩
    exact ⟨k,k,le_rfl,ho,hi⟩
  · rintro ⟨_,k,_,ho,hi⟩
    exact ⟨k,ho,hi⟩
end
end LatticeAnnulus

/- The escape probability for one excursion at the planar cover-time scales. -/
namespace AnnulusScale
open Filter
open scoped Topology
noncomputable section

def L (n : ℕ) := Real.log n
def quota (n : ℕ) := L n ^ 2 / Real.log (L n)
def launch (n : ℕ) := n * L n ^ 3
def far (a : ℝ) (n : ℕ) := Real.exp (a / 2 * L n ^ 2)
def radius (a : ℝ) (n : ℕ) : ℝ := ⌊far a n⌋₊

private lemma L_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma logL_top : Tendsto (fun n => Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp L_top
private lemma far_top {a : ℝ} (ha : 0 < a) : Tendsto (far a) atTop atTop := by
  exact Real.tendsto_exp_atTop.comp ((L_top.atTop_mul_atTop₀ L_top).const_mul_atTop (show 0 < a/2 by positivity)) |>.congr
    (fun n => by simp [far, pow_two])

private lemma far_sq (a : ℝ) (n : ℕ) : far a n ^ 2 = Real.exp (a * L n ^ 2) := by
  rw [far, pow_two, ← Real.exp_add]
  congr 1
  ring

private lemma scaled_log_ratio {a cA cB cC : ℝ} (ha : 0 < a) (hA : 0 < cA) (hB : 0 < cB)
    (hC : 0 < cC) (A B C : ℕ → ℝ)
    (aLim : Tendsto (fun n => A n / launch n ^ 2) atTop (𝓝 cA))
    (bLim : Tendsto (fun n => B n / (n : ℝ)^2) atTop (𝓝 cB))
    (cLim : Tendsto (fun n => C n / far a n ^ 2) atTop (𝓝 cC)) :
    Tendsto (fun n => quota n * ((Real.log (A n) - Real.log (B n)) /
      (Real.log (C n) - Real.log (B n)))) atTop (𝓝 (6/a)) := by
  let α := fun n => Real.log (A n / launch n ^ 2)
  let β := fun n : ℕ => Real.log (B n / (n : ℝ)^2)
  let γ := fun n => Real.log (C n / far a n ^ 2)
  have hα : Tendsto α atTop (𝓝 (Real.log cA)) := aLim.log hA.ne'
  have hβ : Tendsto β atTop (𝓝 (Real.log cB)) := bLim.log hB.ne'
  have hγ : Tendsto γ atTop (𝓝 (Real.log cC)) := cLim.log hC.ne'
  have hL2 : Tendsto (fun n => L n^2) atTop atTop := by simpa [pow_two] using L_top.atTop_mul_atTop₀ L_top
  have num : Tendsto (fun n => 6 + (α n - β n) / Real.log (L n)) atTop (𝓝 6) := by
    simpa using (tendsto_const_nhds (x := (6:ℝ))).add ((hα.sub hβ).div_atTop logL_top)
  have den : Tendsto (fun n => a - 2 / L n + (γ n - β n) / L n^2) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop L_top)).add
      ((hγ.sub hβ).div_atTop hL2)
  apply (num.div den ha.ne').congr'
  filter_upwards [aLim.eventually (lt_mem_nhds hA), bLim.eventually (lt_mem_nhds hB),
    cLim.eventually (lt_mem_nhds hC), L_top.eventually_gt_atTop 1, eventually_ge_atTop 1] with n h1 h2 h3 hL hn
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lpos : 0 < L n := by linarith
  have lp : 0 < launch n := by unfold launch; positivity
  have fp : 0 < far a n := Real.exp_pos _
  have h1' : A n ≠ 0 := (div_pos_iff.mp h1).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have h2' : B n ≠ 0 := (div_pos_iff.mp h2).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have h3' : C n ≠ 0 := (div_pos_iff.mp h3).elim (fun h => h.1.ne') (fun h => False.elim (not_lt_of_ge (sq_nonneg _) h.2))
  have loglp := (Real.log_pos hL).ne'
  have logA : Real.log (A n) = α n + 2*L n + 6*Real.log (L n) := by
    dsimp [α]
    rw [Real.log_div h1' (by positivity), Real.log_pow, launch, Real.log_mul npos.ne' (pow_ne_zero _ lpos.ne'),
      Real.log_pow]
    unfold L; ring
  have logB : Real.log (B n) = β n + 2*L n := by
    dsimp [β]
    rw [Real.log_div h2' (by positivity), Real.log_pow]
    unfold L; ring
  have logC : Real.log (C n) = γ n + a*L n^2 := by
    dsimp [γ]
    rw [Real.log_div h3' (by positivity), far_sq, Real.log_exp]
    ring
  simp only [Pi.div_apply]
  rw [logA, logB, logC]
  unfold quota
  have hden : a - 2/L n + (γ n - β n)/L n^2 =
      ((γ n + a*L n^2) - (β n + 2*L n))/L n^2 := by field_simp; ring
  rw [hden]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [lpos.ne', loglp]; ring

private lemma launch_top : Tendsto launch atTop atTop := by
  unfold launch
  simpa only [pow_succ, pow_zero, one_mul] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀ ((L_top.atTop_mul_atTop₀ L_top).atTop_mul_atTop₀ L_top)

private lemma shifted_square {f g : ℕ → ℝ} {c : ℝ} (hf : Tendsto (fun n => f n / g n) atTop (𝓝 c))
    (hg : Tendsto g atTop atTop) (s d : ℝ) :
    Tendsto (fun n => ((f n+s)^2+d)/g n^2) atTop (𝓝 (c^2)) := by
  have hg2 : Tendsto (fun n => g n^2) atTop atTop := by simpa [pow_two] using hg.atTop_mul_atTop₀ hg
  have h := ((hf.add ((tendsto_const_nhds (x := s)).div_atTop hg)).pow 2).add
    ((tendsto_const_nhds (x := d)).div_atTop hg2)
  simp only [add_zero] at h
  apply h.congr
  intro n
  simp only [add_div]
  ring

private lemma inner_norm (s d : ℝ) : Tendsto (fun n : ℕ => ((2*n+s)^2+d)/(n:ℝ)^2) atTop (𝓝 4) := by
  have h : Tendsto (fun n : ℕ => (2*(n:ℝ))/n) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  convert shifted_square h tendsto_natCast_atTop_atTop s d using 2; norm_num

private lemma outer_norm {a : ℝ} (ha : 0 < a) (s d : ℝ) :
    Tendsto (fun n => ((radius a n + s)^2+d)/far a n^2) atTop (𝓝 1) := by
  have h := tendsto_nat_floor_div_atTop.comp (far_top ha)
  simpa using shifted_square (f := radius a) (g := far a) h (far_top ha) s d

private lemma shell_energy_norm {E : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, launch n ^ 2 ≤ E n ∧ E n ≤ (launch n + 1)^2) (d : ℝ) :
    Tendsto (fun n => (E n + d) / launch n^2) atTop (𝓝 1) := by
  have self : Tendsto (fun n => launch n / launch n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [launch_top.eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have h1 := shifted_square self launch_top 0 d
  have h2 := shifted_square self launch_top 1 d
  simp only [add_zero, one_pow] at h1 h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [h] with n hn
    gcongr; exact hn.1
  · filter_upwards [h] with n hn
    gcongr; exact hn.2

/-- The three excursion radii are eventually strictly separated, even after
rounding and a unit overshoot at the launch shell. -/
theorem nested_radii {a : ℝ} (ha : 0 < a) : ∀ᶠ (n : ℕ) in atTop,
    2 < 2*(n:ℝ) ∧ 2*(n:ℝ) < launch n ∧ launch n+1 < radius a n ∧ 0 ≤ quota n := by
  filter_upwards [L_top.eventually_ge_atTop (10/a), L_top.eventually_ge_atTop 2,
    eventually_ge_atTop 3] with n hL h2 hn3
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0:ℝ) < n := by linarith
  have hpow : (n:ℝ)^5 ≤ far a n := by
    rw [show (n:ℝ)^5 = Real.exp (5*L n) by
      simpa [Real.log_pow, L] using (Real.exp_log (pow_pos hnpos 5)).symm]
    apply Real.exp_le_exp.mpr
    have hh := (div_le_iff₀ ha).mp hL
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ L n by linarith)]
  have hrad : (n:ℝ)^5 ≤ radius a n := by
    have hh : n^5 ≤ ⌊far a n⌋₊ := Nat.le_floor (by exact_mod_cast hpow)
    unfold radius
    exact_mod_cast hh
  have hlaunch : 2*(n:ℝ) < launch n := by
    unfold launch
    have hcube : 2 < L n^3 := by nlinarith [mul_nonneg (show 0 ≤ L n-2 by linarith) (sq_nonneg (L n)), sq_nonneg (L n-2)]
    nlinarith [mul_pos hnpos (sub_pos.mpr hcube)]
  have hsmall : launch n ≤ (n:ℝ)^4 := by
    calc
      launch n ≤ (n:ℝ) * n^3 := by unfold launch; gcongr; exact Real.log_le_self hnpos.le
      _ = (n:ℝ)^4 := by ring
  have h4 : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by linarith)
  have hbig : (n:ℝ)^4 + 1 < (n:ℝ)^5 := by
    rw [pow_succ _ 4]
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (n:ℝ)^4 by positivity)]
  exact ⟨by linarith, hlaunch, by linarith, div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))⟩

/-- At the radii used in the planar cover-time theorem, the escape probability
per excursion is asymptotic to (6/a) log log n / (log n)², uniformly in the
sense that the starting site may be any sequence in the unit boundary shell. -/
theorem one_excursion {a : ℝ} (ha : 0 < a) (x y : ℕ → ℝ)
    (shell : ∀ᶠ n in atTop, launch n^2 ≤ LatticeAnnulus.energy (x n) (y n) ∧
      LatticeAnnulus.energy (x n) (y n) ≤ (launch n+1)^2) :
    Tendsto (fun n : ℕ => quota n * LatticeAnnulus.outerFirst (2*n) (radius a n) (x n) (y n))
      atTop (𝓝 (6/a)) := by
  let E := fun n => LatticeAnnulus.energy (x n) (y n)
  have lower := scaled_log_ratio ha (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1) (fun n => E n + 1) (fun n : ℕ => (2*(n:ℝ))^2+1)
      (fun n => (radius a n+1)^2+1) (shell_energy_norm shell 1)
      (by simpa using inner_norm 0 1) (outer_norm ha 1 1)
  have upper := scaled_log_ratio ha (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1) (fun n => E n - 1) (fun n : ℕ => (2*(n:ℝ)-1)^2-1)
      (fun n => (radius a n)^2-1) (by simpa [sub_eq_add_neg] using shell_energy_norm shell (-1))
      (by simpa [sub_eq_add_neg] using inner_norm (-1) (-1))
      (by simpa [sub_eq_add_neg] using outer_norm ha 0 (-1))
  have bounds : ∀ᶠ (n : ℕ) in atTop, 2 < 2*(n:ℝ) ∧ 2*(n:ℝ) < radius a n ∧
      (2*(n:ℝ)-1)^2 ≤ E n ∧ E n ≤ (radius a n+1)^2 ∧ 0 ≤ quota n := by
    filter_upwards [shell, nested_radii ha] with n hn ⟨hr,hs,hR,hq⟩
    exact ⟨hr,by linarith,
      le_trans (by apply pow_le_pow_left₀ (by linarith) (by linarith)) hn.1,
      hn.2.trans (by apply pow_le_pow_left₀ (by linarith) (by linarith)), hq⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [bounds] with n ⟨hr,hR,hx,hX,hq⟩
    exact mul_le_mul_of_nonneg_left (LatticeAnnulus.annulus_hitting_bounds hr hR hx hX).1 hq
  · filter_upwards [bounds] with n ⟨hr,hR,hx,hX,hq⟩
    exact mul_le_mul_of_nonneg_left (LatticeAnnulus.annulus_hitting_bounds hr hR hx hX).2 hq

/-- The same one-excursion estimate expressed directly as a probability on
the canonical planar walk, including the floored outer radius. -/
theorem escape_probability {a : ℝ} (ha : 0 < a) (z : ℕ → ℤ × ℤ)
    (shell : ∀ᶠ n in atTop, launch n^2 ≤ LatticeAnnulus.energy (z n).1 (z n).2 ∧
      LatticeAnnulus.energy (z n).1 (z n).2 ≤ (launch n+1)^2) :
    let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ =>
      ProbabilityTheory.cond MeasureTheory.Measure.count Erdos1165.steps)
    let S := Erdos1165.position (fun k (w : ℕ → ℤ × ℤ) => w k)
    Tendsto (fun n : ℕ => quota n * (μ {w | ∃ k : ℕ,
      (radius a n)^2 ≤ LatticeAnnulus.energy (z n + S k w).1 (z n + S k w).2 ∧
      ∀ j < k, (2*(n:ℝ))^2 < LatticeAnnulus.energy (z n + S j w).1 (z n + S j w).2}).toReal)
      atTop (𝓝 (6/a)) := by
  apply (one_excursion ha (fun n => (z n).1) (fun n => (z n).2) shell).congr
  intro n
  exact congrArg (quota n * ·) (LatticeAnnulus.canonical_outer_law (2*n) (radius a n) (z n)).symm
end
end AnnulusScale

/- Restarting a discrete iid increment sequence after a finite observed prefix. -/

namespace WalkRestart
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
abbrev law := Measure.infinitePi (fun _ : ℕ => ν)

def past (m : ℕ) (w : ℕ → α) (i : Fin m) := w i
def future (m : ℕ) (w : ℕ → α) (i : ℕ) := w (m+i)

private lemma independent (m : ℕ) : IndepFun (past (α := α) m) (future m) (law ν) := by
  let coordSpace (i : ℕ) := MeasurableSpace.comap (fun w : ℕ → α => w i) inferInstance
  have hle (i : ℕ) : coordSpace i ≤ (inferInstance : MeasurableSpace (ℕ → α)) := (measurable_pi_apply i).comap_le
  have hi : iIndep coordSpace (law ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id)
  have disj : Disjoint (Iio m) (Ici m) := Set.Iio_disjoint_Ici le_rfl
  have h := indep_iSup_of_disjoint hle hi disj
  apply indep_of_indep_of_le h
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply iSup_le
    intro i
    exact le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply iSup_le
    intro i
    exact le_iSup_of_le (m+i) (le_iSup_of_le (show m ≤ m+i by omega) le_rfl)

private lemma tail_law (m : ℕ) : (law ν).map (future (α := α) m) = law ν := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (f := fun i => m+i)
    (fun _ _ h => Nat.add_left_cancel h)

/-- An event decided by the prefix is independent of the path restarted
after that prefix, and the restarted path has the original product law. -/
theorem after_prefix (m : ℕ) (A : Set (Fin m → α)) (B : Set (ℕ → α))
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    law ν (past m ⁻¹' A ∩ future m ⁻¹' B) = law ν (past m ⁻¹' A) * law ν B := by
  rw [(independent ν m).measure_inter_preimage_eq_mul A B ha hb]
  congr 1
  calc
    _ = ((law ν).map (future m)) B := (Measure.map_apply (by unfold future; fun_prop) hb).symm
    _ = _ := congrArg (fun ρ : Measure (ℕ → α) => ρ B) (tail_law ν m)

/-- A countable partition by stopping time and recorded state. On each piece
the restart law is the original one, even if its target depends on the state. -/
theorem after_stopping {ι : Type*} [Countable ι] (time : ι → ℕ)
    (A : (i : ι) → Set (Fin (time i) → α)) (B : ι → Set (ℕ → α))
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (past (time i) ⁻¹' A i) (past (time j) ⁻¹' A j))) :
    law ν (⋃ i, past (time i) ⁻¹' A i ∩ future (time i) ⁻¹' B i) =
      ∑' i, law ν (past (time i) ⁻¹' A i) * law ν (B i) := by
  rw [measure_iUnion]
  · exact tsum_congr (fun i => after_prefix ν _ _ _ (hA i) (hB i))
  · exact fun i j h => (hd h).mono inter_subset_left inter_subset_left
  · intro i
    exact ((hA i).preimage (by unfold past; fun_prop)).inter
      ((hB i).preimage (by unfold future; fun_prop))


/-- A probability after a stopping history is bounded by the total history
mass times uniform bounds for the restarted event. -/
theorem after_stopping_bounds {ι : Type*} [Countable ι] (time : ι → ℕ)
    (A : (i : ι) → Set (Fin (time i) → α)) (B : ι → Set (ℕ → α))
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (past (time i) ⁻¹' A i) (past (time j) ⁻¹' A j)))
    (p q : ℝ≥0∞) (hv : ∀ i, A i ≠ ∅ → p ≤ law ν (B i) ∧ law ν (B i) ≤ q) :
    let sum := ∑' i, law ν (past (time i) ⁻¹' A i)
    let event := ⋃ i, past (time i) ⁻¹' A i ∩ future (time i) ⁻¹' B i
    sum*p ≤ law ν event ∧ law ν event ≤ sum*q := by
  classical
  dsimp only
  rw [after_stopping ν _ _ _ hA hB hd, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  have bounds (i : ι) : law ν (past (time i) ⁻¹' A i) * p ≤ law ν (past (time i) ⁻¹' A i) * law ν (B i) ∧
      law ν (past (time i) ⁻¹' A i) * law ν (B i) ≤ law ν (past (time i) ⁻¹' A i) * q := by
    by_cases h : A i = ∅
    · simp [h]
    · exact ⟨by gcongr; exact (hv i h).1, by gcongr; exact (hv i h).2⟩
  exact ⟨ENNReal.tsum_le_tsum fun i => (bounds i).1, ENNReal.tsum_le_tsum fun i => (bounds i).2⟩

/-- Uniform conditional bounds may be multiplied over any number of excursions,
even when their successive starting states and durations depend on the past.
The history label fixes the stopping time and the state for the next excursion. -/
theorem count_bounds {ι σ : Type*} [Countable ι] (valid : σ → Prop)
    (time : σ → ι → ℕ) (next : σ → ι → σ)
    (A : (z : σ) → (i : ι) → Set (Fin (time z i) → α))
    (hA : ∀ z i, MeasurableSet (A z i))
    (disj : ∀ z, Pairwise (fun i j => Disjoint
      (past (time z i) ⁻¹' A z i) (past (time z j) ⁻¹' A z j)))
    (E : ℕ → σ → Set (ℕ → α)) (hE : ∀ k z, MeasurableSet (E k z))
    (base : ∀ z, E 0 z = univ)
    (step : ∀ k z, E (k+1) z = ⋃ i,
      past (time z i) ⁻¹' A z i ∩ future (time z i) ⁻¹' E k (next z i))
    (preserves : ∀ z i, valid z → A z i ≠ ∅ → valid (next z i))
    (p q : ℝ≥0∞)
    (one : ∀ z, valid z →
      p ≤ ∑' i, law ν (past (time z i) ⁻¹' A z i) ∧
      (∑' i, law ν (past (time z i) ⁻¹' A z i)) ≤ q)
    (k : ℕ) (z : σ) (hz : valid z) :
    p^k ≤ law ν (E k z) ∧ law ν (E k z) ≤ q^k := by
  classical
  induction k generalizing z with
  | zero => simp [base, measure_univ]
  | succ k ih =>
    rw [step]
    have h := after_stopping_bounds ν (time z) (A z) (fun i => E k (next z i))
      (hA z) (fun i => hE k (next z i)) (disj z) (p^k) (q^k) (fun i hi => ih _ (preserves _ _ hz hi))
    obtain ⟨hl,hu⟩ := one z hz
    rw [pow_succ', pow_succ']
    exact ⟨le_trans (by gcongr) h.1, le_trans h.2 (by gcongr)⟩

/-- Every positive-probability finite block occurs almost surely somewhere
along an iid sequence. The test uses disjoint consecutive blocks. -/
theorem ae_block_occurs (d : ℕ) (A : Set (Fin d → α)) (hA : MeasurableSet A)
    (hpos : 0 < (law ν).real (past d ⁻¹' A)) :
    ∀ᵐ w ∂law ν, ∃ k : ℕ, (fun i : Fin d => w (k+i)) ∈ A := by
  let test := past (α := α) d ⁻¹' A
  have hm : MeasurableSet test := hA.preimage (by unfold past; fun_prop)
  let miss : ℕ → Set (ℕ → α) := Nat.rec univ (fun _ B => testᶜ ∩ future d ⁻¹' B)
  have hmiss (m : ℕ) : MeasurableSet (miss m) := by
    induction m with
    | zero => exact MeasurableSet.univ
    | succ m ih => exact hm.compl.inter (ih.preimage (by unfold future; fun_prop))
  have prob (m : ℕ) : (law ν).real (miss m) = ((law ν).real testᶜ)^m := by
    induction m with
    | zero => simp [miss]
    | succ m ih =>
      have hh := after_prefix ν d Aᶜ (miss m) hA.compl (hmiss m)
      change law ν (miss (m+1)) = law ν testᶜ * law ν (miss m) at hh
      simp only [measureReal_def, hh, ENNReal.toReal_mul] at ih ⊢
      rw [ih, pow_succ']
  let never := {w : ℕ → α | ¬∃ k : ℕ, (fun i : Fin d => w (k+i)) ∈ A}
  have incl (m : ℕ) : never ⊆ miss m := by
    induction m with
    | zero => exact subset_univ _
    | succ m ih =>
      intro w hw
      refine ⟨fun h => hw ⟨0, by
        change (fun i : Fin d => w i) ∈ A at h
        simpa only [Nat.zero_add] using h⟩, ih ?_⟩
      rintro ⟨k,hk⟩
      exact hw ⟨d+k, by simpa [future, Nat.add_assoc] using hk⟩
  have hlt : (law ν).real testᶜ < 1 := by
    rw [measureReal_compl hm, probReal_univ]
    linarith
  have hzero : (law ν).real never ≤ 0 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (law ν).real never))
      (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hlt)
      (fun m => (measureReal_mono (μ := law ν) (incl m)).trans_eq (prob m))
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp (le_antisymm hzero measureReal_nonneg))
end
end WalkRestart

/- Uniform single-excursion estimates and their geometric accumulation. -/
namespace ExcursionCount
open Filter AnnulusScale LatticeAnnulus
open scoped Topology
noncomputable section

def shell (n : ℕ) (z : ℝ × ℝ) :=
  launch n^2 ≤ energy z.1 z.2 ∧ energy z.1 z.2 ≤ (launch n+1)^2

def hazard (a : ℝ) (n : ℕ) (z : ℝ × ℝ) := outerFirst (2*n) (radius a n) z.1 z.2

theorem uniform_hazard {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, shell n z → |quota n * hazard a n z - 6/a| < ε := by
  classical
  let bad (n : ℕ) (z : ℝ × ℝ) := ε ≤ |quota n * hazard a n z - 6/a|
  have pick (n : ℕ) : ∃ z, shell n z ∧ ((∃ w, shell n w ∧ bad n w) → bad n z) := by
    by_cases h : ∃ w, shell n w ∧ bad n w
    · obtain ⟨w,hw,hb⟩ := h
      exact ⟨w,hw,fun _ => hb⟩
    · have hl : 0 ≤ launch n := by
        cases n with
        | zero => simp [launch, L]
        | succ n =>
          have hn : (1:ℝ) ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_pos n
          exact mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hn) _)
      refine ⟨(launch n,0), ?_, fun hh => False.elim (h hh)⟩
      simp only [shell, energy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, le_refl, true_and]
      nlinarith
  choose z hz using pick
  have ht := one_excursion ha (fun n => (z n).1) (fun n => (z n).2) (Eventually.of_forall fun n => (hz n).1)
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro w hw
  by_contra! hb
  exact (not_le_of_gt (by simpa [Real.dist_eq, hazard] using hn)) ((hz n).2 ⟨w,hw,hb⟩)

theorem quota_top : Tendsto quota atTop atTop := by
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [ht.eventually_gt_atTop 1] with n hn
  apply (le_div_iff₀ (Real.log_pos hn)).mpr
  simpa [sq] using mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith : 0 ≤ L n)) (by linarith : 0 ≤ L n)

/-- Limiting survival for the rounded number of excursions and a per-excursion
failure bound d / quota. The power is an ordinary natural-number power. -/
theorem geometric_limit {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun n => (1 - d/quota n)^⌊c*quota n⌋₊) atTop (𝓝 (Real.exp (-d*c))) := by
  have hbase := (Real.tendsto_one_add_div_rpow_exp (-d)).comp quota_top
  have hnorm := tendsto_nat_floor_div_atTop.comp (quota_top.const_mul_atTop hc)
  have hcount : Tendsto (fun n => (⌊c*quota n⌋₊ : ℝ)/quota n) atTop (𝓝 c) := by
    apply (show Tendsto _ _ (𝓝 c) from by simpa using (tendsto_const_nhds (x := c)).mul hnorm).congr'
    filter_upwards [quota_top.eventually_gt_atTop 0] with n hq
    change c * ((⌊c*quota n⌋₊ : ℝ)/(c*quota n)) = _
    field_simp
  have lim := hbase.rpow hcount (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul] at lim
  apply lim.congr'
  filter_upwards [quota_top.eventually_gt_atTop (max d 0)] with n hq
  have h0 := (le_max_right d 0).trans_lt hq
  have hd := (le_max_left d 0).trans_lt hq
  have hbase0 : 0 ≤ 1 + -d/quota n := by
    rw [neg_div]; linarith [(div_lt_one h0).mpr hd]
  change ((1 + -d/quota n) ^ (quota n) : ℝ) ^ ((⌊c*quota n⌋₊ : ℝ) / quota n) = _
  rw [← Real.rpow_mul hbase0, mul_div_cancel₀ _ h0.ne', Real.rpow_natCast]
  simp [sub_eq_add_neg, neg_div]

end
end ExcursionCount

/- Completed inner-to-outer excursions of the canonical planar lattice walk. -/
namespace PlanarExcursion
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
abbrev Site := ℤ × ℤ
abbrev Path := ℕ → Site
abbrev stepLaw : Measure Site := cond Measure.count Erdos1165.steps
abbrev μ : Measure Path := Measure.infinitePi (fun _ : ℕ => stepLaw)
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = Erdos1165.steps := by simp [moves, Erdos1165.steps]
private lemma count_steps : Measure.count Erdos1165.steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have h : moves.card = 4 := by decide
  simp [h]
instance : IsProbabilityMeasure stepLaw :=
  cond_isProbabilityMeasure_of_finite (by rw [count_steps]; norm_num) (by rw [count_steps]; norm_num)

def S (z : Site) (k : ℕ) (w : Path) := z + Erdos1165.position (fun i (v : Path) => v i) k w
def E (z : Site) := LatticeAnnulus.energy z.1 z.2

private lemma zero (z : Site) (w : Path) : S z 0 w = z := by simp [S, Erdos1165.position_zero]

lemma restart (z : Site) (m j : ℕ) (w : Path) :
    S z (m+j) w = S (S z m w) j (WalkRestart.future m w) := by
  simp [S, Erdos1165.position, WalkRestart.future, Finset.sum_range_add, add_assoc]

private lemma east_mass : stepLaw {(1,0)} = (4:ℝ≥0∞)⁻¹ := by
  rw [ProbabilityTheory.cond_apply' (measurableSet_singleton _), count_steps]
  have h : (1,0) ∈ Erdos1165.steps := by simp [Erdos1165.steps]
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h), Measure.count_singleton, mul_one]

private lemma ae_east_block (d : ℕ) : ∀ᵐ w ∂μ, ∃ k : ℕ, ∀ i : Fin d, w (k+i) = (1,0) := by
  let east : Fin d → Site := fun _ => (1,0)
  have hmap : μ.map (WalkRestart.past (α := Site) d) = Measure.pi (fun _ : Fin d => stepLaw) :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have hpos : 0 < μ.real (WalkRestart.past d ⁻¹' {east}) := by
    rw [measureReal_def, ← Measure.map_apply (by unfold WalkRestart.past; fun_prop) (measurableSet_singleton east),
      hmap, Measure.pi_singleton]
    simp [east, east_mass]
  filter_upwards [WalkRestart.ae_block_occurs stepLaw d {east} (measurableSet_singleton _) hpos] with w hw
  obtain ⟨k,hk⟩ := hw
  exact ⟨k, fun i => congrFun (show (fun i : Fin d => w (k+i)) = east from hk) i⟩

/-- Almost surely the walk eventually leaves any fixed disc from any starting site. -/
theorem ae_reaches (z : Site) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ w ∂μ, ∃ k, R^2 ≤ E (S z k w) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*R)
  filter_upwards [ae_east_block d] with w hw
  obtain ⟨k,hk⟩ := hw
  by_contra! hb
  have bound (j : ℕ) : |((S z j w).1 : ℝ)| < R := by
    have h := hb j
    unfold E LatticeAnnulus.energy at h
    apply (sq_lt_sq₀ (abs_nonneg _) hR).mp
    rw [sq_abs]
    linarith [sq_nonneg ((S z j w).2 : ℝ)]
  have hsum : S z (k+d) w = S z k w + d • ((1,0) : Site) := by
    rw [restart, S, Erdos1165.position]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.range d, ((1,0) : Site) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hk ⟨i,Finset.mem_range.mp hi⟩
      _ = _ := by simp
  have hfirst := congrArg Prod.fst hsum
  simp at hfirst
  have hdiff : ((S z (k+d) w).1 : ℝ) = (S z k w).1 + (d : ℝ) := by exact_mod_cast hfirst
  have h1 := abs_lt.mp (bound k)
  have h2 := abs_lt.mp (bound (k+d))
  linarith

/-- Every increment of the canonical walk is a unit step, simultaneously almost surely. -/
theorem ae_steps : ∀ᵐ w ∂μ, ∀ k, w k ∈ Erdos1165.steps := by
  rw [ae_all_iff]
  intro k
  have hm : μ.map (fun w : Path => w k) = stepLaw := Measure.infinitePi_map_eval _ _
  rw [← ae_map_iff (measurable_pi_apply k).aemeasurable (by measurability), hm]
  rw [ae_iff]
  have hs : MeasurableSet Erdos1165.steps := (Set.to_countable _).measurableSet
  rw [cond_apply hs, show Erdos1165.steps ∩ {x | ¬ x ∈ Erdos1165.steps} = ∅ from Set.inter_compl_self _, measure_empty, mul_zero]


private lemma ae_future_reaches (s : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂μ, ∀ (j : ℕ) (p : Site), ∃ k, s^2 ≤ E (S p k (WalkRestart.future j w)) := by
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro p
  have hm : MeasurePreserving (WalkRestart.future (α := Site) j) μ μ :=
    ⟨by unfold WalkRestart.future; fun_prop,
     Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw)
       (f := fun i => j+i) (fun _ _ h => Nat.add_left_cancel h)⟩
  exact hm.quasiMeasurePreserving.ae (ae_reaches p s hs)

def inward (r R : ℝ) (z : Site) (w : Path) (j : ℕ) :=
  E (S z j w) ≤ r^2 ∧ ∀ i < j, r^2 < E (S z i w) ∧ E (S z i w) < R^2

def escaped (r R : ℝ) (z : Site) : Set Path :=
  {w | ∃ k, R^2 ≤ E (S z k w) ∧ ∀ j < k, r^2 < E (S z j w)}

def completedAt (r s R : ℝ) (z : Site) (w : Path) (k : ℕ) :=
  ∃ j ≤ k, inward r R z w j ∧ s^2 ≤ E (S z k w) ∧
    ∀ i, j ≤ i → i < k → E (S z i w) < s^2

private lemma inward_unique {r R : ℝ} {z : Site} {w : Path} {j k : ℕ}
    (hj : inward r R z w j) (hk : inward r R z w k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((not_lt_of_ge hj.1) (hk.2 _ h).1)
  · exact h
  · exact False.elim ((not_lt_of_ge hk.1) (hj.2 _ h).1)

lemma completion_unique {r s R : ℝ} {z : Site} {w : Path} {j k : ℕ}
    (hj : completedAt r s R z w j) (hk : completedAt r s R z w k) : j = k := by
  obtain ⟨i,hij,hi,hsj,hfirstj⟩ := hj
  obtain ⟨i',hik,hi',hsk,hfirstk⟩ := hk
  obtain rfl := inward_unique hi hi'
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((not_lt_of_ge hsj) (hfirstk j hij h))
  · exact h
  · exact False.elim ((not_lt_of_ge hsk) (hfirstj k hik h))

private lemma completion_iff_return {r s R : ℝ} {z : Site} {w : Path}
    (hsep : r^2 < R^2) (hout : ∃ k, R^2 ≤ E (S z k w))
    (hfuture : ∀ (j : ℕ) (p : Site), ∃ k, s^2 ≤ E (S p k (WalkRestart.future j w))) :
    (∃ k, completedAt r s R z w k) ↔ w ∉ escaped r R z := by
  classical
  constructor
  · rintro ⟨k,j,hjk,hinner,_⟩ ⟨i,hout,hbefore⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact (not_lt_of_ge hout) (hinner.2 _ h).2
    · exact (not_lt_of_ge (hout.trans hinner.1)) hsep
    · exact (not_lt_of_ge hinner.1) (hbefore _ h)
  · intro hesc
    have has : ∃ j, E (S z j w) ≤ r^2 ∨ R^2 ≤ E (S z j w) :=
      hout.imp (fun _ h => Or.inr h)
    let j := Nat.find has
    have before (i : ℕ) (hij : i < j) : r^2 < E (S z i w) ∧ E (S z i w) < R^2 := by
      have hh := Nat.find_min has hij
      push Not at hh
      exact hh
    have hg : inward r R z w j := by
      refine ⟨?_, before⟩
      rcases Nat.find_spec has with h | h
      · exact h
      · exact False.elim (hesc ⟨j,h,fun i hi => (before i hi).1⟩)
    have hh : ∃ k, j ≤ k ∧ s^2 ≤ E (S z k w) := by
      obtain ⟨k,hk⟩ := hfuture j (S z j w)
      exact ⟨j+k, by omega, by rw [restart]; exact hk⟩
    let k := Nat.find hh
    obtain ⟨hjk,hsk⟩ := Nat.find_spec hh
    refine ⟨k,j,hjk,hg,hsk,fun i hji hik => ?_⟩
    exact lt_of_not_ge (fun hi => Nat.find_min hh hik ⟨hji,hi⟩)

theorem shell_of_completed {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (hr : 0 ≤ r) (hrs : r < s) (hsteps : ∀ i, w i ∈ Erdos1165.steps)
    (hc : completedAt r s R z w k) : s^2 ≤ E (S z k w) ∧ E (S z k w) ≤ (s+1)^2 := by
  obtain ⟨j,hjk,hin,hout,hfirst⟩ := hc
  refine ⟨hout,?_⟩
  have hjlt : j < k := by
    rcases hjk.lt_or_eq with h | rfl
    · exact h
    · have hh := hin.1
      nlinarith [mul_pos (sub_pos.mpr hrs) (by linarith : 0 < s+r)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi := hfirst i (by omega) (by omega)
  have hs : 0 ≤ s := hr.trans hrs.le
  have hmove : S z (i+1) w = S z i w + w i := by
    simp [S, Erdos1165.position_succ, add_assoc]
  rw [hmove]
  let x : ℝ := (S z i w).1
  let y : ℝ := (S z i w).2
  change x^2+y^2 < s^2 at hi
  have hxb : |x| ≤ s := (sq_le_sq₀ (abs_nonneg x) hs).mp (by rw [sq_abs]; linarith [sq_nonneg y])
  have hyb : |y| ≤ s := (sq_le_sq₀ (abs_nonneg y) hs).mp (by rw [sq_abs]; linarith [sq_nonneg x])
  rw [abs_le] at hxb hyb
  have hh := hsteps i
  simp only [Erdos1165.steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with hh | hh | hh | hh <;> rw [hh] <;> simp [E, LatticeAnnulus.energy]
    <;> dsimp [x,y] at * <;> nlinarith

private def extend {m : ℕ} (v : Fin m → Site) : Path :=
  fun i => if hi : i < m then v ⟨i,hi⟩ else 0

private lemma prefix_position (z : Site) (w : Path) {k m : ℕ} (hk : k ≤ m) :
    S z k (extend (WalkRestart.past m w)) = S z k w := by
  unfold S Erdos1165.position
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [extend, WalkRestart.past, (Finset.mem_range.mp hi).trans_le hk]

private lemma completion_congr {r s R : ℝ} {z : Site} {w v : Path} {k : ℕ}
    (ha : ∀ i ≤ k, S z i w = S z i v) (hw : completedAt r s R z w k) :
    completedAt r s R z v k := by
  obtain ⟨j,hj,hi,hout,hfirst⟩ := hw
  refine ⟨j,hj,⟨?_,?_⟩,?_,?_⟩
  · rw [← ha j hj]; exact hi.1
  · intro i hij
    rw [← ha i (by omega)]; exact hi.2 i hij
  · rw [← ha k le_rfl]; exact hout
  · intro i hji hik
    rw [← ha i (by omega)]; exact hfirst i hji hik

def onShell (s : ℝ) (p : Site) := s^2 ≤ E p ∧ E p ≤ (s+1)^2

private def segment (r s R : ℝ) (z : Site) (i : ℕ × Site) : Set (Fin i.1 → Site) :=
  {v | completedAt r s R z (extend v) i.1 ∧ S z i.1 (extend v) = i.2 ∧ onShell s i.2}

private lemma segment_iff {r s R : ℝ} {z : Site} {w : Path} {i : ℕ × Site} :
    w ∈ WalkRestart.past i.1 ⁻¹' segment r s R z i ↔
      completedAt r s R z w i.1 ∧ S z i.1 w = i.2 ∧ onShell s i.2 := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [prefix_position z w le_rfl]
  constructor
  · rintro ⟨h,he,hs⟩
    exact ⟨completion_congr (fun j hj => prefix_position z w hj) h,he,hs⟩
  · rintro ⟨h,he,hs⟩
    exact ⟨completion_congr (fun j hj => (prefix_position z w hj).symm) h,he,hs⟩

private lemma segments_disjoint (r s R : ℝ) (z : Site) : Pairwise (fun i j : ℕ × Site =>
    Disjoint (WalkRestart.past i.1 ⁻¹' segment r s R z i) (WalkRestart.past j.1 ⁻¹' segment r s R z j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  obtain ⟨hc,he,_⟩ := segment_iff.mp hi
  obtain ⟨hc',he',_⟩ := segment_iff.mp hj
  have ht := completion_unique hc hc'
  exact hij (Prod.ext ht (he.symm.trans ((congrArg (fun k => S z k w) ht).trans he')))

private lemma completes_ae {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R) (z : Site) :
    (⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' segment r s R z i) =ᵐ[μ] (escaped r R z)ᶜ := by
  apply eventuallyEq_set.mpr
  filter_upwards [ae_steps, ae_reaches z R (by linarith), ae_future_reaches s (by linarith)] with w hw hreach hf
  have hh := completion_iff_return (z := z) (w := w) (s := s)
    (show r^2 < R^2 by nlinarith [mul_pos (show 0 < R-r by linarith) (show 0 < R+r by linarith)]) hreach hf
  change (_ ↔ w ∉ escaped r R z)
  rw [← hh, Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.1,(segment_iff.mp hi).1⟩
  · rintro ⟨k,hk⟩
    exact ⟨(k,S z k w),segment_iff.mpr ⟨hk,rfl,shell_of_completed hr hrs hw hk⟩⟩

private lemma measurable_escape (r R : ℝ) (z : Site) : MeasurableSet (escaped r R z) := by
  have he (k : ℕ) : Measurable (fun w => E (S z k w)) := by
    apply (measurable_of_countable (f := E)).comp
    unfold S Erdos1165.position
    fun_prop
  unfold escaped
  simp only [Set.ofPred_exists, Set.ofPred_forall, Set.ofPred_and]
  measurability

private lemma mass_eq_return {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R) (z : Site) :
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R z i)) =
      ENNReal.ofReal (1 - LatticeAnnulus.outerFirst r R z.1 z.2) := by
  rw [← measure_iUnion (segments_disjoint r s R z)
    (fun i => (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop))]
  rw [measure_congr (completes_ae hr hrs hsR z)]
  have he : μ.real (escaped r R z) = LatticeAnnulus.outerFirst r R z.1 z.2 :=
    LatticeAnnulus.canonical_outer_law r R z
  rw [← he, ← probReal_univ (μ := μ), ← measureReal_compl (measurable_escape r R z)]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Paths with at least k completed returns from the shell to the inner disc
and back out to the shell before escape. -/
def rounds (r s R : ℝ) : ℕ → Site → Set Path
  | 0, _ => univ
  | k+1, z => ⋃ i : ℕ × Site, WalkRestart.past i.1 ⁻¹' segment r s R z i ∩
      WalkRestart.future i.1 ⁻¹' rounds r s R k i.2

theorem rounds_step_iff {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} :
    w ∈ rounds r s R (k+1) z ↔ ∃ j, completedAt r s R z w j ∧ onShell s (S z j w) ∧
      WalkRestart.future j w ∈ rounds r s R k (S z j w) := by
  change (_ ∈ ⋃ i : ℕ × Site, _) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi,ht⟩
    obtain ⟨hc,he,hs⟩ := segment_iff.mp hi
    exact ⟨i.1,hc,he ▸ hs,he ▸ ht⟩
  · rintro ⟨j,hc,hs,ht⟩
    exact ⟨(j,S z j w),segment_iff.mpr ⟨hc,rfl,hs⟩,ht⟩

private lemma measurable_rounds (r s R : ℝ) (k : ℕ) (z : Site) : MeasurableSet (rounds r s R k z) := by
  induction k generalizing z with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    refine MeasurableSet.iUnion (fun i => MeasurableSet.inter ?_ ?_)
    · exact (Set.to_countable _).measurableSet.preimage (by unfold WalkRestart.past; fun_prop)
    · exact (ih _).preimage (by unfold WalkRestart.future; fun_prop)

/-- One-step survival bounds on the entire launch shell control the actual
number of completed excursions without assuming their durations independent. -/
theorem rounds_bounds {r s R p q : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hone : ∀ z : Site, onShell s z →
      p ≤ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ∧ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ≤ q)
    (k : ℕ) (z : Site) (hz : onShell s z) :
    p^k ≤ μ.real (rounds r s R k z) ∧ μ.real (rounds r s R k z) ≤ q^k := by
  classical
  have he := WalkRestart.count_bounds stepLaw (onShell s)
    (fun (_ : Site) (i : ℕ × Site) => i.1) (fun _ (i : ℕ × Site) => i.2) (segment r s R)
    (fun _ _ => (Set.to_countable _).measurableSet) (segments_disjoint r s R)
    (rounds r s R) (measurable_rounds r s R) (fun _ => rfl) (fun _ _ => rfl)
    (by intro z i _ hi; obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi; exact hv.2.2)
    (ENNReal.ofReal p) (ENNReal.ofReal q)
    (by intro z h; rw [mass_eq_return hr hrs hsR z]; exact ⟨ENNReal.ofReal_le_ofReal (hone z h).1,
      ENNReal.ofReal_le_ofReal (hone z h).2⟩) k z hz
  have hl := ENNReal.toReal_mono (measure_ne_top μ _) he.1
  have hu := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal q ^ k ≠ ⊤) he.2
  simpa [measureReal_def, hp, hq] using And.intro hl hu

/-- From the origin the first outward passage reaches the launch shell with
probability one. It precedes the k return excursions in this bound. -/
theorem rounds_origin_bounds {r s R p q : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hone : ∀ z : Site, onShell s z →
      p ≤ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ∧ 1 - LatticeAnnulus.outerFirst r R z.1 z.2 ≤ q)
    (k : ℕ) :
    p^k ≤ μ.real (rounds r s R (k+1) 0) ∧ μ.real (rounds r s R (k+1) 0) ≤ q^k := by
  have hzero : LatticeAnnulus.outerFirst r R 0 0 = 0 := by
    have hR : 0 < R^2 := sq_pos_of_pos (by linarith)
    have h (j : ℕ) : LatticeAnnulus.cross r R 0 j 0 0 = 0 := by
      cases j <;> simp [LatticeAnnulus.cross, LatticeAnnulus.energy, not_le_of_gt hR, sq_nonneg r]
    simp [LatticeAnnulus.outerFirst, h]
  have total := mass_eq_return hr hrs hsR (0 : Site)
  simp [hzero] at total
  have bound := WalkRestart.after_stopping_bounds stepLaw (fun i : ℕ × Site => i.1)
    (segment r s R 0) (fun i : ℕ × Site => rounds r s R k i.2)
    (fun _ => (Set.to_countable _).measurableSet) (fun _ => measurable_rounds _ _ _ _ _)
    (segments_disjoint r s R 0) (ENNReal.ofReal (p^k)) (ENNReal.ofReal (q^k)) (by
      intro i hi
      obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr hi
      have hh := rounds_bounds hr hrs hsR hp hq hone k i.2 hv.2.2
      exact ⟨(ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mpr hh.1,
        (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (pow_nonneg hq k)).mpr hh.2⟩)
  change (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R 0 i)) * _ ≤
    μ (rounds r s R (k+1) 0) ∧ μ (rounds r s R (k+1) 0) ≤
    (∑' i : ℕ × Site, μ (WalkRestart.past i.1 ⁻¹' segment r s R 0 i)) * _ at bound
  rw [total, one_mul, one_mul] at bound
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp bound.1,
    (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (pow_nonneg hq k)).mp bound.2⟩

open AnnulusScale ExcursionCount
private theorem limit_of_round_bounds {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (P : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q →
      (∀ z : Site, onShell (launch n) z →
        p ≤ 1 - LatticeAnnulus.outerFirst (2*n) (radius a n) z.1 z.2 ∧
        1 - LatticeAnnulus.outerFirst (2*n) (radius a n) z.1 z.2 ≤ q) →
      p^⌊c*quota n⌋₊ ≤ P n ∧ P n ≤ q^⌊c*quota n⌋₊) :
    Tendsto P atTop (𝓝 (Real.exp (-(6/a)*c))) := by
  let d := 6/a
  let F := fun h : ℝ => Real.exp (-h*c)
  have cont : ContinuousAt F d := by unfold F; fun_prop
  change Tendsto P atTop (𝓝 (F d))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp cont (ε/2) (by linarith)
  let η := δ/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hclose' (s : ℝ) (hs : |s-d| = η) : |F s - F d| < ε/2 := by
    apply hclose (x := s)
    rw [Real.dist_eq, hs]; dsimp [η]; linarith
  have hlow := hclose' (d+η) (by simpa using abs_of_pos hη)
  have hhigh := hclose' (d-η) (by simp [abs_of_pos hη])
  have lower := Metric.tendsto_nhds.mp (geometric_limit hc (d+η)) (ε/2) (by linarith)
  have upper := Metric.tendsto_nhds.mp (geometric_limit hc (d-η)) (ε/2) (by linarith)
  filter_upwards [lower,upper,bound,uniform_hazard ha hη,
    quota_top.eventually_gt_atTop (max (d+η) 0)] with n hl hu hbound hall hlarge
  have hq : 0 < quota n := (le_max_right _ _).trans_lt hlarge
  have hp : 0 ≤ 1-(d+η)/quota n := by linarith [(div_lt_one hq).mpr ((le_max_left _ _).trans_lt hlarge)]
  have hp' : 0 ≤ 1-(d-η)/quota n := by linarith [(div_lt_one hq).mpr (show d-η < quota n by
    linarith [(le_max_left _ _).trans_lt hlarge])]
  have bounds := hbound _ _ hp hp' (by
      intro v hv
      have hh := hall ((v.1:ℝ),(v.2:ℝ)) hv
      change |quota n * LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 - d| < η at hh
      rw [abs_lt] at hh
      constructor
      · have h := (le_div_iff₀ hq).mpr (show LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 * quota n ≤ d+η by linarith [mul_comm (quota n) (LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2)])
        linarith
      · have h := (div_le_iff₀ hq).mpr (show d-η ≤ LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2 * quota n by linarith [mul_comm (quota n) (LatticeAnnulus.outerFirst (2*n) (radius a n) v.1 v.2)])
        linarith)
  change (1-(d+η)/quota n)^⌊c*quota n⌋₊ ≤ P n ∧ P n ≤ (1-(d-η)/quota n)^⌊c*quota n⌋₊ at bounds
  change dist _ (F (d+η)) < _ at hl
  change dist _ (F (d-η)) < _ at hu
  rw [Real.dist_eq, abs_lt] at hl hu ⊢
  rw [abs_lt] at hlow hhigh
  constructor <;> linarith

/-- Starting anywhere on the launch shell, the probability of completing a
quota of round trips before escape has an exponential limit. -/
theorem excursion_limit {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℕ → Site)
    (hstart : ∀ᶠ n in atTop, onShell (launch n) (z n)) :
    Tendsto (fun n : ℕ => μ.real (rounds (2*n) (launch n) (radius a n) ⌊c*quota n⌋₊ (z n)))
      atTop (𝓝 (Real.exp (-(6/a)*c))) := by
  apply limit_of_round_bounds ha hc
  filter_upwards [nested_radii ha, hstart] with n hn hz
  intro p q hp hq hh
  exact rounds_bounds (by positivity) hn.2.1 (by linarith [hn.2.2.1]) hp hq hh _ _ hz

/-- From the origin, after the initial outward passage, completing the rounded
number of return excursions before escape has the same exponential limit. -/
theorem origin_excursion_limit {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => μ.real (rounds (2*n) (launch n) (radius a n) (⌊c*quota n⌋₊+1) 0))
      atTop (𝓝 (Real.exp (-(6/a)*c))) := by
  apply limit_of_round_bounds ha hc
  filter_upwards [nested_radii ha] with n hn
  intro p q hp hq hh
  exact rounds_origin_bounds (by positivity) hn.2.1 (by linarith [hn.2.2.1]) hp hq hh _

/-- The excursion quota from DPRZ gives the constant 4 in the exponent. -/
theorem dprz_quota_limit {a : ℝ} (ha : 0 < a) (z : ℕ → Site)
    (hstart : ∀ᶠ n in atTop, onShell (launch n) (z n)) :
    Tendsto (fun n : ℕ => μ.real (rounds (2*n) (launch n) (radius a n) ⌊(2/3:ℝ)*quota n⌋₊ (z n)))
      atTop (𝓝 (Real.exp (-4/a))) := by
  convert excursion_limit ha (by norm_num : 0 < (2/3:ℝ)) z hstart using 2
  congr 1
  ring
end
end PlanarExcursion

/- Reduction of coverage before spatial exit to concentration of the number
of uncensored excursions needed to cover the inner disc. -/
namespace ExcursionCover
open MeasureTheory Filter Set PlanarExcursion AnnulusScale Erdos1164 Erdos1165
open scoped Topology
noncomputable section

/-- An uncensored trip first hits the closed inner disc, then reaches the
launch radius. No far boundary or time limit enters this definition. -/
def trip (r s : ℝ) (z : Site) (w : Path) (k : ℕ) :=
  ∃ j ≤ k, E (S z j w) ≤ r^2 ∧ (∀ i < j, r^2 < E (S z i w)) ∧
    s^2 ≤ E (S z k w) ∧ ∀ i, j ≤ i → i < k → E (S z i w) < s^2

/-- Exact endpoint of a sequence of uncensored trips. From the origin the
first trip is just the initial outward passage. -/
def endsAt (r s : ℝ) : ℕ → Site → Path → ℕ → Prop
  | 0, _, _, t => t = 0
  | k+1, z, w, t => ∃ j u, t = j+u ∧ trip r s z w j ∧
      endsAt r s k (S z j w) (WalkRestart.future j w) u

private def stays (R : ℝ) (z : Site) (w : Path) (t : ℕ) :=
  ∀ i ≤ t, E (S z i w) < R^2

private lemma drop_censor {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (h : completedAt r s R z w k) : trip r s z w k := by
  obtain ⟨j,hj,hi,ho,hf⟩ := h
  exact ⟨j,hj,hi.1,fun i h => (hi.2 i h).1,ho,hf⟩

private lemma add_censor {r s R : ℝ} {z : Site} {w : Path} {k : ℕ}
    (h : trip r s z w k) (safe : stays R z w k) : completedAt r s R z w k := by
  obtain ⟨j,hj,hi,hp,ho,hf⟩ := h
  exact ⟨j,hj,⟨hi,fun i h => ⟨hp i h,safe i (by omega)⟩⟩,ho,hf⟩

private lemma safe_trip {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} (hs : 0 ≤ s) (gap : s+1 < R)
    (h : completedAt r s R z w k) (shell : onShell s (S z k w)) : stays R z w k := by
  have hbig : (s+1)^2 < R^2 := (sq_lt_sq₀ (by linarith) (by linarith)).mpr gap
  have hsR : s^2 < R^2 := (sq_lt_sq₀ hs (by linarith)).mpr (by linarith)
  obtain ⟨j,hj,hi,ho,hf⟩ := h
  intro i hik
  rcases hik.lt_or_eq with hk | rfl
  · by_cases hij : i < j
    · exact (hi.2 i hij).2
    · exact (hf i (by omega) hk).trans hsR
  · exact shell.2.trans_lt hbig

private lemma rounds_step {r s R : ℝ} {z : Site} {w : Path} {k : ℕ} :
    w ∈ rounds r s R (k+1) z ↔ ∃ j, completedAt r s R z w j ∧ onShell s (S z j w) ∧
      WalkRestart.future j w ∈ rounds r s R k (S z j w) :=
  PlanarExcursion.rounds_step_iff

theorem rounds_iff_endsAt {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (gap : s+1 < R)
    (k : ℕ) (z : Site) (w : Path) (hz : E z < R^2) (hw : ∀ i, w i ∈ steps) :
    w ∈ rounds r s R k z ↔ ∃ t, endsAt r s k z w t ∧ stays R z w t := by
  induction k generalizing z w with
  | zero =>
    change True ↔ ∃ t, t=0 ∧ _
    simp [stays, S, position_zero, hz]
  | succ k ih =>
    rw [rounds_step]
    constructor
    · rintro ⟨j,hj,hsh,hk⟩
      have hsafe := safe_trip (hr.trans hrs.le) gap hj hsh
      obtain ⟨u,hu,hs⟩ := (ih (S z j w) (WalkRestart.future j w) (hsafe j le_rfl) (fun i => hw _)).mp hk
      refine ⟨j+u,⟨j,u,rfl,drop_censor hj,hu⟩,?_⟩
      intro i hi
      by_cases h : i ≤ j
      · exact hsafe i h
      · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ i)
        rw [restart]
        exact hs v (by omega)
    · rintro ⟨t,⟨j,u,rfl,hj,hu⟩,hs⟩
      have hc := add_censor hj (fun i hi => hs i (by omega))
      have hsh := PlanarExcursion.shell_of_completed hr hrs hw hc
      refine ⟨j,hc,hsh,(ih (S z j w) (WalkRestart.future j w) (hs j (by omega)) (fun i => hw _)).mpr ⟨u,hu,?_⟩⟩
      intro i hi
      rw [← restart z j i w]
      exact hs (j+i) (by omega)

end
end ExcursionCover

/- Ordered witnesses for completed excursions on a finite walk segment. -/
namespace WitnessTrip
open Set PlanarExcursion ExcursionCover
noncomputable section

/-- A walk visits the two regions in alternating order k times by t. -/
def passages (r s : ℝ) (k : ℕ) (z : Site) (w : Path) (t : ℕ) :=
  ∃ u v : ℕ → ℕ, ∀ i < k, u i ≤ v i ∧ v i ≤ t ∧ E (S z (u i) w) ≤ r^2 ∧
    s^2 ≤ E (S z (v i) w) ∧ (i+1 < k → v i ≤ u (i+1))

private lemma first_trip {r s : ℝ} {z : Site} {w : Path} {a b : ℕ}
    (hab : a ≤ b) (ha : E (S z a w) ≤ r^2) (hb : s^2 ≤ E (S z b w)) :
    ∃ j ≤ b, trip r s z w j := by
  classical
  have hitInner : ∃ i, E (S z i w) ≤ r^2 := ⟨a,ha⟩
  let i := Nat.find hitInner
  have hia : i ≤ a := Nat.find_min' hitInner ha
  have hitOuter : ∃ j, i ≤ j ∧ s^2 ≤ E (S z j w) := ⟨b,by omega,hb⟩
  let j := Nat.find hitOuter
  obtain ⟨hij,hj⟩ := Nat.find_spec hitOuter
  exact ⟨j,Nat.find_min' hitOuter ⟨by omega,hb⟩,i,hij,Nat.find_spec hitInner,
    fun l hl => lt_of_not_ge (Nat.find_min hitInner hl),hj,
    fun l hil hlj => lt_of_not_ge (fun h => Nat.find_min hitOuter hlj ⟨hil,h⟩)⟩

private lemma passages_succ (r s : ℝ) (k : ℕ) (z : Site) (w : Path) (t : ℕ) :
    passages r s (k+1) z w t ↔ ∃ j ≤ t, trip r s z w j ∧
      passages r s k (S z j w) (WalkRestart.future j w) (t-j) := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨huv,hv,hi,ho,hord⟩ := h 0 (by omega)
    obtain ⟨j,hj,htrip⟩ := first_trip huv hi ho
    refine ⟨j,hj.trans hv,htrip,fun i => u (i+1)-j,fun i => v (i+1)-j,?_⟩
    intro i hik
    obtain ⟨huv',hv',hi',ho',hord'⟩ := h (i+1) (by omega)
    have mono (a : ℕ) (ha : a+1 < k+1) : u a ≤ u (a+1) :=
      (h a (by omega)).1.trans ((h a (by omega)).2.2.2.2 ha)
    have chain : ∀ b : ℕ, b < k → u 1 ≤ u (b+1) := by
      intro b
      induction b with
      | zero => intro _; exact le_rfl
      | succ b ih => intro hb; exact (ih (by omega)).trans (mono _ (by omega))
    have hle := chain i hik
    have hj1 : j ≤ u 1 := hj.trans (hord (by omega))
    have aeq : j + (u (i+1)-j) = u (i+1) := by omega
    have beq : j + (v (i+1)-j) = v (i+1) := by omega
    dsimp only
    refine ⟨by omega,by omega,?_,?_,fun hnext => ?_⟩
    · rw [← restart, aeq]; exact hi'
    · rw [← restart, beq]; exact ho'
    · exact Nat.sub_le_sub_right (hord' (by omega)) _
  · rintro ⟨j,hjt,⟨a,haj,hi,_,ho,_⟩,u,v,h⟩
    let U : ℕ → ℕ := Nat.rec a (fun l _ => j+u l)
    let V : ℕ → ℕ := Nat.rec j (fun l _ => j+v l)
    refine ⟨U,V,?_⟩
    rintro (_|i) hiK
    · exact ⟨haj,hjt,hi,ho,fun _ => Nat.le_add_right _ _⟩
    · obtain ⟨huv,hv,hi',ho',hord⟩ := h i (by omega)
      exact ⟨Nat.add_le_add_left huv _,by change j+v i ≤ t; omega,
        by change E (S z (j+u i) w) ≤ _; rw [restart]; exact hi',
        by change _ ≤ E (S z (j+v i) w); rw [restart]; exact ho',
        fun hl => Nat.add_le_add_left (hord (by omega)) _⟩

theorem passages_iff {r s : ℝ} (k : ℕ) (z : Site) (w : Path) (t : ℕ) :
    passages r s k z w t ↔ ∃ m ≤ t, endsAt r s k z w m := by
  induction k generalizing z w t with
  | zero =>
    constructor
    · intro _; exact ⟨0,Nat.zero_le _,rfl⟩
    · intro _; exact ⟨fun _ => 0,fun _ => 0,by omega⟩
  | succ k ih =>
    rw [passages_succ]
    constructor
    · rintro ⟨j,hj,ht,hp⟩
      obtain ⟨m,hm,he⟩ := (ih _ _ _).mp hp
      exact ⟨j+m,by omega,j,m,rfl,ht,he⟩
    · rintro ⟨m,hm,j,u,rfl,hj,hu⟩
      exact ⟨j,by omega,hj,(ih _ _ _).mpr ⟨u,by omega,hu⟩⟩

end
end WitnessTrip

/-
# Finite-time exit bounds for the symmetric planar walk
The walk chooses each of the four unit steps with probability 1/4 and stops on
first leaving the open disc of radius R. The operator below computes exact
finite-horizon expectations by conditioning on the first step.
-/
namespace DiscExit
noncomputable section

def energy (x y : ℝ) := x^2 + y^2

def average (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1)) / 4

def inside (R x y : ℝ) : ℝ := if energy x y < R^2 then 1 else 0

def expected (R : ℝ) (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => f x y
  | m+1, x, y => if energy x y < R^2 then average (expected R f m) x y else f x y

private lemma avg_energy (x y : ℝ) : average energy x y = energy x y + 1 := by
  unfold average energy
  ring

private lemma avg_mono {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) (x y : ℝ) :
    average f x y ≤ average g x y := by
  unfold average
  gcongr <;> apply h

private lemma expected_mono (R : ℝ) {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y)
    (m : ℕ) (x y : ℝ) : expected R f m x y ≤ expected R g m x y := by
  induction m generalizing x y with
  | zero => exact h x y
  | succ m ih =>
    simp only [expected]
    split
    · exact avg_mono ih x y
    · exact h x y

private lemma expected_const (R c : ℝ) (m : ℕ) (x y : ℝ) :
    expected R (fun _ _ => c) m x y = c := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp [expected, average, ih]; ring_nf; simp

private lemma prob_le_one (R : ℝ) (m : ℕ) (x y : ℝ) : expected R (inside R) m x y ≤ 1 := by
  rw [← expected_const R 1 m x y]
  exact expected_mono R (by intro x y; simp only [inside]; split <;> norm_num) m x y

private lemma energy_upper (R : ℝ) (m : ℕ) (x y : ℝ) :
    expected R energy m x y ≤ energy x y + m := by
  induction m generalizing x y with
  | zero => simp [expected]
  | succ m ih =>
    simp only [expected, Nat.cast_succ]
    split
    · have h := avg_mono ih x y
      have e := avg_energy x y
      unfold average at h e ⊢
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma energy_lower (R : ℝ) (m : ℕ) (x y : ℝ) :
    energy x y + m * expected R (inside R) m x y ≤ expected R energy m x y := by
  induction m generalizing x y with
  | zero => simp [expected]
  | succ m ih =>
    by_cases h : energy x y < R^2
    · have havg := avg_mono ih x y
      have hprob := prob_le_one R (m+1) x y
      have he := avg_energy x y
      simp only [expected, if_pos h, Nat.cast_succ] at hprob ⊢
      unfold average at havg hprob he ⊢
      nlinarith
    · simp [expected, inside, h]

private lemma overshoot {R x y : ℝ} (hR : 0 ≤ R) (hin : energy x y < R^2) :
    energy (x+1) y ≤ (R+1)^2 ∧ energy (x-1) y ≤ (R+1)^2 ∧
    energy x (y+1) ≤ (R+1)^2 ∧ energy x (y-1) ≤ (R+1)^2 := by
  unfold energy at *
  have hx : x^2 ≤ R^2 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ R^2 := by nlinarith [sq_nonneg x]
  have ax : |x| ≤ R := (sq_le_sq₀ (abs_nonneg x) hR).mp (by simpa using hx)
  have ay : |y| ≤ R := (sq_le_sq₀ (abs_nonneg y) hR).mp (by simpa using hy)
  rw [abs_le] at ax ay
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma energy_cap {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (x y : ℝ) (h : energy x y ≤ (R+1)^2) :
    expected R energy m x y ≤ (R+1)^2 := by
  induction m generalizing x y with
  | zero => exact h
  | succ m ih =>
    simp only [expected]
    split
    next hi =>
      obtain ⟨ha,hb,hc,hd⟩ := overshoot hR hi
      unfold average
      linarith [ih _ _ ha, ih _ _ hb, ih _ _ hc, ih _ _ hd]
    next => exact h

private lemma energy_on_exit (R : ℝ) (m : ℕ) (x y : ℝ) :
    R^2 * (1 - expected R (inside R) m x y) ≤ expected R energy m x y := by
  induction m generalizing x y with
  | zero =>
    simp only [expected, inside]
    split
    · simp [energy, add_nonneg, sq_nonneg]
    · linarith
  | succ m ih =>
    simp only [expected]
    split
    · have h := avg_mono ih x y
      unfold average at h ⊢
      linarith
    next hi => simp [inside, hi]; linarith

/-- At the origin the exit probability by step m is at most m/R² and the
survival probability is at most (R+1)²/m. The product form includes m = 0. -/
theorem finite_exit_bounds (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    R^2 * (1 - expected R (inside R) m 0 0) ≤ m ∧
    m * expected R (inside R) m 0 0 ≤ (R+1)^2 := by
  have hu := energy_upper R m 0 0
  have hl := energy_lower R m 0 0
  have hc := energy_cap hR m 0 0 (by simp [energy, sq_nonneg])
  have he := energy_on_exit R m 0 0
  simp only [energy, zero_pow (by decide : 2 ≠ 0), zero_add] at hu hl
  exact ⟨he.trans hu, hl.trans hc⟩

open Filter
open scoped Topology

/-- The unrounded exponential scales in the cover-time reduction. -/
def scale (c : ℝ) (n : ℕ) := Real.exp (c * Real.log n ^ 2)

private lemma scale_top {c : ℝ} (hc : 0 < c) : Tendsto (scale c) atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atTop.comp ((h.atTop_mul_atTop₀ h).const_mul_atTop hc) |>.congr
    (fun n => by simp [scale, pow_two])

private lemma scale_ratio {c d : ℝ} (hcd : c < d) :
    Tendsto (fun n => scale c n / scale d n) atTop (𝓝 0) := by
  apply (scale_top (sub_pos.mpr hcd)).inv_tendsto_atTop.congr
  intro n
  simp only [Pi.inv_apply, scale, ← Real.exp_neg, ← Real.exp_sub]
  congr 1
  ring

private lemma scale_half_sq (c : ℝ) (n : ℕ) : scale (c/2) n ^ 2 = scale c n := by
  simp only [scale, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The error bound for the rounded radii and deadline used in the problem. -/
theorem rounded_scale_error {a t b : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b) :
    Tendsto (fun n =>
      ((⌊scale (a/2) n⌋₊ : ℝ) + 1)^2 / (⌊scale t n⌋₊ : ℝ) +
      (⌊scale t n⌋₊ : ℝ) / (⌊scale (b/2) n⌋₊ : ℝ)^2) atTop (𝓝 0) := by
  have ht := ha.trans hat
  have hb := ht.trans htb
  have hnorm (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n => (⌊scale c n⌋₊ : ℝ) / scale c n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (scale_top hc)
  have hplus : Tendsto (fun n => ((⌊scale (a/2) n⌋₊ : ℝ) + 1) / scale (a/2) n) atTop (𝓝 1) := by
    simpa only [add_div, one_div, add_zero, Pi.inv_apply] using
      (hnorm (a/2) (by positivity)).add (scale_top (c := a/2) (by positivity)).inv_tendsto_atTop
  have h1 := ((hplus.pow 2).div (hnorm t ht) one_ne_zero).mul (scale_ratio hat)
  have h2 := ((hnorm t ht).div ((hnorm (b/2) (by positivity)).pow 2) (by norm_num)).mul
    (scale_ratio htb)
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using h1.add h2).congr
  intro n
  have posFloor (c : ℝ) (hc : 0 < c) : (⌊scale c n⌋₊ : ℝ) ≠ 0 := by
    have hs : 1 ≤ scale c n := Real.one_le_exp (by positivity)
    exact_mod_cast (Nat.ne_of_gt (show 0 < ⌊scale c n⌋₊ from Nat.floor_pos.mpr hs))
  have hp (c : ℝ) : scale c n ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hp, posFloor t ht, posFloor (b/2) (by positivity)]
  rw [← scale_half_sq a n, ← scale_half_sq b n]
  ring
open MeasureTheory Erdos1164 Erdos1165
open scoped ENNReal

private abbrev Site := ℤ × ℤ
private abbrev stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps
private abbrev moves : Finset Site := {(1,0),(-1,0),(0,1),(0,-1)}
private lemma coe_moves : (↑moves : Set Site) = steps := by simp [moves, steps]
private lemma count_moves : Measure.count steps = 4 := by
  rw [← coe_moves, Measure.count_apply_finset]
  have hc : moves.card = 4 := by decide
  simp [hc]
private instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [count_moves]; norm_num)
    (by rw [count_moves]; norm_num)

private lemma stepLaw_eq : stepLaw = (4 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (1,0) + Measure.dirac (-1,0) + Measure.dirac (0,1) + Measure.dirac (0,-1)) := by
  unfold stepLaw ProbabilityTheory.cond
  rw [count_moves]
  congr 1
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : z ∈ steps
  · have he : {z} ∩ steps = {z} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [he, Measure.count_singleton]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [Measure.add_apply, Measure.dirac_apply_of_mem, Measure.dirac_apply']
  · have he : {z} ∩ steps = ∅ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)
    rw [he, measure_empty]
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    simp [Measure.add_apply, Measure.dirac_apply', eq_comm, h.1, h.2.1, h.2.2.1, h.2.2.2]

private abbrev paths (m : ℕ) := Fin m → Site
private abbrev pathsLaw (m : ℕ) : Measure (paths m) := Measure.pi fun _ => stepLaw

private def stay (R : ℕ) : (m : ℕ) → Site → Set (paths m)
  | 0, z => { _w | z ∈ openDisc R }
  | m+1, z => { w | z ∈ openDisc R ∧ (fun i => w i.succ) ∈ stay R m (z + w 0) }

private lemma stay_real_iff (R : ℕ) (z : Site) :
    z ∈ openDisc R ↔ energy z.1 z.2 < (R : ℝ)^2 := by
  unfold energy
  change z.1^2 + z.2^2 < (R : ℤ)^2 ↔ _
  constructor <;> intro h <;> exact_mod_cast h

private lemma step_prod (m : ℕ) (s : Set (Site × paths m)) (hs : MeasurableSet s) :
    ((stepLaw.prod (pathsLaw m)) s).toReal =
    (((pathsLaw m) (Prod.mk (1,0) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (-1,0) ⁻¹' s)).toReal +
     ((pathsLaw m) (Prod.mk (0,1) ⁻¹' s)).toReal + ((pathsLaw m) (Prod.mk (0,-1) ⁻¹' s)).toReal) / 4 := by
  conv_lhs => rw [stepLaw_eq, Measure.prod_smul_left]
  simp only [Measure.add_prod, Measure.dirac_prod, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply measurable_prodMk_left hs, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp [ENNReal.toReal_add, measure_ne_top]
  ring

private lemma stay_eq (R m : ℕ) (z : Site) : ((pathsLaw m) (stay R m z)).toReal =
    expected R (inside R) m z.1 z.2 := by
  classical
  induction m generalizing z with
  | zero =>
    by_cases hz : z ∈ openDisc R
    · simp [stay, hz, expected, inside, (stay_real_iff R z).mp hz]
    · simp [stay, hz, expected, inside, (stay_real_iff R z).not.mp hz]
  | succ m ih =>
    by_cases hz : z ∈ openDisc R
    · let s : Set (Site × paths m) := {p | p.2 ∈ stay R m (z + p.1)}
      have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
      have pre : stay R (m+1) z = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Site) 0) ⁻¹' s := by
        ext w
        simp [stay, hz, s, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
        rfl
      rw [pre, (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => stepLaw) 0).measure_preimage hs.nullMeasurableSet, step_prod m s hs]
      change (((pathsLaw m) (stay R m (z+(1,0)))).toReal + ((pathsLaw m) (stay R m (z+(-1,0)))).toReal +
        ((pathsLaw m) (stay R m (z+(0,1)))).toReal + ((pathsLaw m) (stay R m (z+(0,-1)))).toReal) / 4 = _
      simp [ih, expected, (stay_real_iff R z).mp hz, average, sub_eq_add_neg]
    · simp [stay, hz, expected, inside, (stay_real_iff R z).not.mp hz]
private abbrev coord (k : ℕ) (w : ℕ → Site) := w k
private abbrev μ := Measure.infinitePi (fun _ : ℕ => stepLaw)
private def survives (R m : ℕ) := {w | ∀ k ≤ m, position coord k w ∈ openDisc R}

private lemma stay_path (R m : ℕ) (z : Site) (w : ℕ → Site) :
    (fun i : Fin m => w i) ∈ stay R m z ↔
      ∀ k ≤ m, z + position coord k w ∈ openDisc R := by
  induction m generalizing z w with
  | zero => simp [stay, position_zero]
  | succ m ih =>
    change (z ∈ openDisc R ∧ (fun i : Fin m => w (i.val+1)) ∈ stay R m (z + w 0)) ↔ _
    rw [ih (z + w 0) (fun k => w (k+1))]
    have shift (k : ℕ) : z + position coord (k+1) w =
        z + w 0 + position coord k (fun j => w (j+1)) := by
      simp only [position, coord, Finset.sum_range_succ' w k]
      abel
    constructor
    · rintro ⟨hz, hh⟩ (_ | k) hk
      · simpa [position_zero] using hz
      · rw [shift]; exact hh k (by omega)
    · intro hh
      refine ⟨by simpa [position_zero] using hh 0 (by omega), fun k hk => ?_⟩
      rw [← shift]; exact hh _ (by omega)

private lemma survives_pre (R m : ℕ) : survives R m =
    (fun (w : ℕ → Site) (i : Fin m) => w i) ⁻¹' stay R m 0 := by
  ext w
  simpa [survives] using (stay_path R m 0 w).symm

private lemma measurable_survives (R m : ℕ) : MeasurableSet (survives R m) := by
  rw [survives_pre]
  exact (Set.to_countable _).measurableSet.preimage (by fun_prop)

private lemma prob_survives (R m : ℕ) : μ.real (survives R m) =
    expected R (inside R) m 0 0 := by
  have hm : μ.map (fun (w : ℕ → Site) (i : Fin m) => w i) = pathsLaw m :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stepLaw) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [measureReal_def, survives_pre, ← Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet, hm]
  simpa using stay_eq R m 0

/-- The canonical product walk stays inside the smaller radius or leaves the
larger one by the deadline with probability tending to zero. -/
theorem maximum_displacement (a t b : ℝ) (ha : 0 < a) (hat : a < t) (htb : t < b) :
    Tendsto (fun n : ℕ => (μ {w |
      (∀ k ≤ ⌊scale t n⌋₊, position coord k w ∈ openDisc ⌊scale (a/2) n⌋₊) ∨
      (∃ k ≤ ⌊scale t n⌋₊, position coord k w ∉ openDisc ⌊scale (b/2) n⌋₊)}).toReal)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rounded_scale_error ha hat htb)
  · intro n; exact ENNReal.toReal_nonneg
  intro n
  let M := ⌊scale t n⌋₊
  let A := ⌊scale (a/2) n⌋₊
  let B := ⌊scale (b/2) n⌋₊
  have floorPos (c : ℝ) (hc : 0 < c) : (0 : ℝ) < (⌊scale c n⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (show 1 ≤ scale c n from Real.one_le_exp (by positivity))
  have hM : (0 : ℝ) < M := floorPos _ (ha.trans hat)
  have hB : (0 : ℝ) < B := floorPos (b/2) (by linarith)
  have incl : {w | (∀ k ≤ M, position coord k w ∈ openDisc A) ∨
      (∃ k ≤ M, position coord k w ∉ openDisc B)} ⊆ survives A M ∪ (survives B M)ᶜ := by
    rintro w (h | ⟨k, hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr (fun h => hx (h k hk))
  apply (measureReal_mono (μ := μ) incl).trans
  apply (measureReal_union_le _ _).trans
  rw [measureReal_compl (measurable_survives B M), probReal_univ, prob_survives, prob_survives]
  apply add_le_add
  · apply (le_div_iff₀ hM).mpr
    simpa [mul_comm] using (finite_exit_bounds A (by positivity) M).2
  · apply (le_div_iff₀ (sq_pos_of_pos hB)).mpr
    simpa [mul_comm] using (finite_exit_bounds B (by positivity) M).1

end
end DiscExit

/- Distribution of the number of alternating radial passages completed
by a deterministic time in the canonical planar walk. -/
namespace TimedExcursion
open MeasureTheory Filter Set PlanarExcursion ExcursionCover AnnulusScale WitnessTrip Erdos1165
open scoped Topology
noncomputable section

private def deadline (t : ℝ) (n : ℕ) := ⌊Real.exp (t*Real.log n^2)⌋₊
private def N (c : ℝ) (n : ℕ) := ⌊c*quota n⌋₊+1
private def completed (a c : ℝ) (n : ℕ) := rounds (2*n) (launch n) (radius a n) (N c n) 0
private def timed (t c : ℝ) (n : ℕ) := {w : Path | passages (2*n) (launch n) (N c n) 0 w (deadline t n)}
private def bad (a t b : ℝ) (n : ℕ) : Set Path :=
  {w | (∀ k ≤ deadline t n, E (S 0 k w) < (radius a n)^2) ∨
    (∃ k ≤ deadline t n, ¬ E (S 0 k w) < (radius b n)^2)}

private lemma small_error {a t b : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b) :
    Tendsto (fun n => μ.real (bad a t b n)) atTop (𝓝 0) := by
  apply (DiscExit.maximum_displacement a t b ha hat htb).congr
  intro n
  congr 2
  ext w
  let X := fun k (w : Path) => w k
  have disc (c : ℝ) (k : ℕ) : position X k w ∈ Erdos1164.openDisc ⌊DiscExit.scale (c/2) n⌋₊ ↔
      E (S 0 k w) < (radius c n)^2 := by
    simp only [S, zero_add, E, LatticeAnnulus.energy, Erdos1164.openDisc, Set.mem_ofPred_eq,
      radius, far, L, DiscExit.scale, X]
    constructor <;> intro h <;> exact_mod_cast h
  change ((∀ k ≤ deadline t n, position X k w ∈ Erdos1164.openDisc ⌊DiscExit.scale (a/2) n⌋₊) ∨
    (∃ k ≤ deadline t n, position X k w ∉ Erdos1164.openDisc ⌊DiscExit.scale (b/2) n⌋₊)) ↔ _
  simp only [bad, Set.mem_ofPred_eq, disc]

private lemma comparison {a t b : ℝ} (ha : 0 < a) (hat : a < t) (htb : t < b) (c : ℝ) :
    ∀ᶠ n in atTop, μ.real (completed a c n) ≤ μ.real (timed t c n) + μ.real (bad a t b n) ∧
      μ.real (timed t c n) ≤ μ.real (completed b c n) + μ.real (bad a t b n) := by
  filter_upwards [nested_radii ha, nested_radii (ha.trans (hat.trans htb))] with n ra rb
  have hz (u : ℝ) (h : launch n+1 < radius u n) : E 0 < (radius u n)^2 := by
    have hp : 0 < radius u n := by linarith [ra.1,ra.2.1]
    simpa [E,LatticeAnnulus.energy] using sq_pos_of_pos hp
  have contains {A B C : Set Path} (h : ∀ᵐ w ∂μ, w ∈ A → w ∈ B ∪ C) :
      μ.real A ≤ μ.real B + μ.real C :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)).trans (measureReal_union_le _ _)
  constructor <;> apply contains <;> filter_upwards [ae_steps] with w hw
  · intro h
    obtain ⟨m,hm,hs⟩ := (rounds_iff_endsAt (by positivity) ra.2.1 ra.2.2.1 (N c n) 0 w (hz _ ra.2.2.1) hw).mp h
    by_cases hM : m ≤ deadline t n
    · exact Or.inl ((passages_iff _ _ _ _).mpr ⟨m,hM,hm⟩)
    · exact Or.inr (Or.inl (fun k hk => hs k (by omega)))
  · intro h
    obtain ⟨m,hm,he⟩ := (passages_iff (r := 2*n) (s := launch n) (N c n) 0 w (deadline t n)).mp h
    by_cases hs : ∀ k ≤ deadline t n, E (S 0 k w) < (radius b n)^2
    · exact Or.inl ((rounds_iff_endsAt (by positivity) rb.2.1 rb.2.2.1 _ 0 w (hz _ rb.2.2.1) hw).mpr
        ⟨m,he,fun k hk => hs k (hk.trans hm)⟩)
    · push Not at hs
      exact Or.inr (Or.inr (by simpa only [not_lt] using hs))

theorem timed_limit {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun n : ℕ => μ.real {w | passages (2*n) (launch n) (N c n) 0 w (deadline t n)})
      atTop (𝓝 (Real.exp (-(6/t)*c))) := by
  let F := fun u : ℝ => Real.exp (-(6/u)*c)
  have cont : ContinuousAt F t := by unfold F; fun_prop (disch := positivity)
  change Tendsto (fun n => μ.real (timed t c n)) atTop (𝓝 (F t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp cont (ε/3) (by linarith)
  let d := min (t/2) (δ/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have ds : d < δ := (min_le_right _ _).trans_lt (by linarith)
  let a := t-d
  let b := t+d
  have ha : 0 < a := by dsimp [a]; linarith [show d ≤ t/2 from min_le_left _ _]
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have cA := hclose (x := a) (by rw [Real.dist_eq]; simpa [a,abs_of_pos hd] using ds)
  have cB := hclose (x := b) (by rw [Real.dist_eq]; simpa [b,abs_of_pos hd] using ds)
  have sl : Tendsto (fun n => μ.real (completed a c n)) atTop (𝓝 (F a)) := origin_excursion_limit ha hc
  have sh : Tendsto (fun n => μ.real (completed b c n)) atTop (𝓝 (F b)) := origin_excursion_limit (ht.trans htb) hc
  filter_upwards [comparison ha hat htb c, Metric.tendsto_nhds.mp sl (ε/3) (by linarith),
    Metric.tendsto_nhds.mp sh (ε/3) (by linarith),
    Metric.tendsto_nhds.mp (small_error ha hat htb) (ε/3) (by linarith)] with n hh l h e
  rw [Real.dist_eq,abs_lt] at cA cB l h e ⊢
  constructor <;> linarith [hh.1,hh.2]

end
end TimedExcursion

theorem OMA.solution : OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R3.H2 := by
  intro t c ht hc
  apply (TimedExcursion.timed_limit hc ht).congr
  intro n
  apply congrArg (fun A : Set PlanarExcursion.Path => PlanarExcursion.μ.real A)
  ext w
  simp only [Set.mem_ofPred_eq, WitnessTrip.passages, TimedExcursion.N, TimedExcursion.deadline,
    PlanarExcursion.E, PlanarExcursion.S, LatticeAnnulus.energy, zero_add, AnnulusScale.quota,
    AnnulusScale.launch, AnnulusScale.L, Int.cast_add, Int.cast_pow]
