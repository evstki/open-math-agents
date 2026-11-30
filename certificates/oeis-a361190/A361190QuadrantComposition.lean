import A361190QuadrantProperties

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

section
namespace LatticeKilledMidpoint
open Real Filter Set MeasureTheory LatticeWordSlacks LatticeDualKernel LatticeRectangleIntegral
open LatticeInteriorSequences LatticeQuadrantLocalLimit LatticeQuadrantClosure LatticeUnitGrid
open scoped Topology Classical
noncomputable def joint (B : Box) (n : ℕ) (x y : Point) :=
  ∑ z ∈ B.grid n, transition false x z (4*n)*transition false z y (4*n)

theorem integral_limit (B : Box) (X Y : ℝ × ℝ) (x y : ℕ → Point) (cx : converges x X) (cy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*joint B n (x n) (y n)) atTop
      (𝓝 ((B.area/4)*(∫ p in unitSquare, density X (B.atPoint p)*density (B.atPoint p) Y))) := by
  let w (n : ℕ) (z : Point) := ((n:ℝ)*transition false (x n) z (4*n))*((n:ℝ)*transition false z (y n) (4*n))
  have bound (n z) : |w n z| ≤ 1 := by
    have a := LatticeKernelEndpointGradient.bounds false n (x n) z
    have b := LatticeKernelEndpointGradient.bounds false n z (y n)
    have lo := mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) a.1
    have hi := mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) b.1
    dsimp [w]
    rw [abs_of_nonneg (mul_nonneg lo hi)]
    simpa using mul_le_mul a.2 b.2 hi zero_le_one
  have h := integrate B w (fun Z => density X Z*density Z Y) bound (by
    intro z Z cz
    have l := all_endpoints X Z x z cx.2 cz.2 (cx.1.and cz.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2))
    have r := all_endpoints Z Y z y cz.2 cy.2 (cz.1.and cy.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2))
    exact l.mul r)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change 1/(n:ℝ)*_ = (n:ℝ)*joint B n (x n) (y n)
  unfold joint; rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  dsimp [w]; field_simp

theorem ratio {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) (B : Box) (x y : ℕ → Point)
    (cx : converges x X) (cy : converges y Y) :
    Tendsto (fun n => joint B n (x n) (y n)/transition false (x n) (y n) (8*n)) atTop
      (𝓝 (((B.area/2)*(∫ p in unitSquare, density X (B.atPoint p)*density (B.atPoint p) Y))/
        density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y))) := by
  let t := Real.sqrt 2
  have tp : 0 < t := by dsimp [t]; positivity
  have rescale (z : ℕ → Point) (Z : ℝ × ℝ) (cz : converges z Z) :
      Tendsto (fun n : ℕ => LatticeUniformGaussian.scaled (2*n) (z n)) atTop (𝓝 (dilate (1/t) Z)) := by
    have coord (i : ℕ → ℤ) (a : ℝ) (lim : Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
        Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt (2*n:ℕ)) atTop (𝓝 (1/t*a)) := by
      convert lim.const_mul (1/t) using 1; ext n; dsimp [t]; push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
    exact (coord _ _ cz.2.1).prodMk_nhds (coord _ _ cz.2.2)
  have per := cx.1.and cy.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2)
  have den := LatticeInteriorUniform.along_of_limit (φ:=fun n => 2*n) (by intro a b h; dsimp; omega)
    (all_endpoints (dilate (1/t) X) (dilate (1/t) Y)) x y (rescale x X cx) (rescale y Y cy) per
  have dp : 0 < density (dilate (1/t) X) (dilate (1/t) Y) := LatticeInteriorPositive.positive_density
    ⟨mul_pos (by positivity) px.1,mul_pos (by positivity) px.2⟩ ⟨mul_pos (by positivity) py.1,mul_pos (by positivity) py.2⟩
  have lim := ((integral_limit B X Y x y cx cy).const_mul 2).div den dp.ne'
  convert lim.congr' _ using 1
  · congr 2; ring
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  rw [show 4*(2*n)=8*n by omega]
  push_cast; rw [←mul_assoc,mul_div_mul_left _ _ (by positivity)]
end LatticeKilledMidpoint
end

section
namespace LatticeKilledMidpointTail
open Real Filter Set LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel
open LatticeRectangleIntegral LatticeSkeletonWallError LatticeKilledMidpoint
open scoped Topology Classical
theorem restricted (B : Box) (n : ℕ) (x y : Point) :
    joint B n x y = avg (4*n) (fun u => if admits false x u ∧ walkEnd false x u ∈ B.grid n
      then transition false (walkEnd false x u) y (4*n) else 0) := by
  classical
  let f (z : Point) (w : Word) := (if admits false x w ∧ walkEnd false x w=z then 1 else 0:ℝ)*transition false z y (4*n)
  have co (z : Point) : avg (4*n) (f z)=transition false x z (4*n)*transition false z y (4*n) := by
    have e (w : Word) : f z w=transition false z y (4*n)*(if admits false x w ∧ walkEnd false x w=z then 1 else 0) := mul_comm ..
    rw [show f z = _ from funext e,scale]; exact mul_comm ..
  have swap (m : ℕ) (g : Point → Word → ℝ) :
      avg m (fun w => ∑ z ∈ B.grid n, g z w)=∑ z ∈ B.grid n, avg m (g z) := by
    induction m generalizing g with
    | zero => rfl
    | succ m h => simp only [avg,h,Finset.sum_add_distrib,Finset.sum_div]
  unfold joint; rw [←Finset.sum_congr rfl (fun z (_ : z ∈ B.grid n) => co z),←swap]
  congr 1; funext w
  by_cases a : admits false x w <;> by_cases b : walkEnd false x w ∈ B.grid n <;> simp [f,a,b]

theorem truncation {n : ℕ} (hn : 0 < n) (x y : Point) (cp : compatible x) {M : ℝ} (mp : 0 < M)
    {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n) {s : ℝ} (sp : 0 ≤ s) (small : s ≤ 4*(4*n:ℕ))
    (room : margin s ((H,H)-x)) :
    (n:ℝ)*(transition false x y (8*n)-joint (LatticeMeshUpper.box M mp) n x y) ≤ 2*Real.exp (-s^2/(64*n)) := by
  let B := LatticeMeshUpper.box M mp
  have e := LatticeBridgeExitTail.exit true (4*n) ((H,H)-x) sp small (by omega) room.1 room.2
  push_cast at e
  rw [show (16:ℝ)*(4*n)=64*n by ring] at e
  apply le_trans _ e
  rw [show 8*n=4*n+4*n by omega,LatticeKernelEndpointGradient.split,restricted,mul_sub,←scale,←scale]
  have subavg (k : ℕ) (f g : Word → ℝ) : avg k (fun w => f w-g w)=avg k f-avg k g := by
    induction k generalizing f g with
    | zero => rfl
    | succ k ih => simp only [avg,ih]; ring
  rw [←subavg]; apply mono
  intro u len
  let z := walkEnd false x u
  have tail := (LatticeKernelEndpointGradient.bounds false n z y).2
  have mem (sq : admits false x u) (top : admits true ((H,H)-x) u) : z ∈ B.grid n := by
    obtain ⟨a,b⟩ := sq u.length le_rfl
    obtain ⟨c,d⟩ := top u.length le_rfl
    simp only [List.take_length] at *
    change 0 ≤ H-x.1-(shift u).1 at c
    change 0 ≤ H-x.2-(shift u).2 at d
    have bound {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ H) : (i:ℝ)/Real.sqrt n ∈ Ico 0 M :=
      ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ((by exact_mod_cast hi : (i:ℝ) ≤ H).trans_lt cap)⟩
    exact (LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z).mpr ⟨⟨bound a (by dsimp [z,walkEnd]; omega),
      bound b (by dsimp [z,walkEnd]; omega)⟩,LatticeSkeletonEvents.compatible_add cp (LatticeSkeletonEvents.period u len)⟩
  unfold LatticeWallExit.loss
  change (n:ℝ)*(if admits false x u then transition false z y (4*n) else 0)-
    (n:ℝ)*(if admits false x u ∧ z ∈ B.grid n then transition false z y (4*n) else 0) ≤ _
  split_ifs <;> simp_all
end LatticeKilledMidpointTail
end

section
namespace LatticeQuadrantConvolution
open Real Filter Set MeasureTheory LatticeWordSlacks LatticeDualKernel LatticeRectangleIntegral
open LatticeInteriorSequences LatticeQuadrantLocalLimit LatticeQuadrantClosure LatticeKilledMidpoint LatticeUnitGrid
open scoped Topology Pointwise

def square (M : ℝ) : Set (ℝ × ℝ) := Ico 0 M ×ˢ Ico 0 M
lemma rescale {M : ℝ} (mp : 0 < M) (f : ℝ × ℝ → ℝ) :
    (LatticeMeshUpper.box M mp).area*(∫ p in unitSquare, f ((LatticeMeshUpper.box M mp).atPoint p)) =
      ∫ z in square M, f z := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ℝ × ℝ)) f unitSquare mp
  have dom : M • unitSquare=square M := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ mp.ne']
    change ((0 ≤ M⁻¹*z.1 ∧ M⁻¹*z.1 < 1) ∧ (0 ≤ M⁻¹*z.2 ∧ M⁻¹*z.2 < 1)) ↔ _
    simp only [square,Set.mem_prod,Set.mem_Ico,←div_eq_inv_mul,div_lt_iff₀ mp,one_mul]
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> refine ⟨⟨?_,b⟩,?_,d⟩
    · simpa using (le_div_iff₀ mp).mp a
    · simpa using (le_div_iff₀ mp).mp c
    · exact div_nonneg a mp.le
    · exact div_nonneg c mp.le
  have dim : Module.finrank ℝ (ℝ × ℝ)=2 := by rw [Module.finrank_prod]; simp
  rw [dom,dim,smul_eq_mul] at h
  have atp (p : ℝ × ℝ) : (LatticeMeshUpper.box M mp).atPoint p=M • p := by ext <;> simp [Box.atPoint,LatticeMeshUpper.box]
  simp_rw [atp]
  simp only [Box.area,LatticeMeshUpper.box,sub_zero]
  rw [h]; field_simp [mp.ne']

lemma total (X Y : ℝ × ℝ) (x y : ℕ → Point) (cx : converges x X) (cy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (8*n)) atTop
      (𝓝 (density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y)/2)) := by
  let t := Real.sqrt 2
  have cv (z : ℕ → Point) (Z : ℝ × ℝ) (cz : converges z Z) :
      Tendsto (fun n : ℕ => LatticeUniformGaussian.scaled (2*n) (z n)) atTop (𝓝 (dilate (1/t) Z)) := by
    have coord (i : ℕ → ℤ) (a : ℝ) (lim : Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
        Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt (2*n:ℕ)) atTop (𝓝 (1/t*a)) := by
      convert lim.const_mul (1/t) using 1; ext n; dsimp [t]; push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
    exact (coord _ _ cz.2.1).prodMk_nhds (coord _ _ cz.2.2)
  have per := cx.1.and cy.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2)
  have den := LatticeInteriorUniform.along_of_limit (φ:=fun n => 2*n) (by intro a b h; dsimp; omega)
    (all_endpoints (dilate (1/t) X) (dilate (1/t) Y)) x y (cv x X cx) (cv y Y cy) per
  apply (den.div_const 2).congr'
  exact Eventually.of_forall (fun n => by dsimp; rw [show 4*(2*n)=8*n by omega]; push_cast; ring)

theorem cutoff (X Y : ℝ × ℝ) {M : ℝ} (mp : 0 < M) (a : X.1 < M/4) (b : X.2 < M/4) :
    0 ≤ density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y)/2-
      (1/4)*(∫ z in square M, density X z*density z Y) ∧
    density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y)/2-
      (1/4)*(∫ z in square M, density X z*density z Y) ≤ 2*Real.exp (-M^2/256) := by
  let x := sample X
  let y := sample Y
  let B := LatticeMeshUpper.box M mp
  have cx := sample_converges X
  have cy := sample_converges Y
  have law := (total X Y x y cx cy).sub (integral_limit B X Y x y cx cy)
  have boxeq : B.area/4*(∫ p in unitSquare,density X (B.atPoint p)*density (B.atPoint p) Y)=
      (1/4)*(∫ z in square M,density X z*density z Y) := by rw [←rescale mp]; ring
  rw [boxeq] at law
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds law
    exact Eventually.of_forall (fun n => by
      have e := LatticeMeshLower.compose (x n) (y n) (4*n) (4*n) (B.grid n)
      rw [show 4*n+4*n=8*n by omega] at e
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)))
  · apply le_of_tendsto_of_tendsto law tendsto_const_nhds
    have grow := LatticeRectangleAxis.root_grows
    filter_upwards [cx.2.1.eventually_lt_const a,cx.2.2.eventually_lt_const b,cx.1,
      grow.eventually_ge_atTop (4/M),grow.eventually_ge_atTop M,eventually_ge_atTop 1] with n ax bx cp big wide hn
    have rp : 0 < Real.sqrt n := by positivity
    let H := ⌈M*Real.sqrt n⌉-1
    have cap : (H:ℝ) < M*Real.sqrt n := by dsimp [H]; push_cast; linarith [Int.ceil_lt_add_one (M*Real.sqrt n)]
    have lo : M*Real.sqrt n-1 ≤ (H:ℝ) := by dsimp [H]; push_cast; linarith [Int.le_ceil (M*Real.sqrt n)]
    have large := (div_le_iff₀ mp).mp big
    have room : LatticeSkeletonWallError.margin (M*Real.sqrt n/2) ((H,H)-x n) := by
      simp only [LatticeSkeletonWallError.margin,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
      constructor <;> linarith only [lo,large,(div_lt_iff₀ rp).mp ax,(div_lt_iff₀ rp).mp bx]
    have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
    have s : M*Real.sqrt n/2 ≤ 4*(4*n:ℕ) := by
      push_cast; nlinarith only [mul_le_mul_of_nonneg_right wide rp.le,sq,Nat.cast_nonneg n (α:=ℝ)]
    have e := LatticeKilledMidpointTail.truncation hn (x n) (y n) cp mp cap (by positivity) s room
    have ex : -(M*Real.sqrt n/2)^2/(64*n)= -M^2/256 := by rw [div_pow,mul_pow,sq]; field_simp; ring
    rw [ex] at e
    change (n:ℝ)*_ - (n:ℝ)*_ ≤ _
    linarith only [e]

end LatticeQuadrantConvolution
end

section
namespace LatticeQuadrantComposition
open Real Filter Set MeasureTheory LatticeQuadrantLocalLimit LatticeQuadrantConvolution
open LatticeQuadrantRegularity LatticeInteriorSequences
open scoped Topology

/-- The exact two-equal-time composition law with the period-four lattice normalization. -/
theorem doubling (X Y : ℝ × ℝ) :
    (∫ z : ℝ × ℝ, density X z*density z Y) =
      2*density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y) := by
  let F (z : ℝ × ℝ) := density X z*density z Y
  let Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  let A := density (dilate (1/Real.sqrt 2) X) (dilate (1/Real.sqrt 2) Y)
  have qm : MeasurableSet Q := measurableSet_Ici.prod measurableSet_Ici
  have sub (n : ℕ) : square n ⊆ Q := fun _ h => ⟨h.1.1,h.2.1⟩
  have cov : AECover (volume.restrict Q) atTop (fun n : ℕ => square n) := by
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) qm] with z hz
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop z.1,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop z.2] with n a b
      exact ⟨⟨hz.1,a⟩,hz.2,b⟩
    · intro n; exact measurableSet_Ico.prod measurableSet_Ico
  have cont : Continuous F := (continuous_density.comp (continuous_const.prodMk continuous_id)).mul
    (continuous_density.comp (continuous_id.prodMk continuous_const))
  have subsetcompact (n : ℕ) : square n ⊆ Icc (0,0) ((n:ℝ),(n:ℝ)) :=
    fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2.le,h.2.2.le⟩
  have int (n : ℕ) : IntegrableOn F (square n) (volume.restrict Q) := by
    rw [IntegrableOn,Measure.restrict_restrict_of_subset (sub n)]
    exact (cont.integrableOn_Icc (μ:=volume)).mono_set (subsetcompact n)
  let J (n : ℕ) := ∫ z in square n, F z
  have grow : Tendsto (fun n : ℕ => (n:ℝ)/4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have ev : ∀ᶠ n : ℕ in atTop, 0 ≤ A/2-(1/4)*J n ∧ A/2-(1/4)*J n ≤ 2*Real.exp (-(n:ℝ)^2/256) := by
    filter_upwards [grow.eventually_gt_atTop X.1,grow.eventually_gt_atTop X.2,eventually_ge_atTop 1] with n a b h
    exact cutoff X Y (by positivity) a b
  have tail := Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (show (0:ℝ)<256 by norm_num))
  have small : Tendsto (fun n : ℕ => A/2-(1/4)*J n) atTop (𝓝 0) :=
    squeeze_zero' (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2) (by simpa [Function.comp_def,neg_div] using tail.const_mul 2)
  have lim : Tendsto J atTop (𝓝 (2*A)) := by
    have h := (tendsto_const_nhds (x:=2*A)).sub (small.const_mul 4)
    simp only [mul_zero,sub_zero] at h
    exact h.congr (fun n => by ring)
  have total := cov.integral_eq_of_tendsto_of_nonneg_ae (2*A)
    (ae_of_all _ (fun z => mul_nonneg (envelope X z).1 (envelope z Y).1)) int
    (by simpa only [Measure.restrict_restrict_of_subset (sub _)] using lim)
  have zero : ∀ z, z ∉ Q → F z = 0 := by
    intro z hz
    have outside : ¬ (positive X ∧ positive z) :=
      fun h => hz ⟨h.2.1.le,h.2.2.le⟩
    change density X z * density z Y = 0
    rw [density,dif_neg outside,zero_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero zero).symm.trans total
end LatticeQuadrantComposition
end

#print axioms LatticeKilledMidpoint.ratio

#print axioms LatticeKilledMidpointTail.truncation

#print axioms LatticeQuadrantConvolution.cutoff

#print axioms LatticeQuadrantComposition.doubling
