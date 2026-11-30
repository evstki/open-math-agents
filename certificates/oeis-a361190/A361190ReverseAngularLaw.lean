import A361190ReverseRadialLaw

section
namespace LatticeReverseAngularModes
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualGreen LatticeDualBarrier
open LatticeWalkGreen (Site)
open LatticeDualGeometry (z)
open LatticeAngularDrift (exponent)
open LatticeReverseMixedStep
open LatticeReverseMoments (prefixSum pref_diff err)
open LatticeMixedDrift (factor)
open scoped Topology
lemma base_ideal (j : ℕ) (x : Site) : ideal j 0 x=radial j 0 x := by
  have lin (m : ℂ) (f : ℂ → ℂ) : LatticeRadialJet.average (fun v => m*f v)=m*LatticeRadialJet.average f := by unfold LatticeRadialJet.average; ring
  unfold ideal radial LatticeMixedJet.approx; rw [lin,LatticeRadialJetAverage.mean]; simp

theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (radial (j+1) k) x/(n:ℝ)^((k:ℝ)+exponent j/2)) atTop (𝓝 0) := by
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have o : order ≤ exponent j := by dsimp [exponent]; nlinarith [order_pos]
  have suc : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  have pos : 1 ≤ exponent j/2 := by linarith [order_bounds.1]
  have hp : 3 ≤ exponent (j+1) := by linarith [order_bounds.1]
  have total (k : ℕ) := LatticeReverseMixedError.accumulated (j+1) k hp
    (by rw [suc]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) ((k:ℝ)+exponent j/2)
    (by linarith [Nat.cast_nonneg k (α:=ℝ)]) (by rw [suc]; ring) x
  induction k with
  | zero =>
    let f := radial (j+1) 0
    have e : op f=f+err (j+1) 0 := by
      funext y; change R (radial (j+1) 0) y=_
      rw [drift,base_ideal]; simp [f,err,add_assoc]
    have a : Tendsto (fun n : ℕ => f x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
    have w := total 0
    simp only [Nat.cast_zero,zero_add] at w ⊢
    change Tendsto (fun n : ℕ => (op^n) f x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0)
    change Tendsto (fun n : ℕ => prefixSum x (err (j+1) 0) n/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) at w
    simp_rw [LatticeReverseMoments.telescope e,add_div]
    simpa only [zero_add] using a.add w
  | succ k ih =>
    let f := radial (j+1) (k+1)
    let P := prefixSum x (radial (j+1) k)
    let b := (k:ℝ)+exponent j/2
    have b0 : 0 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg k (α:=ℝ)]
    have den : ((k+1:ℕ):ℝ)+exponent j/2=b+1 := by dsimp [b]; push_cast; ring
    have d := LatticeAngularSummation.sum_small (f:=P) (β:=b) b0 (by simpa only [P,pref_diff] using ih)
    have bulk := d.const_mul (factor (j+1) k)
    have wall := total (k+1)
    rw [den] at wall ⊢
    have a : Tendsto (fun n : ℕ => f x/(n:ℝ)^(b+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
    have l := (a.add bulk).add wall
    simp only [mul_zero,zero_add] at l
    apply l.congr; intro n; rw [LatticeReverseMoments.expand]
    change f x/_ + factor (j+1) k*(P n/_) + prefixSum x (err (j+1) (k+1)) n/_ = _
    dsimp only [f,P]; ring
end LatticeReverseAngularModes
end

section
namespace LatticeReverseAngularDoob
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen LatticeDualGreen
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent profileAt)
open LatticeReverseMixedStep (radial)
open LatticeReverseGrowth (field_negligible)
open LatticeReverseAngularModes (killed)
open LatticeAngularModes (power_im)
open scoped Topology
lemma positive (y : Site) : 0 < u y := positive_inside (by positivity)
  (by linarith [LatticeDualCoordinates.ordinate_pos y.2,Nat.cast_nonneg (α:=ℝ) y.2])
noncomputable def mode (j : ℕ) (y : Site) := profileAt j (z y)
noncomputable def angular (j : ℕ) (y : Site) := mode (j+1) y/u y
lemma polar_form (j : ℕ) (y : Site) : angular j y =
    ‖z y‖^(exponent j)*(Real.sin ((z y).arg*exponent (j+1))/Real.sin ((z y).arg*order)) := by
  have zp : 0 < ‖z y‖ := zero_lt_one.trans_le (LatticeDualGeometry.geom y).1
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  unfold angular mode profileAt u
  rw [Complex.cpow_ofReal_im,polar,succ,Real.rpow_add zp]
  field_simp [(Real.rpow_pos_of_pos zp order).ne']
lemma bound (j : ℕ) (y : Site) : |angular j y| ≤ (j+1:ℝ)*(LatticeRadialDrift.size y)^(exponent j) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive y
  have rep : mode (j+1) y = (w^(j+1)).im := by
    unfold mode profileAt exponent; push_cast; rw [←Complex.cpow_nat_mul]; push_cast; rfl
  have hi := LatticeReverseMixedStep.size_bound y
  have transfer : ‖w‖^j ≤ (LatticeRadialDrift.size y)^(exponent j) := by
    dsimp only [w]; rw [Complex.norm_cpow_real,←Real.rpow_mul_natCast (norm_nonneg _)]
    rw [exponent,mul_comm (j:ℝ)]; exact Real.rpow_le_rpow (norm_nonneg _) hi (by positivity [order_pos])
  rw [angular,abs_div,abs_of_pos up,rep]
  apply (div_le_iff₀ up).2
  have a := power_im w j
  change |(w^(j+1)).im| ≤ _*|u y| at a
  rw [abs_of_pos up] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left transfer (by positivity)) up.le)

theorem doob {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) (fun y => H y*(Complex.normSq (z y)^k*angular j y)) x/
      (n:ℝ)^((k:ℝ)+exponent j/2)/H x) atTop (𝓝 0) := by
  obtain ⟨_,D,dp,bd⟩ := hm
  let e (y : Site) := (H y-u y)*(Complex.normSq (z y)^k*angular j y)
  have sig : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  let q := 3+(2*(k:ℝ)+exponent j)
  have err (y : Site) : |e y| ≤ (12*D*(j+1:ℝ))*LatticeRadialDrift.size y^q := by
    obtain ⟨i,l⟩ := y
    let s := LatticeRadialDrift.size (i,l)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    have b := (bd (i,l)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound true i l) dp)
    change |H (i,l)-u (i,l)| ≤ D*(12*s^3) at b
    have sm : ‖z (i,l)‖ ≤ s := LatticeReverseMixedStep.size_bound _
    have pr := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sm (2*k)) (bound j (i,l)) (abs_nonneg _) (pow_nonneg sp.le _)
    have h := mul_le_mul b pr (mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _)) (by positivity)
    dsimp only [e]; rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),Complex.normSq_eq_norm_sq,←pow_mul]
    change _ ≤ _*s^q
    dsimp only [q]; rw [Real.rpow_add sp,Real.rpow_ofNat,Real.rpow_add sp,
      show s^(2*(k:ℝ))=s^(2*k) by rw [←Real.rpow_natCast s (2*k)]; push_cast; rfl]
    change _ ≤ _ * (s^3*(s^(2*k)*s^(exponent j)))
    change _ ≤ D*(12*s^3)*(s^(2*k)*((j+1:ℝ)*s^(exponent j))) at h
    linarith only [h]
  let b := (k:ℝ)+exponent j/2
  have small := field_negligible (q:=q) (β:=b) (by dsimp [q]; positivity) (by dsimp [b]; positivity)
    (by dsimp [q,b]; linarith [order_bounds.1]) err x
  have eq : (fun y => H y*(Complex.normSq (z y)^k*angular j y)) = fun y => e y+radial (j+1) k y := by
    funext y; have up : 0 < u y := positive y
    have repr : radial (j+1) k y=Complex.normSq (z y)^k*mode (j+1) y := by
      simp [radial,LatticeMixedJet.value,mode,profileAt,←Complex.ofReal_pow,Complex.mul_im]
    rw [repr]; dsimp only [e,angular]; field_simp [up.ne']; ring
  have split (n : ℕ) : (op^n) (fun y => e y+radial (j+1) k y) x = (op^n) e x+(op^n) (radial (j+1) k) x := by
    change (op^n) (e+radial (j+1) k) x=_; rw [map_add,Pi.add_apply]
  simp_rw [eq,split,add_div]
  simpa [add_div,b] using (small.add (killed j hj x k)).div_const (H x)
end LatticeReverseAngularDoob
end

section
namespace LatticeReverseAngularStatistics
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen LatticeDualGreen LatticeReverseAngularDoob
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent profileAt)
open LatticeAngularModes (power_im)
open scoped Topology
noncomputable def squared (n : ℕ) (y : Site) := Complex.normSq (z y)/(n:ℝ)
noncomputable def angle (y : Site) := (z y).arg*order
noncomputable def harmonic (j : ℕ) (y : Site) := Real.sin ((j+1:ℝ)*angle y)/Real.sin (angle y)

lemma angular_eq (j : ℕ) (y : Site) : angular j y = ‖z y‖^(exponent j)*harmonic j y := by
  rw [polar_form]; unfold harmonic angle exponent; push_cast; ring_nf

lemma harmonic_bound (j : ℕ) (y : Site) : |harmonic j y| ≤ (j+1:ℝ) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive y
  have zp : 0 < ‖z y‖ := zero_lt_one.trans_le (LatticeDualGeometry.geom y).1
  have rp := Real.rpow_pos_of_pos zp (exponent j)
  have rep : mode (j+1) y=(w^(j+1)).im := by
    unfold mode profileAt exponent; push_cast; rw [←Complex.cpow_nat_mul]; push_cast; rfl
  have h := power_im w j
  rw [←rep] at h
  change |mode (j+1) y| ≤ _*|u y| at h
  rw [abs_of_pos up] at h
  have r : ‖w‖^j=‖z y‖^(exponent j) := by
    dsimp only [w]; rw [Complex.norm_cpow_real,←Real.rpow_mul_natCast (norm_nonneg _),exponent,mul_comm order]
  rw [r] at h
  have b : |angular j y| ≤ (j+1:ℝ)*‖z y‖^(exponent j) := by
    rw [angular,abs_div,abs_of_pos up]; exact (div_le_iff₀ up).2 h
  rw [angular_eq,abs_mul,abs_of_pos rp,mul_comm (j+1:ℝ)] at b
  exact (mul_le_mul_iff_right₀ rp).mp b

theorem statistics {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) (fun y => H y*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y)) x/H x)
      atTop (𝓝 0) := by
  apply (LatticeReverseAngularDoob.doob hp hm j hj k x).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0 < (n:ℝ) := by positivity
  let a := (k:ℝ)+exponent j/2
  have eq (y : Site) : squared n y^a=(Complex.normSq (z y)^k*‖z y‖^(exponent j))/(n:ℝ)^a := by
    have rp := Complex.normSq_pos.mpr (norm_pos_iff.mp (zero_lt_one.trans_le (LatticeDualGeometry.geom y).1))
    rw [squared,Real.div_rpow rp.le np.le]
    congr 1
    dsimp only [a]; rw [Real.rpow_add rp,Real.rpow_natCast]
    congr 1
    rw [Complex.normSq_eq_norm_sq,←Real.rpow_natCast ‖z y‖ 2,←Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have f : (fun y => H y*(squared n y^a*harmonic j y)) =
      fun y => ((n:ℝ)^a)⁻¹*(H y*(Complex.normSq (z y)^k*angular j y)) := by
    funext y; rw [eq,angular_eq]; ring
  change _ = (op^n) (fun y => H y*(squared n y^a*harmonic j y)) x/H x
  rw [f]
  change _ = (op^n) (((n:ℝ)^a)⁻¹ • (fun y => H y*(Complex.normSq (z y)^k*angular j y))) x/H x
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; dsimp [a]; ring
end LatticeReverseAngularStatistics
end

section
namespace LatticeReverseAngularWeightedLaw
open Real Filter MeasureTheory LatticeWalkGreen LatticeReverseRadialLaw LatticeReverseAngularStatistics LatticeHarmonicProfile LatticeAngularDrift
open scoped ENNReal Topology
noncomputable def expect (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) := (LatticeDualGreen.op^n) (fun y => H y*f y) x/H x
lemma additive (H : Field) (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y+g y)=expect H x n f+expect H x n g := by
  unfold expect; simp_rw [mul_add]; change (LatticeDualGreen.op^n) ((fun y => H y*f y)+(fun y => H y*g y)) x/H x=_
  rw [map_add,Pi.add_apply,add_div]
lemma scale (H : Field) (x : Site) (n : ℕ) (f : Site → ℝ) (c : ℝ) :
    expect H x n (fun y => c*f y)=c*expect H x n f := by
  unfold expect; simp_rw [mul_left_comm _ c]
  change (LatticeDualGreen.op^n) (c • (fun y => H y*f y)) x/H x=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; ring
lemma monotone {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) {f g : Site → ℝ} (h : ∀ y,f y ≤ g y) :
    expect H x n f ≤ expect H x n g :=
  div_le_div_of_nonneg_right (LatticeReverseOccupation.powmono n (fun y => mul_le_mul_of_nonneg_left (h y) (hp y).le) x) (hp x).le
lemma unit {H : Field} (hp : ∀ x,0 < H x) (hm : ∀ x,LatticeDualBarrier.R H x=H x) (x : Site) (n : ℕ) :
    expect H x n (fun _ => 1) = 1 := by
  letI := probability hp hm x n
  simpa [expect] using (integral_law H hp x n (fun _ => 1)).symm
noncomputable def measure (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw (fun y => H y*w y) (squared n) n x
lemma integ (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) (g : ℝ → ℝ) :
    Integrable g (measure H x n w) := (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
lemma support (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : ∀ᵐ s ∂measure H x n w,0 ≤ s :=
  Measure.ae_smul_measure (LatticeReverseRadialLaw.raw_nn _ _ (fun y => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) {w : Site → ℝ} (nn : ∀ y,0 ≤ w y) (g : ℝ → ℝ) :
    (∫ s,g s ∂measure H x n w) = expect H x n (fun y => w y*g (squared n y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => mul_nonneg (hp y).le (nn y))]
  unfold expect; simp_rw [mul_assoc]; ring
noncomputable def finite (H : Field) (x : Site) (n : ℕ) (w : Site → ℝ) : FiniteMeasure ℝ :=
  ⟨measure H x n w, (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).1 (integ H x n w (fun _ => 1))⟩

open LatticeAngularWeightedLaw (baseline)
noncomputable def tilt (j m : ℕ) (c : ℝ) (n : ℕ) (y : Site) :=
  baseline j m (squared n y) + c*(squared n y^(exponent j/2)*harmonic j y)

lemma tilt_one (j m : ℕ) (hm : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (y : Site) :
    1 ≤ tilt j m c n y := by
  let s := squared n y
  let a := exponent j/2
  have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  have bp : 0 ≤ s^(2*m) := pow_nonneg sn _
  have bd : s^a ≤ 1+s^(2*m) := by
    rcases le_total s 1 with h|h
    · linarith [Real.rpow_le_one sn h an]
    · have u := Real.rpow_le_rpow_of_exponent_le h hm
      rw [Real.rpow_natCast] at u; linarith
  have u := mul_le_mul bd (harmonic_bound j y) (abs_nonneg _) (by linarith)
  have v := mul_le_mul_of_nonneg_right hc (abs_nonneg (s^a*harmonic j y))
  have e := neg_abs_le (c*(s^a*harmonic j y))
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at e
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg sn a)] at v
  change 1 ≤ (j+2:ℝ)*(1+s^(2*m))+c*(s^a*harmonic j y)
  nlinarith only [bp,u,v,e]
end LatticeReverseAngularWeightedLaw
end

section
namespace LatticeReverseTiltMoments
open Real Filter MeasureTheory LatticeWalkGreen LatticeCosineTransform
open LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift LatticeReverseRadialLaw LatticeAllRadialMoments
open scoped Topology ENNReal
lemma plain {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => expect H x n (fun y => squared n y^k)) atTop (𝓝 (coefficient k)) := by
  apply (LatticeReverseDoobMoments.moments hp hm x k).congr
  intro n
  exact (moment_formula hp x n k).symm.trans (integral_law H hp x n (fun s => s^k))
open LatticeTiltMoments (limitMoment)
open LatticeAngularWeightedLaw (baseline)
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ => moment (measure H x n (tilt j m c n)) k) atTop (𝓝 (limitMoment j m k)) := by
  have e := ((plain hp hm x k).add (plain hp hm x (k+2*m))).const_mul (j+2:ℝ)
  have a := (statistics hp hm j hj k x).const_mul c
  have l := e.add a
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro n
  have nn := fun y => zero_le_one.trans (tilt_one j m hm' c hc n y)
  rw [moment,LatticeReverseAngularWeightedLaw.integral hp _ _ nn]
  have eq : (fun y => tilt j m c n y*squared n y^k) = fun y =>
      (j+2:ℝ)*(squared n y^k+squared n y^(k+2*m))+
      c*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y) := by
    funext y; dsimp only [tilt,baseline]; rw [pow_add]
    have sn : 0 ≤ squared n y := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    have id : squared n y^((k:ℝ)+exponent j/2)=squared n y^k*squared n y^(exponent j/2) := by
      rw [Real.rpow_add_of_nonneg sn (Nat.cast_nonneg _) (show 0 ≤ exponent j/2 by dsimp [exponent]; positivity [LatticeHarmonicProfile.order_pos]),Real.rpow_natCast]
    rw [id]; ring
  rw [eq,additive,scale,scale,additive]
  rfl
lemma nonzero {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) :
    finite H x n (tilt j m c n) ≠ 0 := by
  have low := tilt_one j m hm' c hc n
  have a := monotone hp x n low
  rw [unit hp hm.1] at a
  intro e
  have h := LatticeFiniteMomentLimit.mass (finite H x n (tilt j m c n))
  have z : ((finite H x n (tilt j m c n)).mass:ℝ)=0 := by rw [e]; simp
  rw [z] at h
  change (∫ s,s^0 ∂measure H x n (tilt j m c n))=0 at h
  rw [LatticeReverseAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (low y))] at h
  simp only [pow_zero,mul_one] at h; linarith
end LatticeReverseTiltMoments

end

section
namespace LatticeReverseTiltWeak
open Real Filter MeasureTheory LatticeWalkGreen LatticeAngularDrift LatticeAllRadialMoments
open LatticeCosineTransform LatticeReverseAngularWeightedLaw LatticeReverseTiltMoments LatticeRadialSupport
open scoped Topology ENNReal
open LatticeTiltWeak (reference moment_ref ref_int)
open LatticeTiltMoments (limitMoment tail)
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm' : exponent j/2 ≤ (2*m:ℕ)) (c : ℝ) (hc : |c| ≤ 1) :
    Tendsto (fun n => finite H x n (tilt j m c n)) atTop (𝓝 (reference j m)) := by
  have non : reference j m ≠ 0 := by
    intro h; have e := moment_ref j m 0
    rw [h,moment] at e; simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure] at e
    have u : 0 < limitMoment j m 0 := by unfold limitMoment; positivity [LatticeRadialFactorials.cpos 0,LatticeRadialFactorials.cpos (0+2*m)]
    exact u.ne e
  apply LatticeFiniteMomentLimit.weak _ _ (nonzero hp hm x j m hm' c hc) non
    (fun n k => integ ..) (ref_int j m) (fun n => support ..)
  · exact (withDensity_absolutelyContinuous target _).ae_le target_nn
  · intro k; rw [moment_ref]; exact weighted hp hm x j hj m hm' c hc k
  · intro t; simp_rw [moment_ref]; exact tail j m t
end LatticeReverseTiltWeak
end

section
namespace LatticeReverseAngularRadialTests
open MeasureTheory Filter Real LatticeWalkGreen LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift
open scoped Topology BoundedContinuousFunction
open LatticeAngularWeightedLaw (baseline)
theorem weighted {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y))) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := exists_nat_ge (exponent j/2)
  have b : exponent j/2 ≤ (2*m:ℕ) := h.trans (by exact_mod_cast (show m ≤ 2*m by omega))
  have lim (c : ℝ) (hc : |c| ≤ 1) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (LatticeReverseTiltWeak.weak hp hm x j hj m b c hc) f
  have diff := (lim 1 (by norm_num)).sub (lim 0 (by norm_num))
  rw [sub_self] at diff
  apply diff.congr; intro n
  have eq (c : ℝ) (hc : |c| ≤ 1) :
      (∫ s,f s ∂(finite H x n (tilt j m c n) : Measure ℝ)) =
      expect H x n (fun y => baseline j m (squared n y)*f (squared n y)) +
      c*expect H x n (fun y => (squared n y^(exponent j/2)*harmonic j y)*f (squared n y)) := by
    rw [show (finite H x n (tilt j m c n) : Measure ℝ) = measure H x n (tilt j m c n) by rfl,
      LatticeReverseAngularWeightedLaw.integral hp x n (fun y => zero_le_one.trans (tilt_one j m b c hc n y))]
    simp only [tilt,add_mul,mul_assoc,additive,scale]
  rw [eq _ (by norm_num),eq _ (by norm_num)]; ring
end LatticeReverseAngularRadialTests
end

section
namespace LatticeReverseAngularUnweighted
open MeasureTheory Filter Real Set LatticeWalkGreen LatticeReverseAngularWeightedLaw LatticeReverseAngularStatistics LatticeAngularDrift LatticeHarmonicProfile LatticeRadialSupport LatticeReverseRadialLaw
open scoped Topology BoundedContinuousFunction
open LatticeAngularUnweighted (cutoff)
lemma indicator_mean {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (d : ℝ) :
    expect H x n (fun y => (Iic d).indicator (fun _ => (1:ℝ)) (squared n y)) = (law H x n).real (Iic d) := by
  rw [←integral_indicator_one measurableSet_Iic]
  exact (integral_law H hp x n _).symm
lemma difference {H : Field} (x : Site) (n : ℕ) (f g : Site → ℝ) :
    expect H x n (fun y => f y-g y)=expect H x n f-expect H x n g := by
  have eq : (fun y => f y-g y) = fun y => f y + (-1)*g y := by funext y; ring
  rw [eq,additive,scale]; ring
lemma abs_bound {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (f g : Site → ℝ) (h : ∀ y, |f y| ≤ g y) :
    |expect H x n f| ≤ expect H x n g := by
  have l := monotone hp x n (f:=fun y => (-1)*g y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1])
  rw [scale] at l
  exact abs_le.mpr ⟨by linarith,monotone hp x n (fun y => (abs_le.mp (h y)).2)⟩

theorem tests {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (j : ℕ) (hj : 1 ≤ j) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => harmonic j y*f (squared n y))) atTop (𝓝 0) := by
  let a := exponent j/2
  have an : 0 ≤ a := by dsimp [a,exponent]; positivity [order_pos]
  let K := (j+1:ℝ)*‖f‖
  have kn : 0 ≤ K := by dsimp [K]; positivity
  apply Metric.tendsto_nhds.mpr; intro ε he
  obtain ⟨d,dp,small⟩ := LatticeGammaOrigin.small (ε:=ε/(2*(K+1))) (by positivity)
  let F := cutoff f dp an
  let u (n : ℕ) (y : Site) := harmonic j y*f (squared n y)
  let v (n : ℕ) (y : Site) := (squared n y^a*harmonic j y)*F (squared n y)
  have err (n : ℕ) : |expect H x n (u n)-expect H x n (v n)| ≤ K*(law H x n).real (Iic d) := by
    rw [←difference,←indicator_mean hp,←scale]
    apply abs_bound hp
    intro y
    let s := squared n y
    have sn : 0 ≤ s := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)
    change |harmonic j y*f s - (s^a*harmonic j y)*(f s/(max d s)^a)| ≤ K*(Iic d).indicator (fun _ => (1:ℝ)) s
    by_cases low : s ≤ d
    · rw [max_eq_left low,indicator_of_mem (show s ∈ Iic d from low),mul_one]
      have m := Real.rpow_le_rpow sn low an
      have pos := Real.rpow_pos_of_pos dp a
      have m' := (div_le_one pos).mpr m
      have ab : |1-s^a/d^a| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [div_nonneg (Real.rpow_nonneg sn a) pos.le]
      rw [show harmonic j y*f s-(s^a*harmonic j y)*(f s/d^a)=harmonic j y*f s*(1-s^a/d^a) by ring,abs_mul,abs_mul]
      have z := mul_le_mul (harmonic_bound j y) (f.norm_coe_le_norm s) (abs_nonneg (f s)) (by positivity)
      exact (mul_le_mul_of_nonneg_left ab (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (by simpa using z)
    · rw [max_eq_right (le_of_not_ge low),indicator_of_notMem (show s ∉ Iic d from low),mul_zero]
      have sp := Real.rpow_pos_of_pos (dp.trans (lt_of_not_ge low)) a
      field_simp [sp.ne']; ring_nf; simp
  have prob := LatticeReverseRadialLaw.within_radius_squared hp hm x d
  have p : Tendsto (fun n => (law H x n).real (Iic d)) atTop (𝓝 (target.real (Iic d))) := by
    letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
    exact (ENNReal.tendsto_toReal (measure_ne_top target _)).comp prob
  have w := LatticeReverseAngularRadialTests.weighted hp hm x j hj F
  have big := (p.const_mul K).add w.abs
  have e : K*target.real (Iic d)+|0|<ε := by
    rw [abs_zero,add_zero]; apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small.le kn)
    rw [←mul_div_assoc]; apply (div_lt_iff₀ (by positivity)).2; nlinarith [mul_nonneg he.le kn]
  filter_upwards [big.eventually_lt_const e] with n hn
  rw [Real.dist_eq,sub_zero]
  change K*(law H x n).real (Iic d)+|expect H x n (v n)|<ε at hn
  change |expect H x n (u n)| < ε
  have t := abs_add_le (expect H x n (u n)-expect H x n (v n)) (expect H x n (v n))
  rw [sub_add_cancel] at t
  linarith only [err n,hn,t]
end LatticeReverseAngularUnweighted
end

section
namespace LatticeReverseAngleRange
open Real Set MeasureTheory LatticeHarmonicProfile LatticeDualGeometry LatticeReverseAngularStatistics LatticeWalkGreen
theorem site (y : Site) : angle y ∈ Icc 0 π := by
  let a := (y.1:ℝ)+1
  let b := LatticeDualCoordinates.ordinate y.2
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; linarith [LatticeDualCoordinates.ordinate_pos y.2,Nat.cast_nonneg (α:=ℝ) y.2]
  have re : 0 < (z y).re := by change 0 < (a+b)/2; positivity
  have ang : (z y).arg = arctan (sqrt 2*a/(a+b)) := by
    have lo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re)
    have hi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)
    rw [←Real.arctan_tan lo hi,Complex.tan_arg]
    congr 1
    change sqrt 2*a/2/((a+b)/2)=_
    field_simp
  have upper : (z y).arg ≤ theta := by
    rw [ang]; apply Real.arctan_strictMono.monotone
    apply (div_le_iff₀ (add_pos ap bp)).2; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) bp.le]
  have lower : 0 ≤ (z y).arg := by rw [ang]; apply Real.arctan_nonneg.mpr; positivity
  exact ⟨mul_nonneg lower order_pos.le,order_angle ▸ mul_le_mul_of_nonneg_right upper order_pos.le⟩
end LatticeReverseAngleRange
end

section
namespace LatticeReverseAngularPolynomialTests
open Real Filter Set MeasureTheory Polynomial Polynomial.Chebyshev LatticeWalkGreen LatticeReverseAngularStatistics LatticeRadialSupport
open LatticeReverseAngularWeightedLaw LatticeDualGeometry LatticeHarmonicProfile LatticeChebyshevSpan
open scoped Topology BoundedContinuousFunction
open LatticeAngularPolynomialTests (value int_val basis_kernel basis_mean)
lemma basis_site (j : ℕ) (y : Site) : value (basis j) (angle y) = harmonic j y := by
  apply basis_kernel
  intro h
  have p : 0 < u y := LatticeReverseAngularDoob.positive y
  rw [u,polar,show sin ((z y).arg*order)=0 from h,mul_zero] at p
  exact (lt_irrefl _ p)
theorem factor {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (f : ℝ →ᵇ ℝ) (p : ℝ[X]) :
    Tendsto (fun n => expect H x n (fun y => value p (angle y)*f (squared n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  apply LatticeChebyshevSpan.spans (P:=fun p => Tendsto (fun n => expect H x n (fun y => value p (angle y)*f (squared n y)))
      atTop (𝓝 ((∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)))) _ _ _ p
  · intro a b la lb
    have e (θ : ℝ) : value (a+b) θ = value a θ + value b θ := by simp [value]
    simp_rw [e,add_mul,additive,integral_add (int_val a) (int_val b),add_mul]
    exact la.add lb
  · intro c a la
    have e (θ : ℝ) : value (C c*a) θ = c*value a θ := by simp [value]
    simp_rw [e,mul_assoc,scale,integral_const_mul,mul_assoc]
    exact la.const_mul c
  · intro j
    cases j with
    | zero =>
      have e (θ : ℝ) : value (basis 0) θ=1 := by simp [value,basis]
      simp_rw [e,one_mul]; simp only [integral_const,probReal_univ,one_smul,one_mul]
      have r := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (LatticeReverseRadialLaw.weak hp hm x) f
      apply r.congr; intro n
      exact LatticeReverseRadialLaw.integral_law H hp x n f
    | succ j =>
      simp_rw [basis_site,basis_mean (j+1) (by omega),zero_mul]
      exact LatticeReverseAngularUnweighted.tests hp hm x _ (by omega) f
end LatticeReverseAngularPolynomialTests
end

section
namespace LatticeReverseJointTests
open Real Filter Set MeasureTheory Polynomial LatticeWalkGreen LatticeReverseAngularStatistics LatticeRadialSupport
open LatticeReverseAngularWeightedLaw LatticeReverseAngularPolynomialTests
open scoped Topology BoundedContinuousFunction
open LatticeAngularPolynomialTests (value int_val)
lemma constant {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (n : ℕ) (c : ℝ) :
    expect H x n (fun _ => c) = c := by simpa [unit hp hm.1] using scale H x n (fun _ => 1) c

theorem factor {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (f g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => expect H x n (fun y => g (angle y)*f (squared n y))) atTop
      (𝓝 ((∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target))) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  apply Metric.tendsto_nhds.mpr; intro ε he
  let δ := ε/(4*(1+‖f‖))
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,close⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun r => g (arccos r))
    ((g.continuous.comp continuous_arccos).continuousOn) δ dp
  have pointwise (θ : ℝ) (h : θ ∈ Icc 0 π) : |g θ-value p θ| ≤ δ := by
    have b := close (cos θ) ⟨neg_one_le_cos _,cos_le_one _⟩
    rw [Real.arccos_cos h.1 h.2,abs_sub_comm] at b; exact b.le
  have e (n : ℕ) : |expect H x n (fun y => g (angle y)*f (squared n y)) -
      expect H x n (fun y => value p (angle y)*f (squared n y))| ≤ δ*‖f‖ := by
    rw [←LatticeReverseAngularUnweighted.difference,←constant hp hm x n (δ*‖f‖)]
    apply LatticeReverseAngularUnweighted.abs_bound hp; intro y
    rw [←sub_mul,abs_mul]
    exact mul_le_mul (pointwise _ (LatticeReverseAngleRange.site y)) (f.norm_coe_le_norm _) (abs_nonneg _) dp.le
  have b : |(∫ θ,g θ ∂LatticeAngularDensity.law)-(∫ θ,value p θ ∂LatticeAngularDensity.law)| ≤ δ := by
    rw [←integral_sub (BoundedContinuousFunction.integrable LatticeAngularDensity.law g) (int_val p)]
    have w := norm_integral_le_of_norm_le_const (f:=fun θ => g θ-value p θ)
      (LatticeAngleRange.candidate.mono (fun y hy => pointwise y hy))
    simpa using w
  have bf : |∫ s,f s ∂target| ≤ ‖f‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=target) (f:=fun s => f s) (ae_of_all _ fun s => f.norm_coe_le_norm s))
  let A := (∫ θ,g θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  let B := (∫ θ,value p θ ∂LatticeAngularDensity.law)*(∫ s,f s ∂target)
  have lim := LatticeReverseAngularPolynomialTests.factor hp hm x f p
  have ab : |B-A| ≤ δ*‖f‖ := by
    dsimp [A,B]; rw [←sub_mul,abs_mul,abs_sub_comm (∫ θ,value p θ ∂LatticeAngularDensity.law)]
    exact mul_le_mul b bf (abs_nonneg _) dp.le
  have de : δ*(4*(1+‖f‖))=ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  let u := expect H x n (fun y => g (angle y)*f (squared n y))
  let v := expect H x n (fun y => value p (angle y)*f (squared n y))
  change |v-B| < ε/4 at hn
  change |u-A| < ε
  have r : |u-v| ≤ δ*‖f‖ := e n
  nlinarith only [abs_sub_le u v A,abs_sub_le v B A,ab,hn,r,de,dp,he]
end LatticeReverseJointTests
end

section
namespace LatticeReverseAngularLimit
open MeasureTheory Filter LatticeWalkGreen LatticeReverseRadialLaw LatticeReverseAngularStatistics LatticeRadialSupport LatticeReverseAngularWeightedLaw
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable def measure (H : Field) (x : Site) (n : ℕ) : Measure ℝ := ENNReal.ofReal (1/H x) • raw H angle n x
lemma integral {H : Field} (hp : ∀ y,0 < H y) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ θ,g θ ∂measure H x n)=expect H x n (fun y => g (angle y)) := by
  rw [measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,
    integral_raw _ (fun y => (hp y).le)]; unfold expect; ring
noncomputable def endpoint {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := by
  refine ⟨measure H x n,⟨?_⟩⟩
  have h := integral hp x n (fun _ => 1)
  rw [unit hp hm.1] at h
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h
open LatticeAngularLimit (limit)
theorem weak {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) :
    Tendsto (endpoint hp hm x) atTop (𝓝 limit) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro g
  have l := LatticeReverseJointTests.factor hp hm x 1 g
  have one (s : ℝ) : (1 : ℝ →ᵇ ℝ) s = 1 := rfl
  simp only [one,mul_one,integral_const,probReal_univ,one_smul] at l
  apply l.congr; intro n; exact (integral hp x n g).symm

theorem cdf {H : Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (a : ℝ) :
    Tendsto (fun n => measure H x n (Set.Iic a)) atTop (𝓝 (LatticeAngularDensity.law (Set.Iic a))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (weak hp hm x)
  change LatticeAngularDensity.law (frontier (Set.Iic a))=0
  rw [frontier_Iic]; unfold LatticeAngularDensity.law
  exact withDensity_absolutelyContinuous _ _ (measure_singleton a)
end LatticeReverseAngularLimit
end

#print axioms LatticeReverseAngularModes.killed

#print axioms LatticeReverseAngularStatistics.statistics

#print axioms LatticeReverseJointTests.factor

#print axioms LatticeReverseAngularLimit.weak

#print axioms LatticeReverseAngularLimit.cdf
