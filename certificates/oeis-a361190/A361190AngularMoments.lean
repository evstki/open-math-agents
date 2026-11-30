import A361190RadialLaw

section
namespace LatticeFractionalGrowth
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment LatticeHarmonicProfile
open scoped Topology
noncomputable def weight (q : ℝ) (y : Site) := if good y then (level y)^q else 0

theorem negligible (r : Bool) (x : Site) (hx : good x) {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β)
    (gap : q < 2*β+order) :
    Tendsto (fun n : ℕ => power good r (weight q) n x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := exists_nat_ge q
  let d := min (order/8) ((2*β+order-q)/8)
  let e := d/(q+1)
  let t := order/2-d
  have dp : 0 < d := lt_min (by positivity [order_pos]) (by linarith)
  have d₁ : d ≤ order/8 := min_le_left .. 
  have d₂ : d ≤ (2*β+order-q)/8 := min_le_right ..
  have ep : 0 < e := div_pos dp (by linarith)
  have tp : 0 < t := by dsimp [t]; linarith [order_pos]
  have rel : (1/2+e)*q ≤ -d+t+β := by
    have ee : e*(q+1)=d := div_mul_cancel₀ d (by linarith)
    dsimp [t]; nlinarith
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp (show 2*t<order by dsimp [t]; linarith) r x
  let A := (((m:ℝ)+2)*8)^q
  let J := (1+level x)^m*Real.exp (level x)
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have pos (y : Site) : 0 ≤ weight q y := by
    unfold weight; split <;> first | rfl | exact Real.rpow_nonneg (zero_le_one.trans (LatticeHarmonicLift.size_pos (by assumption))) _
  have pospow (n : ℕ) : 0 ≤ power good r (weight q) n x := by
    have z := power_scale good r 0 (weight q) n x
    simp only [zero_mul] at z; rw [←z]; exact power_mono good r pos n x
  have l := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul (A*C)).add
    ((tendsto_const_nhds (x:=J)).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pospow n) (by positivity)) _ (by simpa only [mul_zero,add_zero] using l)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  have np : 0 < (n:ℝ) := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have split : power good r (weight q) n x ≤ R^q*live good r n x+power good r (beyond R (moment m)) n x := by
    have bd (y : Site) : weight q y ≤ R^q*(if good y then 1 else 0)+beyond R (moment m) y := by
      by_cases gy : good y
      · have one : (1:ℝ) ≤ level y := LatticeHarmonicLift.size_pos gy
        by_cases low : level y ≤ R
        · simpa [weight,beyond,gy,not_lt.mpr low] using Real.rpow_le_rpow (zero_le_one.trans one) low qn
        · have cmp := Real.rpow_le_rpow_of_exponent_le one hm
          rw [Real.rpow_natCast] at cmp
          simp only [weight,moment,beyond,gy,lt_of_not_ge low,and_self,if_true,mul_one]
          linarith [Real.rpow_nonneg rp q]
      · simp [weight,beyond,gy]
    simpa only [power_add,power_scale,live] using power_mono good r bd n x
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have scale : R^q ≤ A*((n:ℝ)^(-d)*(n:ℝ)^t)*(n:ℝ)^β := by
    apply (Real.rpow_le_rpow rp rad qn).trans
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul np.le,
      mul_assoc,←Real.rpow_add np,←Real.rpow_add np]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by linarith only [rel])) ap
  have mass := mul_le_mul_of_nonneg_right scale (bounds good r n x).1
  have inner : R^q*live good r n x ≤ A*C*(n:ℝ)^(-d)*(n:ℝ)^β := by
    apply mass.trans
    have bd := mul_le_mul_of_nonneg_left (hc n hn) (show 0 ≤ A*(n:ℝ)^(-d)*(n:ℝ)^β by positivity)
    linarith only [bd]
  have outer : power good r (beyond R (moment m)) n x ≤ (J/n)*(n:ℝ)^β :=
    (far r x hx m n (by omega) logn).trans (le_mul_of_one_le_right (div_nonneg jp np.le) (Real.one_le_rpow n1 bn))
  apply (div_le_iff₀ (Real.rpow_pos_of_pos np β)).mpr
  change _ ≤ (A*C*(n:ℝ)^(-d)+J/n)*(n:ℝ)^β
  rw [add_mul]; exact split.trans (add_le_add inner outer)
end LatticeFractionalGrowth
end

section
namespace LatticeAngularTaylor
open Real Complex Set Metric
open LatticeHarmonicProfile (falling derivative_size derivative_formula)
noncomputable def jetAt (q : ℝ) (k : ℕ) (w : ℂ) : ℂ := (falling q k:ℂ)*w^((q:ℂ)-k)
variable (q : ℝ)
local notation "jet" => jetAt q
private theorem jet_hasDeriv (k : ℕ) {w : ℂ} (hw : w∈Complex.slitPlane) :
    HasDerivAt (jet k) (jet (k+1) w) w := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (q:ℂ)-k) hw).hasDerivAt.const_mul (falling q k:ℂ)
  convert! h using 1
  unfold jetAt
  simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [sub_add_eq_sub_sub]; ring

noncomputable def quadraticAt (z v : ℂ) := jet 0 z + v*jet 1 z + v^2/2*jet 2 z
local notation "quadratic" => quadraticAt q
private theorem translated_deriv (b w : ℂ) (hw : 0<w.re) :
    HasDerivAt (fun t => quadratic t (b-t)) ((b-w)^2/2*jet 3 w) w := by
  have h := (hasDerivAt_const w b).sub (hasDerivAt_id w)
  have s : w∈Complex.slitPlane := Or.inl hw
  have q := ((jet_hasDeriv q 0 s).add (h.mul (jet_hasDeriv q 1 s))).add
    (((h.pow 2).div_const 2).mul (jet_hasDeriv q 2 s))
  convert! q using 1
  simp; ring

/-- A uniform cubic Taylor bound up to both walls. The step may cross a wedge wall.
It suffices that its disk avoids the imaginary axis, so the complex power stays analytic. -/
theorem local_taylor (hq : 3 ≤ q) (z v : ℂ) (inside : ‖v‖<z.re) :
    ‖(z+v)^(q:ℂ) - quadratic z v‖ ≤
      2*|falling q 3| * (2*‖z‖)^(q-3)*‖v‖^3 := by
  let b := z+v
  let F := fun w => quadratic w (b-w)
  let C := (2*‖v‖)^2/2 * (|falling q 3| * (2*‖z‖)^(q-3))
  have he (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖w-z‖≤‖v‖ := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have re (w : ℂ) (hw : w∈closedBall z ‖v‖) : 0<w.re := by
    have := (Complex.re_le_norm (z-w)).trans ((norm_sub_rev z w) ▸ he w hw)
    simp only [Complex.sub_re] at this; linarith
  have hbound (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖(b-w)^2/2*jet 3 w‖≤C := by
    have hbw : ‖b-w‖≤2*‖v‖ := by
      have t := norm_add_le v (z-w)
      rw [norm_sub_rev z w] at t
      have eq : b-w=v+(z-w) := by dsimp [b]; ring
      rw [eq]; linarith [he w hw]
    have hnorm : ‖w‖≤2*‖z‖ := by
      have t := norm_add_le (w-z) z
      rw [sub_add_cancel] at t
      linarith [he w hw,Complex.re_le_norm z]
    have hh : ‖jet 3 w‖ = |falling q 3| * ‖w‖^(q-3) := by
      have h := derivative_size q 3 (Or.inl (re w hw))
      rw [derivative_formula q 3 (Or.inl (re w hw))] at h
      simpa [jetAt] using h
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hh,C]
    gcongr
  have M := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F)
    (fun w hw => (translated_deriv q b w (re w hw)).differentiableAt)
    (fun w hw => (translated_deriv q b w (re w hw)).deriv ▸ hbound w hw)
    (mem_closedBall_self (norm_nonneg v)) (y:=b) (by simp [b,mem_closedBall,dist_eq_norm])
  have f0 : F z=quadratic z v := by simp [F,b]
  have f1 : F b=b^(q:ℂ) := by simp [F,quadraticAt,jetAt,falling]
  rw [f0,f1] at M
  simpa only [b,add_sub_cancel_left] using (M.trans_eq (by dsimp [C,b]; rw [add_sub_cancel_left]; ring))
private theorem jet_norm (k : ℕ) (z : ℂ) : ‖jet k z‖ = |falling q k| * ‖z‖^(q-k) := by
  simp only [jetAt,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real,
    Complex.norm_real,Real.norm_eq_abs]

private theorem far_term (k : ℕ) (hk : (k:ℝ)≤q) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (ht : 0<x+y) :
    y^k*x^(q-k) ≤ (x+y)^q := by
  calc
    _ ≤ (x+y)^k*(x+y)^(q-k) := by gcongr <;> linarith
    _ = (x+y)^q := by
      rw [←Real.rpow_natCast,←Real.rpow_add ht]; ring_nf

private theorem far_taylor (hq : 3 ≤ q) (z v : ℂ) (large : ‖z‖≤2*‖v‖) (ht : 0<‖z‖+‖v‖) :
    ‖(z+v)^(q:ℂ)-quadratic z v‖ ≤
    (1+|falling q 0|+|falling q 1|+|falling q 2|) * 3^q*‖v‖^q := by
  let t := ‖z‖+‖v‖
  have step0 := far_term q 0 (by simpa using (show 0 ≤ q by linarith)) (norm_nonneg z) (norm_nonneg v) ht
  have step1 := far_term q 1 (by norm_num; linarith [hq]) (norm_nonneg z) (norm_nonneg v) ht
  have step2 := far_term q 2 (by norm_num; linarith [hq]) (norm_nonneg z) (norm_nonneg v) ht
  have j0 : ‖jet 0 z‖ ≤ |falling q 0| * t^q := by
    rw [jet_norm]; gcongr; simpa [t] using step0
  have j1 : ‖v*jet 1 z‖ ≤ |falling q 1| * t^q := by
    rw [norm_mul,jet_norm]
    calc
      _ = |falling q 1| * (‖v‖ * ‖z‖^(q-(1:ℕ))) := by ring
      _ ≤ _ := by gcongr; simpa [t] using step1
  have j2 : ‖v^2/2*jet 2 z‖ ≤ |falling q 2| * t^q := by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,jet_norm]
    calc
      _ ≤ |falling q 2| * (‖v‖^2 * ‖z‖^(q-(2:ℕ))) := by
        calc
          _ ≤ ‖v‖^2 * (|falling q 2| * ‖z‖^(q-((2:ℕ):ℝ))) :=
            mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr
  have base : ‖(z+v)^(q:ℂ)‖≤t^q := by
    rw [Complex.norm_cpow_real]; exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (show 0 ≤ q by linarith)
  have scale : t^q ≤ 3^q*‖v‖^q := by
    rw [←Real.mul_rpow (by norm_num) (norm_nonneg _)]
    apply Real.rpow_le_rpow (by dsimp [t]; positivity) _ (show 0 ≤ q by linarith)
    dsimp [t]; linarith
  calc
    _ ≤ ‖(z+v)^(q:ℂ)‖ + ‖quadratic z v‖ := norm_sub_le .. 
    _ ≤ (1+|falling q 0|+|falling q 1|+|falling q 2|)*t^q := by
      unfold quadraticAt
      linarith only [base,j0,j1,j2,norm_add_le (jet 0 z) (v*jet 1 z),
        norm_add_le (jet 0 z+v*jet 1 z) (v^2/2*jet 2 z)]
    _ ≤ _ := by rw [mul_assoc]; gcongr

noncomputable def smallConstantAt : ℝ := 2*|falling q 3| * (2:ℝ)^(q-3)
noncomputable def largeConstantAt : ℝ := (1+|falling q 0|+|falling q 1|+|falling q 2|) * (3:ℝ)^q

/-- A global expansion, including steps outside the wedge, with integrable powers of the jump. -/
local notation "smallConstant" => smallConstantAt q
local notation "largeConstant" => largeConstantAt q
theorem all_jumps (hq : 3 ≤ q) (z v : ℂ) (hcone : ‖z‖≤2*z.re) (hz : 0<‖z‖) :
    ‖(z+v)^(q:ℂ)-quadratic z v‖ ≤
    smallConstant*‖z‖^(q-3)*‖v‖^3 + largeConstant*‖v‖^q := by
  by_cases h : ‖v‖<z.re
  · have ht := local_taylor q hq z v h
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg _)] at ht
    have b : 0≤largeConstant*‖v‖^q := by unfold largeConstantAt; positivity
    unfold smallConstantAt
    linarith only [b,ht]
  · have far := far_taylor q hq z v (by linarith) (by linarith [norm_nonneg v])
    have b : 0 ≤ smallConstant*‖z‖^(q-3)*‖v‖^3 := by unfold smallConstantAt; positivity
    exact far.trans (le_add_of_nonneg_left b)
end LatticeAngularTaylor
end

section
namespace LatticeAngularSummation
open Real Filter Finset LatticeWalkGreen LatticeHarmonicProfile LatticeHarmonicLift LatticeFixedSiteMoments
open scoped Topology
lemma field_negligible {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β) (gap : q < 2*β+order) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ y, |f y| ≤ C*(LatticeRadialDrift.size y)^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n f x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good false
  have bound (y) : |lift f y| ≤ C*LatticeFractionalGrowth.weight q y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFractionalGrowth.weight,LatticeRadialDrift.size,LatticeGaussian.level] using bd (a,b)
    · simp [lift,gy,LatticeFractionalGrowth.weight]
  have ab (n : ℕ) : |iter n f (i,j)| ≤ C*P (LatticeFractionalGrowth.weight q) n X := by
    have a (y) : (-C)*LatticeFractionalGrowth.weight q y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good false a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good false (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,lifted_iter] at lo hi
    have eq : lift (iter n f) X=iter n f (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeFractionalGrowth.negligible false X (by simp [X,LatticeTiltBarrier.good]) qn bn gap).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n (α:=ℝ)) β),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)

theorem sum_small {f : ℕ → ℝ} {β : ℝ} (bn : 0 ≤ β)
    (h : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^β) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)^(β+1)) atTop (𝓝 0) := by
  let b (j : ℕ) := |(f (j+1)-f j)/(max 1 (j:ℝ))^β|
  have l : Tendsto b atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => |(f (n+1)-f n)/(n:ℝ)^β|) atTop (𝓝 0) by simpa using h.abs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [b]; rw [max_eq_right (by exact_mod_cast hn : 1 ≤ (n:ℝ))]
  have o : Tendsto (fun n : ℕ => |f 0|/(n:ℝ)^(β+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa only [zero_add] using o.add l.cesaro)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have bound (j : ℕ) (hj : j ∈ range n) : |f (j+1)-f j| ≤ (n:ℝ)^β*b j := by
    have jle : (j:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
    have jp : 0 < max 1 (j:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have pj := Real.rpow_pos_of_pos jp β
    have e : |f (j+1)-f j| = (max 1 (j:ℝ))^β*b j := by dsimp [b]; rw [abs_div,abs_of_pos pj]; field_simp
    rw [e]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact Real.rpow_le_rpow jp.le (max_le n1 jle) bn
  have s := Finset.sum_le_sum bound
  rw [←Finset.mul_sum] at s
  have tel := Finset.abs_sum_le_sum_abs (fun j => f (j+1)-f j) (range n)
  rw [Finset.sum_range_sub] at tel
  have a : |f n| ≤ |f 0|+(n:ℝ)^β*(∑ j ∈ range n,b j) := by
    have v := abs_add_le (f 0) (f n-f 0); rw [add_sub_cancel] at v <;> linarith
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Real.rpow_pos_of_pos np _)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos np _)).2
  apply a.trans_eq
  rw [Real.rpow_add_one np.ne']; field_simp [(Real.rpow_pos_of_pos np β).ne']
end LatticeAngularSummation
end

section
namespace LatticeAngularDrift
open Real Complex LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
open LatticeAngularTaylor (quadraticAt jetAt smallConstantAt largeConstantAt)
noncomputable def exponent (j : ℕ) : ℝ := j*order
noncomputable def profileAt (j : ℕ) (w : ℂ) := (w^(exponent j:ℂ)).im
noncomputable def mode (j : ℕ) (x : Site) := profileAt j (z x)
lemma wall (j : ℕ) {w : ℂ} (h : profile w=0) : profileAt j w=0 := by
  have e : w^(order:ℂ)=((w^(order:ℂ)).re:ℂ) := by apply Complex.ext <;> simp [←h,profile]
  simp only [profileAt,exponent,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.cpow_nat_mul]
  rw [e,←Complex.ofReal_pow,Complex.ofReal_im]
private theorem point_add (a b c d : ℝ) : point (a+c) (b+d)=point a b+point c d := by
  apply Complex.ext <;> simp [point] <;> ring

private theorem drift_cancel :
    up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem quadratic_avg (q : ℝ) (w : ℂ) :
    quadraticAt q w up/4+quadraticAt q w down/4+quadraticAt q w leftStep/2=w^(q:ℂ) := by
  have a := drift_cancel.1
  have b := drift_cancel.2
  have j0 : jetAt q 0 w=w^(q:ℂ) := by simp [jetAt,falling]
  unfold quadraticAt
  rw [j0]
  linear_combination (jetAt q 1 w/4)*a+(jetAt q 2 w/8)*b

theorem step_eq (j : ℕ) (x : Site) : T (mode j) x=profileAt j (z x+up)/4+profileAt j (z x+down)/4+profileAt j (z x+leftStep)/2 := by
  rcases x with ⟨i,b⟩
  dsimp only [T,mode,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [←point_add,←point_add,←point_add]
  have wallL (b : ℝ) (hb : 0 ≤ b) : profileAt j (point 0 b)=0 := wall j (wall_values hb).2
  have wallR (a : ℝ) (ha : 0 ≤ a) : profileAt j (point a 0)=0 := wall j (wall_values ha).1
  cases i <;> cases b <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [wallL,wallR]

theorem drift (j : ℕ) (jq : 3 ≤ exponent j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |T (mode j) x-mode j x| ≤ C*(LatticeRadialDrift.size x)^(exponent j-3) := by
  let q := exponent j
  let A := smallConstantAt q
  let B := largeConstantAt q
  have ap : 0 ≤ A := by dsimp [A,smallConstantAt]; positivity
  have bp : 0 ≤ B := by dsimp [B,largeConstantAt]; positivity
  refine ⟨A+B,by positivity,?_⟩; intro x
  let Z := z x
  let r := ‖Z‖
  have cone : r ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ r := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ r at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : r ≤ LatticeRadialDrift.size x := by
    change r ≤ 2 * (((x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1)) / 2) at cone
    dsimp [LatticeRadialDrift.size]; linarith
  let e (v : ℂ) := profileAt j (Z+v)-(quadraticAt q Z v).im
  have b (v : ℂ) (v1 : ‖v‖ ≤ 1) : |e v| ≤ (A+B)*r^(q-3) := by
    have h := LatticeAngularTaylor.all_jumps q jq Z v cone (zero_lt_one.trans_le one)
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) v1 (n:=3))
      (show 0 ≤ A*r^(q-3) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_one (norm_nonneg v) v1 (show 0 ≤ q by linarith)) bp
    have h₃ := mul_le_mul_of_nonneg_left (Real.one_le_rpow one (sub_nonneg.mpr jq)) bp
    have w := (Complex.abs_im_le_norm ((Z+v)^(q:ℂ)-quadraticAt q Z v)).trans h
    change |e v| ≤ A*r^(q-3)*‖v‖^3+B*‖v‖^q at w
    linarith only [w,h₁,h₂,h₃]
  have eq : T (mode j) x-mode j x=e up/4+e down/4+e leftStep/2 := by
    have h := congrArg Complex.im (quadratic_avg q Z)
    simp only [Complex.add_im,Complex.div_ofNat_im] at h
    rw [step_eq]; dsimp only [mode,e,Z,profileAt,q] at h ⊢; linarith only [h]
  rw [eq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg Z) hi (sub_nonneg.mpr jq)) (add_nonneg ap bp))
  have u := LatticeRadialRecursion.units
  linarith only [a,d,b up u.1,b down u.2.1,b leftStep u.2.2]
end LatticeAngularDrift
end

section
namespace LatticeAngularModes
open Real Complex Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularSummation
open scoped Topology

set_option maxHeartbeats 900000 in
theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) :
    Tendsto (fun n : ℕ => iter n (mode (j+1)) x/(n:ℝ)^(exponent j/2)) atTop (𝓝 0) := by
  have one : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have p := order_bounds.1
  have pj : order ≤ exponent j := by dsimp [exponent]; nlinarith [mul_le_mul_of_nonneg_right one order_pos.le]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  let b := exponent j/2-1
  have bn : 0 ≤ b := by dsimp [b]; linarith
  let f := mode (j+1)
  let e (y : Site) := T f y-f y
  obtain ⟨C,_,bd⟩ := drift (j+1) (by rw [succ]; linarith)
  have small := field_negligible (q:=exponent (j+1)-3) (β:=b) (by rw [succ]; linarith) bn
    (by rw [succ]; dsimp [b]; linarith) (f:=e) bd x
  have d : Tendsto (fun n : ℕ => (iter (n+1) f x-iter n f x)/(n:ℝ)^b) atTop (𝓝 0) := by
    apply small.congr; intro n
    have eq : T f=fun y => f y+e y := by funext y; dsimp [e]; ring
    rw [←congrFun (iterate_step n f) x,eq,iter_add]; ring
  simpa only [show b+1=exponent j/2 by dsimp [b]; ring] using sum_small (f:=fun n => iter n f x) bn d

lemma power_im (w : ℂ) (j : ℕ) :
    |(w^(j+1)).im| ≤ (j+1:ℝ)*‖w‖^j*|w.im| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (n:=j+1),Complex.mul_im]
    have a := abs_add_le ((w^(j+1)).re*w.im) ((w^(j+1)).im*w.re)
    rw [abs_mul,abs_mul] at a
    have t1 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (w^(j+1))) (abs_nonneg w.im)
    rw [norm_pow] at t1
    have t2 := mul_le_mul ih (Complex.abs_re_le_norm w) (abs_nonneg w.re)
      (by positivity)
    push_cast
    simp only [pow_succ ‖w‖ j] at t1 ⊢
    nlinarith only [a,t1,t2]

noncomputable def angular (j : ℕ) (y : Site) := mode (j+1) y/u y
lemma polar_form (j : ℕ) (y : Site) : angular j y =
    ‖z y‖^(exponent j)*(Real.sin ((z y).arg*exponent (j+1))/Real.sin ((z y).arg*order)) := by
  have zp : 0 < ‖z y‖ := by
    apply norm_pos_iff.mpr; intro h
    have h₁ := congrArg Complex.re h
    simp [z,point] at h₁
    linarith [Nat.cast_nonneg y.1 (α:=ℝ),Nat.cast_nonneg y.2 (α:=ℝ)]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  unfold angular mode profileAt u
  rw [Complex.cpow_ofReal_im,polar,succ,Real.rpow_add zp]
  field_simp [(Real.rpow_pos_of_pos zp order).ne']
lemma bound (j : ℕ) (y : Site) : |angular j y| ≤ (j+1:ℝ)*(LatticeRadialDrift.size y)^(exponent j) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive_inside (by positivity) (by positivity)
  have rep : mode (j+1) y = (w^(j+1)).im := by
    unfold mode profileAt exponent; push_cast; rw [←Complex.cpow_nat_mul]; push_cast; rfl
  have hi : ‖z y‖ ≤ LatticeRadialDrift.size y := by
    have v := point_margin (show (0:ℝ) ≤ y.1+1 by positivity) (show (0:ℝ) ≤ y.2+1 by positivity)
    change ‖z y‖ ≤ 2 * (((y.1 : ℝ) + 1 + ((y.2 : ℝ) + 1)) / 2) at v
    dsimp [LatticeRadialDrift.size]; linarith
  have transfer : ‖w‖^j ≤ (LatticeRadialDrift.size y)^(exponent j) := by
    dsimp only [w]; rw [Complex.norm_cpow_real,←Real.rpow_mul_natCast (norm_nonneg _)]
    rw [exponent,mul_comm (j:ℝ)]; exact Real.rpow_le_rpow (norm_nonneg _) hi (by positivity [order_pos])
  rw [angular,abs_div,abs_of_pos up,rep]
  apply (div_le_iff₀ up).2
  have a := power_im w j
  change |(w^(j+1)).im| ≤ _*|u y| at a
  rw [abs_of_pos up] at a
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left transfer (by positivity)) up.le)

theorem doob {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (j : ℕ) (hj : 1 ≤ j) (x : Site) :
    Tendsto (fun n : ℕ => iter n (fun y => H y*angular j y) x/(n:ℝ)^(exponent j/2)/H x) atTop (𝓝 0) := by
  obtain ⟨_,D,dp,bd⟩ := hm
  let e (y : Site) := (H y-u y)*angular j y
  have sig : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  have err (y : Site) : |e y| ≤ (12*D*(j+1:ℝ))*LatticeRadialDrift.size y^(3+exponent j) := by
    obtain ⟨i,k⟩ := y
    let s := LatticeRadialDrift.size (i,k)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    have b := (bd (i,k)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i k) dp)
    change |H (i,k)-u (i,k)| ≤ D*(12*s^3) at b
    have h := mul_le_mul b (bound j (i,k)) (abs_nonneg _) (by positivity)
    dsimp only [e]; rw [abs_mul,Real.rpow_add sp,Real.rpow_ofNat]
    dsimp only [s] at b h; linarith only [h]
  have small := field_negligible (q:=3+exponent j) (β:=exponent j/2) (by linarith) (by linarith)
    (by linarith [order_bounds.1]) err x
  have eq : (fun y => H y*angular j y) = fun y => e y+mode (j+1) y := by
    funext y; have up : 0 < u y := positive_inside (by positivity) (by positivity)
    dsimp only [e,angular]; field_simp [up.ne']; ring
  simp_rw [eq,iter_add,add_div]
  simpa [add_div] using (small.add (killed j hj x)).div_const (H x)
end LatticeAngularModes
end

section
namespace LatticeAngularRescale
open Real Complex LatticeHarmonicProfile LatticeAngularTaylor
open scoped ComplexConjugate
lemma relative (p : ℝ) (z v : ℂ) (hz : z ≠ 0) :
    quadraticAt p z v=z^(p:ℂ)*(1+(p:ℂ)*(v/z)+(p:ℂ)*((p:ℂ)-1)/2*(v/z)^2) := by
  have b : z*jetAt p 1 z=(p:ℂ)*z^(p:ℂ) := by
    have eq := Complex.cpow_add (x:=z) (y:=(p:ℂ)-1) (z:=1) hz
    simp only [sub_add_cancel,Complex.cpow_one] at eq
    simp only [jetAt,falling,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one]
    rw [eq]; ring
  have c : z^2*jetAt p 2 z=(p:ℂ)*((p:ℂ)-1)*z^(p:ℂ) := by
    have eq := Complex.cpow_add ((p:ℂ)-2) 2 hz
    rw [sub_add_cancel,Complex.cpow_ofNat] at eq
    simp only [jetAt,falling,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [eq]; ring
  simp only [quadraticAt,show jetAt p 0 z=z^(p:ℂ) by simp [jetAt,falling]]
  field_simp
  linear_combination 2*z*v*b+v^2*c
lemma rescale (p : ℝ) (k : ℕ) (z v : ℂ) (hz : z ≠ 0) :
    (Complex.normSq (z+v):ℂ)^k*quadraticAt p z v =
    ((Complex.normSq z:ℂ)^k*z^(p:ℂ))*LatticeRadialPolynomial.product (p:ℂ) k (v/z) (conj (v/z)) := by
  have split : z+v=z*(1+v/z) := by field_simp
  have q : (Complex.normSq (z+v):ℂ)=(Complex.normSq z:ℂ)*((1+v/z)*(1+conj (v/z))) := by
    conv_lhs => rw [split,Complex.normSq_mul,Complex.ofReal_mul]
    rw [←Complex.mul_conj (1+v/z)]; simp
  rw [relative p z v hz,q,mul_pow,LatticeRadialPolynomial.product]; ring
end LatticeAngularRescale
end

section
namespace LatticeMixedJet
open Real Complex LatticeAngularTaylor
open scoped ComplexConjugate
noncomputable def value (p : ℝ) (k : ℕ) (z : ℂ) := (Complex.normSq z:ℂ)^k*z^(p:ℂ)
noncomputable def approx (p : ℝ) (k : ℕ) (z v : ℂ) :=
  value p k z*LatticeRadialPolynomial.jet (p:ℂ) k (v/z) (conj (v/z))

theorem error (p : ℝ) (hp : 3 ≤ p) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z v : ℂ), 1 ≤ ‖z‖ → ‖z‖ ≤ 2*z.re → ‖v‖ ≤ 1 →
    ‖value p k (z+v)-approx p k z v‖ ≤ C*‖z‖^(2*(k:ℝ)+p-3) := by
  obtain ⟨D,dp,hD⟩ := LatticeRadialPolynomial.error (p:ℂ) k
  let A := smallConstantAt p+largeConstantAt p
  have sm : 0 ≤ smallConstantAt p := by unfold smallConstantAt; positivity
  have bg : 0 ≤ largeConstantAt p := by unfold largeConstantAt; positivity
  have ap : 0 ≤ A := add_nonneg sm bg
  refine ⟨(2:ℝ)^(2*k)*A+D,by positivity,?_⟩
  intro z v one cone v1
  let r := ‖z‖
  have rp : 0 < r := zero_lt_one.trans_le one
  have nz := norm_pos_iff.mp rp
  have scale : ‖v/z‖ ≤ 1/r := by rw [norm_div]; exact div_le_div_of_nonneg_right v1 rp.le
  have small := hD (v/z) (conj (v/z)) scale (by simpa using scale) ((div_le_one rp).mpr one)
  have h := LatticeAngularTaylor.all_jumps p hp z v cone rp
  have q : ‖(z+v)^(p:ℂ)-quadraticAt p z v‖ ≤ A*r^(p-3) := by
    have a := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) v1 (n:=3))
      (show 0 ≤ smallConstantAt p*r^(p-3) by positivity)
    have b := mul_le_mul_of_nonneg_left (Real.rpow_le_one (norm_nonneg v) v1 (by linarith : 0 ≤ p)) bg
    have c := mul_le_mul_of_nonneg_left (Real.one_le_rpow one (sub_nonneg.mpr hp)) bg
    change _ ≤ smallConstantAt p*r^(p-3)*‖v‖^3+largeConstantAt p*‖v‖^p at h
    dsimp only [A]; linarith only [h,a,b,c]
  let c := (Complex.normSq (z+v):ℂ)^k
  have cn : ‖c‖ ≤ ((2:ℝ)*r)^(2*k) := by
    dsimp [c]; rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ..).trans (by linarith only [v1,one,show r=‖z‖ from rfl])) _
  have main : ‖value p k z‖ = r^(2*k)*r^p := by
    dsimp [value]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul,Complex.norm_cpow_real]
  have eq : value p k (z+v)-approx p k z v =
      c*((z+v)^(p:ℂ)-quadraticAt p z v)+value p k z*
        (LatticeRadialPolynomial.product (p:ℂ) k (v/z) (conj (v/z))-
          LatticeRadialPolynomial.jet (p:ℂ) k (v/z) (conj (v/z))) := by
    have f := LatticeAngularRescale.rescale p k z v nz
    change c*quadraticAt p z v=value p k z*_ at f
    unfold approx; change c*_ - _ = _
    rw [mul_sub,mul_sub,←f]; ring
  rw [eq]; apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,main]
  apply (add_le_add (mul_le_mul cn q (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left small (by positivity))).trans_eq
  have sc : r^(2*(k:ℝ)+p-3)=r^(2*k)*r^p/r^3 := by
    rw [Real.rpow_sub rp,Real.rpow_add rp,Real.rpow_ofNat,←Real.rpow_natCast r (2*k)]
    push_cast; rfl
  rw [sc,Real.rpow_sub rp,Real.rpow_ofNat,mul_pow]
  field_simp
end LatticeMixedJet
end

section
namespace LatticeMixedDrift
open Real Complex LatticeDiscreteProfile LatticeWalkGreen LatticeHarmonicProfile LatticeMixedJet LatticeRadialJet
open LatticeAngularDrift (exponent profileAt wall)
open scoped ComplexConjugate
noncomputable def radial (j k : ℕ) (x : Site) := (value (exponent j) k (z x)).im
noncomputable def factor (j k : ℕ) : ℝ := (k+1:ℝ)*(exponent j+(k+1:ℝ))/2

lemma mean (j k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    average (approx (exponent j) (k+1) z) = value (exponent j) (k+1) z+(factor j k:ℂ)*value (exponent j) k z := by
  have linear (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  unfold approx; rw [linear,LatticeRadialJetAverage.mean,Complex.mul_conj]
  have nz : (Complex.normSq z:ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
  dsimp only [value,factor]; push_cast; rw [pow_succ]; field_simp

lemma radial_step (j k : ℕ) (x : Site) : T (radial j k) x = (average (fun v => value (exponent j) k (z x+v))).im := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have repr (w : ℂ) : (value (exponent j) k w).im=Complex.normSq w^k*profileAt j w := by
    simp [value,←Complex.ofReal_pow,Complex.mul_im,profileAt]
  let F (w : ℂ) := (value (exponent j) k w).im
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [F,repr,wall j (wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [F,repr,wall j (wall_values ha).1]
  obtain ⟨i,l⟩ := x
  simp only [average,Complex.add_im,Complex.div_ofNat_im]
  change T (fun y => F (z y)) (i,l)=F (z (i,l)+up)/4+F (z (i,l)+down)/4+F (z (i,l)+leftStep)/2
  dsimp only [T,z,up,down,leftStep,Prod.fst,Prod.snd]; rw [add,add,add]
  cases i <;> cases l <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

theorem drift (j k : ℕ) (jq : 3 ≤ exponent j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
    |T (radial j (k+1)) x-radial j (k+1) x-factor j k*radial j k x| ≤ C*(LatticeRadialDrift.size x)^(2*((k:ℝ)+1)+exponent j-3) := by
  obtain ⟨C,cp,err⟩ := LatticeMixedJet.error (exponent j) jq (k+1)
  refine ⟨C,cp,?_⟩; intro x
  let Z := z x
  have cone : ‖Z‖ ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ ‖Z‖ := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : ‖Z‖ ≤ LatticeRadialDrift.size x := by
    change _ ≤ 2 * ((((x.1:ℝ)+1) + ((x.2:ℝ)+1)) / 2) at cone
    dsimp [LatticeRadialDrift.size]; linarith
  let e (v : ℂ) := (value (exponent j) (k+1) (Z+v)-approx (exponent j) (k+1) Z v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖Z‖^(2*((k:ℝ)+1)+exponent j-3) := (Complex.abs_im_le_norm _).trans (by simpa only [Nat.cast_succ] using err Z v one cone hv)
  have defeq : T (radial j (k+1)) x - radial j (k+1) x - factor j k*radial j k x = e up/4+e down/4+e leftStep/2 := by
    have μ := congrArg Complex.im (mean j k Z (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at μ
    rw [radial_step]; simp only [radial,average,Complex.add_im,Complex.div_ofNat_im,e,Complex.sub_im]
    dsimp only [Z] at μ ⊢; linarith only [μ]
  rw [defeq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg Z) hi (by linarith [Nat.cast_nonneg k (α:=ℝ)] : 0 ≤ 2*((k:ℝ)+1)+exponent j-3)) cp)
  linarith only [a,d,b up LatticeRadialRecursion.units.1,b down LatticeRadialRecursion.units.2.1,b leftStep LatticeRadialRecursion.units.2.2]
end LatticeMixedDrift
end

section
namespace LatticeMixedModes
open Real Complex Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularSummation
open LatticeAngularModes (angular)
open LatticeMixedDrift (radial factor)
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem killed (j : ℕ) (hj : 1 ≤ j) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (radial (j+1) k) x/(n:ℝ)^((k:ℝ)+exponent j/2)) atTop (𝓝 0) := by
  have sp : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  have succ : exponent (j+1)=exponent j+order := by dsimp [exponent]; push_cast; ring
  induction k with
  | zero =>
    have eq : radial (j+1) 0 = mode (j+1) := by funext y; simp [radial,LatticeMixedJet.value,mode,profileAt]
    simpa only [eq,Nat.cast_zero,zero_add] using LatticeAngularModes.killed j hj x
  | succ k ih =>
    let f := radial (j+1) (k+1)
    let g := radial (j+1) k
    let c := factor (j+1) k
    let b := (k:ℝ)+exponent j/2
    let e (y : Site) := T f y-f y-c*g y
    have bn : 0 ≤ b := by dsimp [b]; positivity
    obtain ⟨C,_,bd⟩ := LatticeMixedDrift.drift (j+1) k (by rw [succ]; linarith [order_bounds.1])
    have small := field_negligible (q:=2*((k:ℝ)+1)+exponent (j+1)-3) (β:=b)
      (by rw [succ]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) bn
      (by rw [succ]; dsimp [b]; linarith) (f:=e) bd x
    have eq : T f=fun y => (f y+c*g y)+e y := by funext y; dsimp [e]; ring
    have d : Tendsto (fun n : ℕ => (iter (n+1) f x-iter n f x)/(n:ℝ)^b) atTop (𝓝 0) := by
      have l := (ih.const_mul c).add small
      simp only [mul_zero,zero_add] at l
      apply l.congr; intro n
      rw [←congrFun (iterate_step n f) x,eq,iter_add,iter_add,iter_smul]
      dsimp [b,g]; ring
    simpa only [Nat.cast_succ,show b+1=(k:ℝ)+1+exponent j/2 by dsimp [b]; ring] using sum_small (f:=fun n => iter n f x) bn d

theorem doob {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => iter n (fun y => H y*(Complex.normSq (z y)^k*angular j y)) x/
      (n:ℝ)^((k:ℝ)+exponent j/2)/H x) atTop (𝓝 0) := by
  obtain ⟨_,D,dp,bd⟩ := hm
  let e (y : Site) := (H y-u y)*(Complex.normSq (z y)^k*angular j y)
  have sig : 0 ≤ exponent j := by dsimp [exponent]; positivity [order_pos]
  let q := 3+(2*(k:ℝ)+exponent j)
  have err (y : Site) : |e y| ≤ (12*D*(j+1:ℝ))*LatticeRadialDrift.size y^q := by
    obtain ⟨i,l⟩ := y
    let s := LatticeRadialDrift.size (i,l)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    have b := (bd (i,l)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i l) dp)
    change |H (i,l)-u (i,l)| ≤ D*(12*s^3) at b
    have sm : ‖z (i,l)‖ ≤ s := by
      have v := point_margin (show (0:ℝ) ≤ i+1 by positivity) (show (0:ℝ) ≤ l+1 by positivity)
      change ‖z (i,l)‖ ≤ 2 * (((i : ℝ) + 1 + ((l : ℝ) + 1)) / 2) at v
      dsimp [s,LatticeRadialDrift.size]; linarith
    have pr := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sm (2*k)) (LatticeAngularModes.bound j (i,l)) (abs_nonneg _) (pow_nonneg sp.le _)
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
    funext y; have up : 0 < u y := positive_inside (by positivity) (by positivity)
    have repr : radial (j+1) k y=Complex.normSq (z y)^k*mode (j+1) y := by
      simp [radial,LatticeMixedJet.value,mode,profileAt,←Complex.ofReal_pow,Complex.mul_im]
    rw [repr]; dsimp only [e,angular]; field_simp [up.ne']; ring
  simp_rw [eq,iter_add,add_div]
  simpa [add_div,b] using (small.add (killed j hj x k)).div_const (H x)
end LatticeMixedModes
end

section
namespace LatticeAngularStatistics
open Real Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeAngularDrift LatticeAngularModes
open scoped Topology
noncomputable def squared (n : ℕ) (y : Site) := Complex.normSq (z y)/(n:ℝ)
noncomputable def angle (y : Site) := (z y).arg*order
noncomputable def harmonic (j : ℕ) (y : Site) := Real.sin ((j+1:ℝ)*angle y)/Real.sin (angle y)

lemma angular_eq (j : ℕ) (y : Site) : angular j y = ‖z y‖^(exponent j)*harmonic j y := by
  rw [polar_form]; unfold harmonic angle exponent; push_cast; ring_nf

lemma harmonic_bound (j : ℕ) (y : Site) : |harmonic j y| ≤ (j+1:ℝ) := by
  let w := (z y)^(order:ℂ)
  have up : 0 < u y := positive_inside (by positivity) (by positivity)
  have zp : 0 < ‖z y‖ := by
    apply norm_pos_iff.mpr; intro h
    have v := congrArg Complex.re h
    simp [z,point] at v; linarith [Nat.cast_nonneg y.1 (α:=ℝ),Nat.cast_nonneg y.2 (α:=ℝ)]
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

theorem statistics {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized false H)
    (j : ℕ) (hj : 1 ≤ j) (k : ℕ) (x : Site) :
    Tendsto (fun n : ℕ => iter n (fun y => H y*(squared n y^((k:ℝ)+exponent j/2)*harmonic j y)) x/H x)
      atTop (𝓝 0) := by
  apply (LatticeMixedModes.doob hp hm j hj k x).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0 < (n:ℝ) := by positivity
  let a := (k:ℝ)+exponent j/2
  have eq (y : Site) : squared n y^a=(Complex.normSq (z y)^k*‖z y‖^(exponent j))/(n:ℝ)^a := by
    have rp : 0 < Complex.normSq (z y) := by
      apply Complex.normSq_pos.mpr; intro h
      have v := congrArg Complex.re h
      simp [z,point] at v; linarith [Nat.cast_nonneg y.1 (α:=ℝ),Nat.cast_nonneg y.2 (α:=ℝ)]
    rw [squared,Real.div_rpow rp.le np.le]
    congr 1
    dsimp only [a]; rw [Real.rpow_add rp,Real.rpow_natCast]
    congr 1
    rw [Complex.normSq_eq_norm_sq,←Real.rpow_natCast ‖z y‖ 2,←Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have f : (fun y => H y*(squared n y^a*harmonic j y)) =
      fun y => ((n:ℝ)^a)⁻¹*(H y*(Complex.normSq (z y)^k*angular j y)) := by
    funext y; rw [eq,angular_eq]; ring
  change _ = iter n (fun y => H y*(squared n y^a*harmonic j y)) x/H x
  rw [f,iter_smul]; dsimp [a]; ring
end LatticeAngularStatistics
end

section
namespace LatticeAngularDensity
open Real MeasureTheory Set
open scoped ENNReal
noncomputable def density (θ : ℝ) := 2/π*(sin θ)^2
noncomputable def kernel (j : ℕ) (θ : ℝ) := sin ((j+1:ℝ)*θ)/sin θ
noncomputable def law : Measure ℝ := (volume.restrict (Ioc 0 π)).withDensity (fun θ => ENNReal.ofReal (density θ))
lemma nn (θ : ℝ) : 0 ≤ density θ := by dsimp [density]; positivity
lemma integral (f : ℝ → ℝ) : (∫ θ,f θ ∂law)=∫ θ in (0:ℝ)..π, density θ*f θ := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (f_meas:= by unfold density; fun_prop)
    (ae_of_all _ (fun θ => ENNReal.ofReal_lt_top)) f,intervalIntegral.integral_of_le pi_pos.le]
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]
lemma integral_one : (∫ θ in (0:ℝ)..π,density θ)=1 := by
  simp [density,intervalIntegral.integral_const_mul,integral_sin_sq]
instance : IsProbabilityMeasure law := by
  have h := integral (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,integral_one,Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩
lemma cos_integral (j : ℕ) (hj : 0 < j) : (∫ θ in (0:ℝ)..π,cos ((j:ℝ)*θ))=0 := by
  have e := intervalIntegral.mul_integral_comp_mul_left (f:=cos) (a:=0) (b:=π) (j:ℝ)
  rw [integral_cos,mul_zero,sin_zero,sub_zero,Real.sin_nat_mul_pi] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hj.ne')
theorem angular_integral (j : ℕ) (hj : 1 ≤ j) : (∫ θ,kernel j θ ∂law)=0 := by
  have eq (θ : ℝ) : density θ*kernel j θ = (1/π)*(cos ((j:ℝ)*θ)-cos (((j+2:ℕ):ℝ)*θ)) := by
    have trig := two_mul_sin_mul_sin ((j+1:ℝ)*θ) θ
    rw [show (j+1:ℝ)*θ-θ=(j:ℝ)*θ by ring,show (j+1:ℝ)*θ+θ=((j+2:ℕ):ℝ)*θ by push_cast; ring] at trig
    rw [←trig]; unfold density kernel
    by_cases h : sin θ=0
    · simp [h]
    · field_simp
  rw [integral]; simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    cos_integral _ (by omega),cos_integral _ (by omega)]
  ring
end LatticeAngularDensity
end

#print axioms LatticeFractionalGrowth.negligible

#print axioms LatticeAngularTaylor.all_jumps

#print axioms LatticeAngularModes.polar_form

#print axioms LatticeAngularModes.doob

#print axioms LatticeMixedDrift.drift

#print axioms LatticeMixedModes.killed

#print axioms LatticeMixedModes.doob

#print axioms LatticeAngularStatistics.statistics

#print axioms LatticeAngularDensity.angular_integral
