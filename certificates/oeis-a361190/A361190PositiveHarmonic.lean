import Mathlib

/-! Positive discrete harmonic functions for the original and embedded walks of OEIS A361190. The harmonic test function follows the method of Denisov and Wachtel, arXiv:1110.1254. -/

namespace LatticeBlockDistribution
open Finset

noncomputable def mass (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1:ℝ)*(1/4:ℝ)^(p.1+1)*(1/2:ℝ)^p.2

theorem nonneg (p : ℕ × ℕ) : 0 ≤ mass p := by unfold mass; positivity

end LatticeBlockDistribution

/-! Dirichlet harmonic profile for the covariance-normalized wedge of A361190.
The horizontal complex axis is the image of the j-axis. -/
namespace LatticeHarmonicProfile
open Real Complex Filter Set InnerProductSpace
open scoped Topology

noncomputable def theta : ℝ := Real.arctan (Real.sqrt 2)
noncomputable def order : ℝ := Real.pi/theta
noncomputable def point (h j : ℝ) : ℂ := ⟨(h+j)/2,Real.sqrt 2*h/2⟩
noncomputable def profile (z : ℂ) : ℝ := (z ^ (order:ℂ)).im

theorem theta_pos : 0<theta := Real.arctan_pos.mpr (by positivity)
theorem order_pos : 0<order := div_pos Real.pi_pos theta_pos
theorem order_angle : theta*order=Real.pi := by unfold order; field_simp [theta_pos.ne']

theorem order_bounds : 3<order ∧ order<4 := by
  have lo : Real.pi/4<theta := by
    rw [←Real.arctan_one]; apply Real.arctan_strictMono; exact Real.one_lt_sqrt_two
  have hi : theta<Real.pi/3 := by
    rw [←Real.arctan_sqrt_three]; apply Real.arctan_strictMono; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨(lt_div_iff₀ theta_pos).mpr (by linarith),(div_lt_iff₀ theta_pos).mpr (by linarith)⟩

theorem polar (z : ℂ) : profile z=‖z‖^order*Real.sin (z.arg*order) := Complex.cpow_ofReal_im ..

theorem analytic_power {z : ℂ} (hz : z∈Complex.slitPlane) :
    AnalyticAt ℂ (fun w : ℂ => w^(order:ℂ)) z := by
  apply DifferentiableOn.analyticOnNhd (s := Complex.slitPlane) _ Complex.isOpen_slitPlane z hz
  intro w hw
  exact ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt).differentiableWithinAt

theorem harmonic_extension {z : ℂ} (hz : 0<z.re) : HarmonicAt profile z :=
  (analytic_power (Or.inl hz)).harmonicAt_im

theorem homogeneity (z : ℂ) {r : ℝ} (hr : 0<r) :
    profile ((r:ℂ)*z)=r^order*profile z := by
  rw [polar,polar,Complex.arg_real_mul _ hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _),mul_assoc]

private theorem angle_of_point {h j : ℝ} (hp : 0<h+j) :
    (point h j).arg=Real.arctan (Real.sqrt 2*h/(h+j)) := by
  have hRe : 0<(point h j).re := by change 0<(h+j)/2; positivity
  have ha := Complex.tan_arg (point h j)
  have lo := (Complex.neg_pi_div_two_lt_arg_iff).2 (Or.inl hRe)
  have hi := (Complex.arg_lt_pi_div_two_iff).2 (Or.inl hRe)
  rw [← Real.arctan_tan lo hi,ha]
  congr 1
  change Real.sqrt 2*h/2/((h+j)/2)=_
  field_simp [hp.ne']

theorem positive_inside {h j : ℝ} (hh : 0<h) (hj : 0<j) : 0<profile (point h j) := by
  have hp : 0<h+j := by linarith
  have argp : 0<(point h j).arg := by rw [angle_of_point hp]; apply Real.arctan_pos.mpr; positivity
  have argu : (point h j).arg<theta := by
    rw [angle_of_point hp]; apply Real.arctan_strictMono
    apply (div_lt_iff₀ hp).2; nlinarith [mul_pos (by positivity : 0<Real.sqrt 2) hj]
  have hn : point h j ≠ 0 := by
    intro he; simpa [he] using argp
  rw [polar]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos argp order_pos) (order_angle ▸ mul_lt_mul_of_pos_right argu order_pos))

theorem wall_values {t : ℝ} (ht : 0≤t) : profile (point t 0)=0 ∧ profile (point 0 t)=0 := by
  rcases ht.eq_or_lt with v|v
  · subst t
    have e : point 0 0=0 := by apply Complex.ext <;> simp [point]
    simp [e,polar]
  have a := angle_of_point (h:=t) (j:=0) (by simpa)
  have b := angle_of_point (h:=0) (j:=t) (by simpa)
  simp [v.ne',theta] at a b
  constructor
  · rw [polar,a,←show theta=Real.arctan (Real.sqrt 2) by rfl, order_angle,Real.sin_pi,mul_zero]
  · rw [polar,b]; simp

noncomputable def falling (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => falling s n * (s-n)

/-- Exact derivatives throughout the slit plane, including across both nonzero walls. -/
theorem derivative_formula (s : ℝ) (k : ℕ) {z : ℂ} (hz : z∈Complex.slitPlane) :
    iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) z =
      (falling s k:ℂ) * z^((s:ℂ)-k) := by
  induction k generalizing z with
  | zero => simp [falling]
  | succ k ih =>
    have e : iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) =ᶠ[𝓝 z]
        (fun w : ℂ => (falling s k:ℂ)*w^((s:ℂ)-k)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,
      ((Complex.hasStrictDerivAt_cpow_const (c:=(s:ℂ)-k) hz).hasDerivAt.const_mul (falling s k:ℂ)).deriv]
    simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [sub_add_eq_sub_sub]; ring

theorem derivative_size (s : ℝ) (k : ℕ) {z : ℂ} (hz : z∈Complex.slitPlane) :
    ‖iteratedDeriv k (fun w : ℂ => w^(s:ℂ)) z‖ = |falling s k| * ‖z‖^(s-k) := by
  rw [derivative_formula s k hz,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real]
  simp
end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex Set Metric

noncomputable def jet (k : ℕ) (w : ℂ) : ℂ := (falling order k:ℂ)*w^((order:ℂ)-k)
private theorem jet_hasDeriv (k : ℕ) {w : ℂ} (hw : w∈Complex.slitPlane) :
    HasDerivAt (jet k) (jet (k+1) w) w := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (order:ℂ)-k) hw).hasDerivAt.const_mul (falling order k:ℂ)
  convert! h using 1
  unfold jet
  simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [sub_add_eq_sub_sub]; ring

noncomputable def quadratic (z v : ℂ) := jet 0 z + v*jet 1 z + v^2/2*jet 2 z
private theorem translated_deriv (b w : ℂ) (hw : 0<w.re) :
    HasDerivAt (fun t => quadratic t (b-t)) ((b-w)^2/2*jet 3 w) w := by
  have h := (hasDerivAt_const w b).sub (hasDerivAt_id w)
  have s : w∈Complex.slitPlane := Or.inl hw
  have q := ((jet_hasDeriv 0 s).add (h.mul (jet_hasDeriv 1 s))).add
    (((h.pow 2).div_const 2).mul (jet_hasDeriv 2 s))
  convert! q using 1
  simp; ring

/-- A uniform cubic Taylor bound up to both walls. The step may cross a wedge wall.
It suffices that its disk avoids the imaginary axis, so the complex power stays analytic. -/
theorem local_taylor (z v : ℂ) (inside : ‖v‖<z.re) :
    ‖(z+v)^(order:ℂ) - quadratic z v‖ ≤
      2*|falling order 3| * (2*‖z‖)^(order-3)*‖v‖^3 := by
  let b := z+v
  let F := fun w => quadratic w (b-w)
  let C := (2*‖v‖)^2/2 * (|falling order 3| * (2*‖z‖)^(order-3))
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
    have hh : ‖jet 3 w‖ = |falling order 3| * ‖w‖^(order-3) := by
      have h := derivative_size order 3 (Or.inl (re w hw))
      rw [derivative_formula order 3 (Or.inl (re w hw))] at h
      simpa [jet] using h
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hh,C]
    gcongr
    exact sub_nonneg.mpr order_bounds.1.le
  have M := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F)
    (fun w hw => (translated_deriv b w (re w hw)).differentiableAt)
    (fun w hw => (translated_deriv b w (re w hw)).deriv ▸ hbound w hw)
    (mem_closedBall_self (norm_nonneg v)) (y:=b) (by simp [b,mem_closedBall,dist_eq_norm])
  have f0 : F z=quadratic z v := by simp [F,b]
  have f1 : F b=b^(order:ℂ) := by simp [F,quadratic,jet,falling]
  rw [f0,f1] at M
  simpa only [b,add_sub_cancel_left] using (M.trans_eq (by dsimp [C,b]; rw [add_sub_cancel_left]; ring))
end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex Filter LatticeBlockDistribution

private theorem jet_norm (k : ℕ) (z : ℂ) : ‖jet k z‖ = |falling order k| * ‖z‖^(order-k) := by
  simp only [jet,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real,
    Complex.norm_real,Real.norm_eq_abs]

private theorem far_term (k : ℕ) (hk : (k:ℝ)≤order) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (ht : 0<x+y) :
    y^k*x^(order-k) ≤ (x+y)^order := by
  calc
    _ ≤ (x+y)^k*(x+y)^(order-k) := by gcongr <;> linarith
    _ = (x+y)^order := by
      rw [←Real.rpow_natCast,←Real.rpow_add ht]; ring_nf

private theorem far_taylor (z v : ℂ) (large : ‖z‖≤2*‖v‖) (ht : 0<‖z‖+‖v‖) :
    ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤
    (1+|falling order 0|+|falling order 1|+|falling order 2|) * 3^order*‖v‖^order := by
  let t := ‖z‖+‖v‖
  have step0 := far_term 0 (by simpa using order_pos.le) (norm_nonneg z) (norm_nonneg v) ht
  have step1 := far_term 1 (by norm_num; linarith [order_bounds.1]) (norm_nonneg z) (norm_nonneg v) ht
  have step2 := far_term 2 (by norm_num; linarith [order_bounds.1]) (norm_nonneg z) (norm_nonneg v) ht
  have j0 : ‖jet 0 z‖ ≤ |falling order 0| * t^order := by
    rw [jet_norm]; gcongr; simpa [t] using step0
  have j1 : ‖v*jet 1 z‖ ≤ |falling order 1| * t^order := by
    rw [norm_mul,jet_norm]
    calc
      _ = |falling order 1| * (‖v‖ * ‖z‖^(order-(1:ℕ))) := by ring
      _ ≤ _ := by gcongr; simpa [t] using step1
  have j2 : ‖v^2/2*jet 2 z‖ ≤ |falling order 2| * t^order := by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,jet_norm]
    calc
      _ ≤ |falling order 2| * (‖v‖^2 * ‖z‖^(order-(2:ℕ))) := by
        calc
          _ ≤ ‖v‖^2 * (|falling order 2| * ‖z‖^(order-((2:ℕ):ℝ))) :=
            mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr
  have base : ‖(z+v)^(order:ℂ)‖≤t^order := by
    rw [Complex.norm_cpow_real]; exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) order_pos.le
  have scale : t^order ≤ 3^order*‖v‖^order := by
    rw [←Real.mul_rpow (by norm_num) (norm_nonneg _)]
    apply Real.rpow_le_rpow (by dsimp [t]; positivity) _ order_pos.le
    dsimp [t]; linarith
  calc
    _ ≤ ‖(z+v)^(order:ℂ)‖ + ‖quadratic z v‖ := norm_sub_le .. 
    _ ≤ (1+|falling order 0|+|falling order 1|+|falling order 2|)*t^order := by
      unfold quadratic
      linarith only [base,j0,j1,j2,norm_add_le (jet 0 z) (v*jet 1 z),
        norm_add_le (jet 0 z+v*jet 1 z) (v^2/2*jet 2 z)]
    _ ≤ _ := by rw [mul_assoc]; gcongr

noncomputable def smallConstant := 2*|falling order 3| * (2:ℝ)^(order-3)
noncomputable def largeConstant := (1+|falling order 0|+|falling order 1|+|falling order 2|) * (3:ℝ)^order

/-- A global expansion, including steps outside the wedge, with integrable powers of the jump. -/
theorem all_jumps (z v : ℂ) (hcone : ‖z‖≤2*z.re) (hz : 0<‖z‖) :
    ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤
    smallConstant*‖z‖^(order-3)*‖v‖^3 + largeConstant*‖v‖^order := by
  by_cases h : ‖v‖<z.re
  · have ht := local_taylor z v h
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg _)] at ht
    have b : 0≤largeConstant*‖v‖^order := by unfold largeConstant; positivity
    unfold smallConstant
    linarith only [b,ht]
  · have far := far_taylor z v (by linarith) (by linarith [norm_nonneg v])
    have b : 0 ≤ smallConstant*‖z‖^(order-3)*‖v‖^3 := by unfold smallConstant; positivity
    exact far.trans (le_add_of_nonneg_left b)
end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex
theorem point_margin {h j : ℝ} (hh : 0≤h) (hj : 0≤j) :
    ‖point h j‖≤2*(point h j).re := by
  have e := Complex.sq_norm_sub_sq_re (point h j)
  change ‖point h j‖^2-((h+j)/2)^2=(Real.sqrt 2*h/2)^2 at e
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at e
  change ‖point h j‖≤2*((h+j)/2)
  nlinarith [norm_nonneg (point h j),sq_nonneg h,sq_nonneg j,mul_nonneg hh hj]

end LatticeHarmonicProfile

namespace LatticeWalkGreen
open Finset Filter
open scoped Topology
abbrev Site := ℕ × ℕ
abbrev Field := Site → ℝ

noncomputable def T (f : Field) (x : Site) : ℝ :=
  f (x.1+1,x.2)/4 + (if x.1=0 then 0 else f (x.1-1,x.2+2))/4 +
    (if x.2=0 then 0 else f (x.1,x.2-1))/2

noncomputable def iter : ℕ → Field → Field
  | 0,f => f
  | n+1,f => T (iter n f)

theorem mono {f g : Field} (h : ∀ x, f x ≤ g x) (x) : T f x  ≤  T g x := by
  dsimp only [T]; split_ifs <;> gcongr <;> apply h

theorem pos {f : Field} (h : ∀ x, 0 ≤ f x) (x) : 0 ≤ T f x := by
  have := mono (f:=fun _ => 0) h x
  simpa [T] using this

theorem add (f g : Field) (x) : T (fun y => f y+g y) x=T f x+T g x := by
  unfold T; split_ifs <;> ring

theorem smul (a : ℝ) (f : Field) (x) : T (fun y => a*f y) x=a*T f x := by
  unfold T; split_ifs <;> ring

theorem iter_mono {f g : Field} (h : ∀ x, f x ≤ g x) (n x) : iter n f x ≤ iter n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact mono ih x

theorem iter_pos {f : Field} (h : ∀ x, 0 ≤ f x) (n x) : 0 ≤ iter n f x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact pos ih x

theorem iter_add (n : ℕ) (f g : Field) (x : Site) :
    iter n (fun y => f y+g y) x=iter n f x+iter n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => change T _ x=T _ x+T _ x; rw [funext ih,add]

theorem iter_smul (n : ℕ) (a : ℝ) (f : Field) (x : Site) :
    iter n (fun y => a*f y) x=a*iter n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => change T _ x=a*T _ x; rw [funext ih,smul]

theorem iterate_step (n : ℕ) (f : Field) : iter n (T f)=iter (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => change T (iter n (T f))=T (iter (n+1) f); rw [ih]

def barrier (a b : ℝ) := a*b*(7*a+4*b)
def V (x : Site) : ℝ := barrier ((x.1:ℝ)+1) ((x.2:ℝ)+1)
noncomputable def cost (x : Site) : ℝ := ((x.1:ℝ)+1)+(((x.2:ℝ)+1)+1)/2

theorem V_nonneg (x : Site) : 0 ≤ V x := by unfold V barrier; positivity
theorem cost_pos (x : Site) : 0<cost x := by unfold cost; positivity

private theorem polynomial_step (a b : ℝ) :
    barrier (a+1) b/4+barrier (a-1) (b+2)/4+barrier a (b-1)/2=
      barrier a b-(a+(b+1)/2) := by unfold barrier; ring

/-- The expected loss of the cubic barrier equals the linear occupation cost, even on the axes. -/
theorem barrier_step (x : Site) : T V x=V x-cost x := by
  rcases x with ⟨i,j⟩
  have e := polynomial_step ((i:ℝ)+1) ((j:ℝ)+1)
  cases i <;> cases j <;> simp [T,V,cost,barrier,Nat.cast_add] at * <;> ring

theorem green_finite (n : ℕ) (x : Site) :
    (∑ k ∈ range n, iter k cost x) + iter n V x = V x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [sum_range_succ]
    have e : V = fun y => cost y + T V y := by funext y; rw [barrier_step]; ring
    have step := iter_add n cost (T V) x
    rw [←e,iterate_step] at step
    linarith

theorem green_cost (x : Site) :
    Summable (fun n => iter n cost x) ∧ (∑' n, iter n cost x)  ≤  V x := by
  have positive (n) := iter_pos (fun y => (cost_pos y).le) n x
  have upper (n) : ∑ k ∈ range n, iter k cost x  ≤  V x := by
    linarith only [green_finite n x,iter_pos V_nonneg n x]
  have sm := summable_of_sum_range_le positive upper
  exact ⟨sm,le_of_tendsto' sm.hasSum.tendsto_sum_nat upper⟩

private theorem abs_iter {f : Field} {D : ℝ} (h : ∀ x, |f x|  ≤  D*cost x) (n x) :
    |iter n f x|  ≤  D*iter n cost x := by
  have up := iter_mono (fun y => (abs_le.mp (h y)).2) n x
  have lo := iter_mono (f:=fun y => (-D)*cost y) (g:=f) (fun y => by linarith only [(abs_le.mp (h y)).1]) n x
  rw [iter_smul] at up lo
  exact abs_le.mpr ⟨by linarith,up⟩

/-- Uniformly controlled one-step drift gives a convergent killed evolution and a harmonic limit. -/
theorem harmonic_limit (u : Field) (D : ℝ) (hD : 0 ≤ D)
    (drift : ∀ x, |T u x-u x|  ≤  D*cost x) :
    ∃ v : Field, (∀ x, Tendsto (fun n => iter n u x) atTop (𝓝 (v x))) ∧
      (∀ x, T v x=v x) ∧ (∀ x, |v x-u x|  ≤  D*V x) := by
  let d : Field := fun x => T u x-u x
  have telesc (n x) : iter n u x=u x+∑ i ∈ range n, iter i d x := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have e : T u=fun x => u x+d x := by funext y; dsimp [d]; ring
      have s := iter_add n u d x
      rw [←e,iterate_step] at s
      rw [s,ih,sum_range_succ]; ring
  have bound (n x) : ‖iter n d x‖ ≤ D*iter n cost x := abs_iter drift n x
  have sa (x) := ((green_cost x).1.mul_left D).of_norm_bounded (fun n => bound n x)
  let v : Field := fun x => u x+∑' n, iter n d x
  have lim (x) : Tendsto (fun n => iter n u x) atTop (𝓝 (v x)) := by
    simp_rw [telesc]; exact tendsto_const_nhds.add (sa x).hasSum.tendsto_sum_nat
  refine ⟨v,lim,?_,?_⟩
  · intro x
    have shifted := (lim x).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique _ shifted
    change Tendsto (fun n => T (iter n u) x) atTop (𝓝 (T v x))
    dsimp [T]; split_ifs <;> apply_rules [Filter.Tendsto.add,Filter.Tendsto.div_const,lim,tendsto_const_nhds]
  · intro x
    change |u x+_ - u x| ≤ _
    rw [add_sub_cancel_left]
    have S := (green_cost x).1.mul_left D
    have N : Summable (fun n => ‖iter n d x‖) := Summable.of_nonneg_of_le
      (fun i => norm_nonneg _) (fun n => bound n x) S
    have h := (norm_tsum_le_tsum_norm N).trans (N.tsum_le_tsum (fun n => bound n x) S)
    calc
      _  ≤  _ := h
      _ = D*(∑' n, iter n cost x) := ((green_cost x).1.hasSum.mul_left D).tsum_eq
      _  ≤  _ := mul_le_mul_of_nonneg_left (green_cost x).2 hD
end LatticeWalkGreen

namespace LatticeDiscreteProfile
open Real Complex Filter LatticeHarmonicProfile LatticeWalkGreen
open scoped Topology
noncomputable def z (x : Site) := point ((x.1:ℝ)+1) ((x.2:ℝ)+1)
noncomputable def u (x : Site) := profile (z x)
noncomputable def up : ℂ := point 1 0
noncomputable def down : ℂ := point (-1) 2
noncomputable def leftStep : ℂ := point 0 (-1)

private theorem point_add (a b c d : ℝ) : point (a+c) (b+d)=point a b+point c d := by
  apply Complex.ext <;> simp [point] <;> ring

private theorem drift_cancel :
    up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem quadratic_avg (w : ℂ) :
    quadratic w up/4+quadratic w down/4+quadratic w leftStep/2=w^(order:ℂ) := by
  have a := drift_cancel.1
  have b := drift_cancel.2
  have j0 : jet 0 w=w^(order:ℂ) := by simp [jet,falling]
  unfold quadratic
  rw [j0]
  linear_combination (jet 1 w/4)*a+(jet 2 w/8)*b

theorem step_eq (x : Site) : T u x=profile (z x+up)/4+profile (z x+down)/4+profile (z x+leftStep)/2 := by
  rcases x with ⟨i,j⟩
  dsimp only [T,u,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [←point_add,←point_add,←point_add]
  have wallL (b : ℝ) (hb : 0 ≤ b) : profile (point 0 b)=0 := (wall_values hb).2
  have wallR (a : ℝ) (ha : 0 ≤ a) : profile (point a 0)=0 := (wall_values ha).1
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [wallL,wallR]

private noncomputable def err (x : Site) (v : ℂ) := profile (z x+v)-(quadratic (z x) v).im
private noncomputable def coefficient (v : ℂ) := 2*smallConstant*‖v‖^3+largeConstant*‖v‖^order
private theorem coef_nonneg (v : ℂ) : 0 ≤ coefficient v := by unfold coefficient smallConstant largeConstant; positivity

private theorem err_bd (x : Site) (v : ℂ) : |err x v|  ≤  coefficient v * cost x := by
  have a : 0 ≤ (x.1:ℝ)+1 := by positivity
  have b : 0 ≤ (x.2:ℝ)+1 := by positivity
  have hm : ‖z x‖ ≤ 2*(z x).re := point_margin a b
  have re := Complex.re_le_norm (z x)
  have hc : 1 ≤ cost x := by unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hr : 1 ≤ ‖z x‖ := by
    change ((x.1:ℝ)+1+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hsize : ‖z x‖ ≤ 2*cost x := by
    change _  ≤  2*((x.1+1+(x.2+1:ℝ))/2) at hm
    unfold cost; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have r : ‖z x‖^(order-3) ≤ 2*cost x := by
    apply le_trans _ hsize
    rw [←Real.rpow_one ‖z x‖]; conv_lhs => rw [Real.rpow_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
  have h := (Complex.abs_im_le_norm ((z x+v)^(order:ℂ)-quadratic (z x) v)).trans
    (all_jumps (z x) v hm (by linarith))
  change |err x v|  ≤  _ at h
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have lg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r sm) (pow_nonneg (norm_nonneg v) 3)
  have h2 := mul_nonneg (mul_nonneg lg (Real.rpow_nonneg (norm_nonneg v) order)) (sub_nonneg.mpr hc)
  unfold coefficient
  linarith only [h,h1,h2]

theorem drift_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |T u x-u x| ≤  D*cost x := by
  refine ⟨coefficient up/4+coefficient down/4+coefficient leftStep/2,?_,?_⟩
  · linarith [coef_nonneg up,coef_nonneg down,coef_nonneg leftStep]
  intro x
  have q := congrArg Complex.im (quadratic_avg (z x))
  simp [Complex.div_ofNat_im] at q
  have eq : T u x-u x=err x up/4 + err x down/4 + err x leftStep/2 := by
    rw [step_eq]; unfold u err profile; linarith only [q]
  rw [eq]
  have t := abs_add_le (err x up/4 + err x down/4) (err x leftStep/2)
  have t' := abs_add_le (err x up/4) (err x down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at t t'
  linarith only [t,t',err_bd x up,err_bd x down,err_bd x leftStep]

theorem approx_harmonic : ∃ D : ℝ, 0 ≤ D ∧ ∃ H : Field,
    (∀ x, Tendsto (fun n => iter n u x) atTop (𝓝 (H x))) ∧
    (∀ x, T H x=H x) ∧ (∀ x, |H x-u x| ≤ D*V x) := by
  obtain ⟨D,hD,bd⟩ := drift_bound
  exact ⟨D,hD,harmonic_limit u D hD bd⟩
end LatticeDiscreteProfile

namespace LatticeDiscreteProfile
open LatticeHarmonicProfile LatticeWalkGreen Filter Real
open scoped Topology

private theorem neighbours {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) {i j : ℕ} (zero : H (i,j)=0) :
    H (i+1,j)=0 ∧ (0 < i → H (i-1,j+2)=0) ∧ (0 < j → H (i,j-1)=0) := by
  have e := (harm (i,j)).trans zero
  dsimp [T] at e
  split_ifs at e <;> refine ⟨?_,?_,?_⟩
  all_goals try intro h
  all_goals first | omega | linarith [pos (i+1,j),pos (i-1,j+2),pos (i,j-1)]

private theorem zero_at_origin {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) {i j : ℕ} (zero : H (i,j)=0) : H (0,0)=0 := by
  have west (m) (h : H (0,m)=0) : H (0,0)=0 := by
    induction m with
    | zero => exact h
    | succ m ih => exact ih ((neighbours pos harm h).2.2 (by omega))
  induction i generalizing j with
  | zero => exact west j zero
  | succ i ih => exact ih ((neighbours pos harm zero).2.1 (by omega))

private theorem zero_diagonal {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x)
    (harm : ∀ x,T H x=H x) (zero : H (0,0)=0) (n) : H (n,n)=0 := by
  have upAll (m : ℕ) : H (m,0)=0 := by
    induction m with
    | zero => exact zero
    | succ m ih => exact (neighbours pos harm ih).1
  have downAll (k i j : ℕ) (h : H (i+k,j)=0) : H (i,j+2*k)=0 := by
    induction k generalizing j with
    | zero => simpa using h
    | succ k ih =>
      have h' := (neighbours pos harm h).2.1 (by omega)
      have v := ih (j+2) (by simpa using h')
      simpa only [show j+2+2*k=j+2*(k+1) by omega] using v
  have west (k i j : ℕ) (h : H (i,j+k)=0) : H (i,j)=0 := by
    induction k with
    | zero => simpa using h
    | succ k ih => exact ih ((neighbours pos harm h).2.2 (by omega))
  apply west n n n
  simpa [two_mul] using downAll n n 0 (upAll (n+n))

private theorem diag_u (n : ℕ) : u (n,n)=((n:ℝ)+1)^order*profile (point 1 1) := by
  have eq : z (n,n)=(((n:ℝ)+1:ℝ):ℂ)*point 1 1 := by
    apply Complex.ext <;> simp [z,point,Complex.mul_re,Complex.mul_im] <;> ring
  unfold u; rw [eq,homogeneity _ (by positivity)]

private theorem diag_V (n : ℕ) : V (n,n)=11*((n:ℝ)+1)^3 := by unfold V barrier; dsimp; ring

private theorem diagonal_limit {H : LatticeWalkGreen.Field} {D : ℝ} (hD : 0 ≤ D)
    (est : ∀ x, |H x-u x| ≤ D*V x) :
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have base : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have dec := (tendsto_rpow_neg_atTop (by linarith [order_bounds.1] : 0 < order-3)).comp base
  have upper : Tendsto (fun n : ℕ => (D*11)*((n:ℝ)+1)^(-(order-3))) atTop (𝓝 0) := by
    simpa using dec.const_mul (D*11)
  apply squeeze_zero (fun n => dist_nonneg) _ upper
  intro n
  have h := est (n,n)
  rw [diag_u,diag_V] at h
  let b := (n:ℝ)+1
  have bp : 0<b := by dsimp [b]; positivity
  have pow_pos := Real.rpow_pos_of_pos bp order
  rw [Real.dist_eq]
  change |H (n,n)/b^order-profile (point 1 1)| ≤ (D*11)*b^(-(order-3))
  have div : H (n,n)/b^order-profile (point 1 1)=(H (n,n)-b^order*profile (point 1 1))/b^order := by field_simp <;> ring
  rw [div,abs_div,abs_of_pos pow_pos]
  apply (div_le_iff₀ pow_pos).2
  rw [mul_assoc,←Real.rpow_add bp, show -(order-3)+order=3 by ring]
  norm_num
  simpa only [b,mul_assoc,mul_left_comm,mul_comm] using h

/-- A positive discrete harmonic function for the original quadrant walk, normalized by its
continuum harmonic profile on the diagonal. The global error is bounded by a cubic polynomial. -/
theorem positive_harmonic : ∃ H : LatticeWalkGreen.Field, (∀ x, 0<H x) ∧ (∀ x,T H x=H x) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |H x-u x| ≤ D*V x) ∧
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨D,hD,H,lim,harm,bd⟩ := approx_harmonic
  have nonneg (x) : 0 ≤ H x := ge_of_tendsto' (lim x)
    (fun n => iter_pos (fun y => (positive_inside (h:=(y.1:ℝ)+1) (j:=(y.2:ℝ)+1) (by positivity) (by positivity)).le) n x)
  have normal := diagonal_limit hD bd
  refine ⟨H,?_,harm,⟨D,hD,bd⟩,normal⟩
  intro x
  by_contra! h
  obtain ⟨i,j⟩ := x
  have h0 := zero_at_origin nonneg harm (le_antisymm h (nonneg _))
  have same : (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) = fun _ => 0 := by
    funext n; rw [zero_diagonal nonneg harm h0 n,zero_div]
  rw [same] at normal
  have eq := tendsto_nhds_unique normal (tendsto_const_nhds (x:=(0:ℝ)))
  exact (positive_inside (h:=1) (j:=1) (by norm_num) (by norm_num)).ne' eq
end LatticeDiscreteProfile

namespace LatticeMicroEmbed
open LatticeWalkGreen LatticeBlockDistribution Finset Module Filter
open scoped Topology
abbrev F := LatticeWalkGreen.Field

noncomputable def U : Module.End ℝ F where
  toFun f x := (1/4:ℝ)*f (x.1+1,x.2)
  map_add' _ _ := by funext x; simp [mul_add]
  map_smul' _ _ := by funext x; simp; ring

noncomputable def L : Module.End ℝ F where
  toFun f x := if x.2=0 then 0 else (1/2:ℝ)*f (x.1,x.2-1)
  map_add' _ _ := by funext x; dsimp; split <;> ring
  map_smul' _ _ := by funext x; dsimp; split <;> ring

noncomputable def stopValue (f : F) (x : Site) : ℝ :=
  if x.1=0 then 0 else f (x.1-1,x.2+2)

private theorem commute : Commute U L := by
  apply LinearMap.ext; intro f; funext x
  change (1/4:ℝ)*(if x.2=0 then 0 else (1/2:ℝ)*f (x.1+1,x.2-1)) =
    (if x.2=0 then 0 else (1/2:ℝ)*((1/4:ℝ)*f (x.1+1,x.2-1)))
  split_ifs <;> ring

private theorem up_pow (n : ℕ) (f : F) (x : Site) :
    (U^n) f x=(1/4:ℝ)^n*f (x.1+n,x.2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change 1/4*((U^n) f (x.1+1,x.2))=_
    rw [ih,pow_succ]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]; ring

private theorem left_pow (n : ℕ) (f : F) (x : Site) :
    (L^n) f x=(if n≤x.2 then (1/2:ℝ)^n*f (x.1,x.2-n) else 0) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (if x.2=0 then 0 else (1/2:ℝ)*((L^n) f (x.1,x.2-1)))=_
    rw [ih]
    simp only [Prod.snd,Prod.fst]
    split_ifs <;> try omega
    all_goals first | rfl | (rw [show x.2-1-n=x.2-(n+1) by omega,pow_succ]; ring) | ring

noncomputable def term (f : F) (x : Site) (p : ℕ × ℕ) : ℝ :=
  if p.2≤x.2 then mass p*stopValue f (x.1+p.1,x.2-p.2) else 0

/-- All legal preterminal words of length n, followed by their first down step. -/
theorem shell (f : F) (x : Site) (n : ℕ) :
  ((U+L)^n) (fun y => stopValue f y/4) x = ∑ p ∈ antidiagonal n, term f x p := by
  rw [commute.add_pow']
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    Module.End.mul_apply]
  apply sum_congr rfl
  intro p hp
  simp only [nsmul_eq_mul] 
  rw [up_pow,left_pow]
  simp only [Prod.snd,Prod.fst,term]
  split_ifs
  · simp only [mass,pow_succ]
    rw [←mem_antidiagonal.mp hp]; ring
  · ring

private theorem recurse {H : F} (harm : ∀ x,T H x=H x) :
    H = (U+L) H + (fun y => stopValue H y/4) := by
  funext x
  rw [←harm x]
  simp only [T,LinearMap.add_apply,Pi.add_apply,U,L,LinearMap.coe_mk,AddHom.coe_mk,stopValue]
  split_ifs <;> ring

theorem finite_stop {H : F} (harm : ∀ x,T H x=H x) (n : ℕ) (x : Site) :
    H x = ((U+L)^n) H x + ∑ i ∈ range n, ∑ p ∈ antidiagonal i, term H x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,←shell,pow_succ]
    have e := congrArg (fun g : F => ((U+L)^n) g x) (recurse harm)
    simp only [map_add,Pi.add_apply] at e
    change H x=((U+L)^n) ((U+L) H) x+(_+_)
    linarith
end LatticeMicroEmbed

namespace LatticeMicroEmbed
open Finset LatticeWalkGreen LatticeBlockDistribution Filter
open scoped Topology

private theorem trunc_bounds {H : F} (pos : ∀ x, 0 ≤ H x) {C : ℝ} (hc : 0 ≤ C)
    (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4) (n : ℕ) (x : Site) :
    0 ≤ ((U+L)^n) H x ∧ ((U+L)^n) H x ≤ C*((x.1+x.2+2+n:ℕ):ℝ)^4*(3/4:ℝ)^n := by
  induction n generalizing x with
  | zero => simpa using And.intro (pos x) (growth x)
  | succ n ih =>
    rw [pow_succ']
    let A := ((U+L)^n) H (x.1+1,x.2)
    let B := ((U+L)^n) H (x.1,x.2-1)
    change 0 ≤ 1/4*A+(if x.2=0 then 0 else 1/2*B) ∧ _
    change _ ∧ 1/4*A+(if x.2=0 then 0 else 1/2*B) ≤ _
    have a := ih (x.1+1,x.2)
    have b := ih (x.1,x.2-1)
    have aa : A ≤ C*((x.1+x.2+2+(n+1):ℕ):ℝ)^4*(3/4:ℝ)^n := by
      simpa [A,show x.1+1+x.2+2+n=x.1+x.2+2+(n+1) by omega] using a.2
    have bb : B ≤ C*((x.1+x.2+2+(n+1):ℕ):ℝ)^4*(3/4:ℝ)^n := by
      apply b.2.trans
      gcongr <;> omega
    have ap : 0 ≤ A := a.1
    have bp : 0 ≤ B := b.1
    rw [pow_succ (3/4:ℝ) n]
    split_ifs <;> constructor <;> linarith only [aa,bb,ap,bp]

private theorem tail_vanish {H : F} (pos : ∀ x,0 ≤ H x) {C : ℝ} (hc : 0 ≤ C)
    (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4) (x : Site) :
    Tendsto (fun n : ℕ => ((U+L)^n) H x) atTop (𝓝 0) := by
  let k := x.1+x.2+2
  have base := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp (tendsto_add_atTop_nat k)
  have sc := base.const_mul (C/(3/4:ℝ)^k)
  rw [mul_zero] at sc
  apply squeeze_zero (fun n => (trunc_bounds pos hc growth n x).1) (fun n => (trunc_bounds pos hc growth n x).2)
  apply sc.congr
  intro n
  change C/(3/4:ℝ)^k * (((n+k:ℕ):ℝ)^4*(3/4:ℝ)^(n+k))=C*((k+n:ℕ):ℝ)^4*(3/4:ℝ)^n
  rw [pow_add (3/4:ℝ) n k,Nat.add_comm n k]
  field_simp [show (3/4:ℝ)^k ≠ 0 by positivity] <;> ring

set_option maxHeartbeats 900000 in
private theorem join_shells {f : ℕ × ℕ → ℝ} {s : ℝ} (pos : ∀ p,0 ≤ f p)
    (shells : HasSum (fun n => ∑ p ∈ antidiagonal n,f p) s) : HasSum f s := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  let F (q : Σ n : ℕ, antidiagonal n) := f q.2.val
  have h (n : ℕ) : HasSum (fun p : antidiagonal n => F ⟨n,p⟩) (∑ p ∈ antidiagonal n,f p) := by
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype _
  have su : Summable F := (summable_sigma_of_nonneg (f:=F) (fun q => pos q.2.val)).2
    ⟨fun n => (h n).summable,shells.summable.congr fun n => (h n).tsum_eq.symm⟩
  have eq := su.hasSum.sigma h
  have all := eq.unique shells
  apply e.hasSum_iff.mp
  exact all ▸ su.hasSum

theorem stopped_identity {H : F} (pos : ∀ x, 0 ≤ H x) (harm : ∀ x,T H x=H x)
    {C : ℝ} (hc : 0 ≤ C) (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4)
    (x : Site) : HasSum (term H x) (H x) := by
  have nn (p) : 0 ≤ term H x p := by
    unfold term stopValue; split_ifs <;> first | exact le_rfl | exact mul_nonneg (nonneg _) (pos _) | simp
  apply join_shells nn
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sum_nonneg (fun p _ => nn p)) _).2
  have lim := tendsto_const_nhds (x:=H x) |>.sub (tail_vanish pos hc growth x)
  rw [sub_zero] at lim
  apply lim.congr
  intro n
  linarith only [finite_stop harm n x]
end LatticeMicroEmbed

namespace LatticeEmbeddedHarmonic
open LatticeHarmonicProfile LatticeWalkGreen LatticeDiscreteProfile LatticeMicroEmbed LatticeBlockDistribution
open Filter Finset
open scoped Topology

/-- The one-block transition weight in reduction R2. -/
noncomputable def stepW (x y : Site) : ℝ :=
  if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
    let u := y.1+1-x.1
    let l := x.2+2-y.2
    ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
  else 0

private def P (x : Site) : Set Site := {p | 0<x.1+p.1 ∧ p.2 ≤ x.2+2}
private def Y (x : Site) : Set Site := {y | x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2}
private def reindex (x : Site) : P x ≃ Y x where
  toFun p := ⟨(x.1+p.val.1-1,x.2+2-p.val.2),by obtain ⟨a,b⟩ := p.property; constructor <;> dsimp <;> omega⟩
  invFun y := ⟨(y.val.1+1-x.1,x.2+2-y.val.2),by obtain ⟨a,b⟩ := y.property; constructor <;> dsimp <;> omega⟩
  left_inv p := by obtain ⟨a,b⟩ := p.property; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv y := by obtain ⟨a,b⟩ := y.property; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega

private theorem rewrite_block (H : F) (x : Site) (p : P x) :
    term H (x.1,x.2+2) p.val = stepW x ((reindex x p).val)*
    H ((reindex x p).val.1,(reindex x p).val.2+2) := by
  obtain ⟨hp,hl⟩ := p.property
  have hyv : x.1≤x.1+p.val.1-1+1 ∧ x.2+2-p.val.2≤x.2+2 := by omega
  simp only [term,stopValue,reindex,Equiv.coe_fn_mk,Prod.fst,Prod.snd,stepW,hyv,hl,if_true,
    if_neg (show x.1+p.val.1≠0 by omega)]
  rw [show x.1+p.val.1-1+1-x.1=p.val.1 by omega, show x.2+2-(x.2+2-p.val.2)=p.val.2 by omega]
  simp [mass,div_eq_mul_inv,mul_assoc,inv_pow]

theorem embedded_equation {H : F} (pos : ∀ x, 0 ≤ H x) (harm : ∀ x,T H x=H x)
    {C : ℝ} (hc : 0 ≤ C) (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4)
    (x : Site) : HasSum (fun y : Site => stepW x y*H (y.1,y.2+2)) (H (x.1,x.2+2)) := by
  let f := term H (x.1,x.2+2)
  let g (y : Site) := stepW x y*H (y.1,y.2+2)
  have sf : Function.support f ⊆ P x := by
    intro p h
    change term H (x.1,x.2+2) p≠0 at h
    by_contra hc
    change ¬(0<x.1+p.1 ∧ p.2 ≤ x.2+2) at hc
    by_cases l : p.2 ≤ x.2+2
    · have e : x.1+p.1=0 := by omega
      simp [term,stopValue,l,e] at h
    · simp [term,l] at h
  have sg : Function.support g ⊆ Y x := by
    intro y h
    change stepW x y*H (y.1,y.2+2)≠0 at h
    by_contra hc
    change ¬(x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2) at hc
    simp [stepW,hc] at h
  apply (hasSum_subtype_iff_of_support_subset sg).mp
  apply (reindex x).hasSum_iff.mp
  have hf := (hasSum_subtype_iff_of_support_subset sf).mpr (stopped_identity pos harm hc growth (x.1,x.2+2))
  convert! hf using 1
  funext p
  exact (rewrite_block H x p).symm

private theorem quartic {H : F} {D : ℝ} (hD : 0 ≤ D) (est : ∀ x, |H x-u x| ≤ D*V x) (x : Site) :
    H x ≤ (1+11*D)*((x.1+x.2+2:ℕ):ℝ)^4 := by
  let t : ℝ := ((x.1+x.2+2:ℕ):ℝ)
  have i : (x.1:ℝ)+1 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have j : (x.2:ℝ)+1 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have one : 1 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have zn : ‖z x‖ ≤ t := by
    have h := point_margin (h:=(x.1:ℝ)+1) (j:=(x.2:ℝ)+1) (by positivity) (by positivity)
    change _ ≤ 2*(((x.1:ℝ)+1+(x.2+1:ℝ))/2) at h
    dsimp [t,z]; push_cast; linarith only [h]
  have ub : u x ≤ t^4 := by
    apply le_trans ((le_abs_self _).trans (Complex.abs_im_le_norm ((z x)^(order:ℂ))))
    rw [Complex.norm_cpow_real]
    have e := (Real.rpow_le_rpow (norm_nonneg _) zn order_pos.le).trans (Real.rpow_le_rpow_of_exponent_le one order_bounds.2.le)
    simpa using e
  have vb : V x ≤ 11*t^4 := by
    unfold V barrier
    calc
      _ ≤ t*t*(7*t+4*t) := by gcongr
      _ = 11*t^3 := by ring
      _ ≤ _ := by gcongr; decide
  have h := (abs_le.mp (est x)).2
  change _ ≤ (1+11*D)*t^4
  nlinarith only [h,ub,mul_le_mul_of_nonneg_left vb hD]

/-- The registered embedded law admits a strictly positive harmonic function. Its values at
recorded sites agree with the original harmonic function after restoring the two removed units. -/
theorem positive_embedded_harmonic :
    ∃ H : F, (∀ x,0<H x) ∧ (∀ x,T H x=H x) ∧
      (∀ x : Site, HasSum (fun y : Site => stepW x y * H (y.1,y.2+2)) (H (x.1,x.2+2))) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |H x-u x| ≤ D*V x) ∧
      Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨H,pos,harm,⟨D,hD,est⟩,diag⟩ := positive_harmonic
  exact ⟨H,pos,harm,embedded_equation (fun x => (pos x).le) harm (C:=1+11*D) (by positivity)
    (quartic hD est),⟨D,hD,est⟩,diag⟩
/-- The normalized error tends to zero uniformly over every angle, including sites on the walls. -/
theorem uniform_profile {H : F} {D : ℝ} (hD : 0 ≤ D) (est : ∀ x, |H x-u x| ≤ D*V x) :
    ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ x : Site, R ≤ ‖z x‖ →
      |H x-u x|/‖z x‖^order < ε := by
  intro ε he
  have lim := (tendsto_rpow_neg_atTop (by linarith [order_bounds.1] : 0<order-3)).const_mul (88*D)
  rw [mul_zero] at lim
  obtain ⟨R,hr⟩ := eventually_atTop.mp (lim.eventually_lt_const he)
  refine ⟨max R 1,?_⟩
  intro x hx
  let r := ‖z x‖
  have rpos : 0<r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_trans (le_max_right _ _) hx)
  have zb := Complex.re_le_norm (z x)
  change ((x.1:ℝ)+1+((x.2:ℝ)+1))/2 ≤ r at zb
  have A : (x.1:ℝ)+1 ≤ 2*r := by linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have B : (x.2:ℝ)+1 ≤ 2*r := by linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have Vb : V x ≤ 88*r^3 := by
    unfold V barrier
    calc
      _ ≤ (2*r)*(2*r)*(7*(2*r)+4*(2*r)) := by gcongr
      _ = _ := by ring
  have up := (est x).trans (mul_le_mul_of_nonneg_left Vb hD)
  have sm := hr r (le_trans (le_max_left _ _) hx)
  apply lt_of_le_of_lt _ sm
  apply (div_le_iff₀ (Real.rpow_pos_of_pos rpos order)).2
  rw [mul_assoc,←Real.rpow_add rpos,show -(order-3)+order=3 by ring]
  norm_num
  linarith only [up]

/-- Positivity and harmonicity for the literal one-step kernel from the registered R2 reduction. -/
theorem registered_forward_harmonic :
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
      let u := y.1+1-x.1
      let l := x.2+2-y.2
      ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepW x (i,j)*tail (i,j) y) n
  ∃ G : Site → ℝ, (∀ x,0<G x) ∧ ∀ x, HasSum (fun y => K 1 x y*G y) (G x) := by
  dsimp only
  obtain ⟨H,pos,_,stopped,_,_⟩ := positive_embedded_harmonic
  refine ⟨fun y => H (y.1,y.2+2),fun x => pos _,?_⟩
  intro x
  convert! stopped x using 1
  funext y
  congr 1
  rcases y with ⟨a,b⟩
  change (∑ i ∈ Finset.range (a+0+1), ∑ j ∈ Finset.range (x.2+3),
    stepW x (i,j)*(if (i,j)=(a,b) then 1 else 0))=stepW x (a,b)
  by_cases h : b<x.2+3
  · simp [Prod.mk.injEq,ite_and,mul_ite,h,Finset.sum_ite_eq']
  · have fail : ¬ (x.1 ≤ a+1 ∧ b ≤ x.2+2) := by omega
    simp [Prod.mk.injEq,ite_and,mul_ite,h,Finset.sum_ite_eq',stepW,fail]

end LatticeEmbeddedHarmonic

#print axioms LatticeWalkGreen.barrier_step
#print axioms LatticeWalkGreen.green_cost
#print axioms LatticeDiscreteProfile.positive_harmonic
#print axioms LatticeMicroEmbed.stopped_identity
#print axioms LatticeEmbeddedHarmonic.positive_embedded_harmonic
#print axioms LatticeEmbeddedHarmonic.uniform_profile
#print axioms LatticeEmbeddedHarmonic.registered_forward_harmonic
