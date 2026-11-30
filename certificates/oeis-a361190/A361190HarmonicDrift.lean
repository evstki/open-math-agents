import Mathlib

namespace LatticeBlockDistribution
open Finset

noncomputable def mass (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1:ℝ)*(1/4:ℝ)^(p.1+1)*(1/2:ℝ)^p.2

theorem nonneg (p : ℕ × ℕ) : 0 ≤ mass p := by unfold mass; positivity

theorem shifted_choose (k j t : ℕ) :
    (k+(t+j)).choose k * (t+j).choose j =
    (t+(k+j)).choose (k+j) * (k+j).choose k := by
  rw [Nat.choose_mul (by omega : k ≤ k+j)]
  rw [show t+(k+j)=k+(t+j) by omega,show k+(t+j)-k=t+j by omega,show k+j-k=j by omega]

theorem marked (k j : ℕ) (r : ℝ) (hr : ‖r‖<1) :
    HasSum (fun n : ℕ => ((k+n).choose k:ℝ)*(n.choose j:ℝ)*r^n)
      (((k+j).choose k:ℝ)*r^j/(1-r)^(k+j+1)) := by
  have eq := (hasSum_choose_mul_geometric_of_norm_lt_one (k+j) hr).mul_left
    (((k+j).choose k:ℝ)*r^j)
  have shifted : HasSum (fun t : ℕ => ((k+(t+j)).choose k:ℝ)*((t+j).choose j:ℝ)*r^(t+j))
      (((k+j).choose k:ℝ)*r^j/(1-r)^(k+j+1)) := by
    convert! eq using 1
    · funext t
      rw [←Nat.cast_mul,shifted_choose,Nat.cast_mul,pow_add]
      ring
    · simp [div_eq_mul_inv]
  have zeros : ∑ i ∈ range j, ((k+i).choose k:ℝ)*(i.choose j:ℝ)*r^i=0 := by
    apply sum_eq_zero; intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  apply (hasSum_nat_add_iff' j).mp
  simpa only [zeros,sub_zero] using shifted

theorem strip (u j : ℕ) : HasSum (fun l : ℕ => (l.choose j:ℝ)*mass (u,l))
    (((u+j).choose u:ℝ)*(1/2:ℝ)^(u+1)) := by
  have h := (marked u j (1/2) (by norm_num)).mul_left ((1/4:ℝ)^(u+1))
  convert! h using 1
  · funext l; unfold mass; dsimp; ring
  · rw [show (1:ℝ)-1/2=1/2 by norm_num,show u+j+1=(u+1)+j by omega,pow_add]
    rw [show (1/4:ℝ)=(1/2)^2 by norm_num,←pow_mul,show 2*(u+1)=(u+1)+(u+1) by omega,pow_add]
    field_simp <;> simp only [pow_add,pow_one] <;> ring

theorem outer (i j : ℕ) : HasSum (fun u : ℕ => (u.choose i:ℝ)*((u+j).choose u:ℝ)*(1/2:ℝ)^(u+1))
    (((i+j).choose i:ℝ)*2^j) := by
  have h := (marked j i (1/2) (by norm_num)).mul_left (1/2:ℝ)
  convert! h using 1
  · funext u
    have eq : (u+j).choose u=(j+u).choose j := by rw [Nat.choose_symm_add,Nat.add_comm]
    rw [eq,pow_succ]; ring
  · have eq : (j+i).choose j=(i+j).choose i := by rw [Nat.choose_symm_add,Nat.add_comm]
    rw [eq,show (1:ℝ)-1/2=1/2 by norm_num,show j+i+1=(i+1)+j by omega,pow_add,pow_succ]
    field_simp <;> simp [mul_assoc,←mul_pow]

theorem factorial_moments (i j : ℕ) :
    HasSum (fun p : ℕ × ℕ => (p.1.choose i:ℝ)*(p.2.choose j:ℝ)*mass p)
      (((i+j).choose i:ℝ)*2^j) := by
  let f (p : ℕ × ℕ) := (p.1.choose i:ℝ)*(p.2.choose j:ℝ)*mass p
  let g (u : ℕ) := (u.choose i:ℝ)*((u+j).choose u:ℝ)*(1/2:ℝ)^(u+1)
  have hf (u : ℕ) : HasSum (fun l : ℕ => f (u,l)) (g u) := by
    simpa only [f,g,mul_assoc] using (strip u j).mul_left (u.choose i:ℝ)
  have hsum : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity [nonneg p])).mpr
    ⟨fun u => (hf u).summable,by simpa only [(hf _).tsum_eq,g] using (outer i j).summable⟩
  have eq := hsum.hasSum.prod_fiberwise hf
  exact (eq.unique (outer i j)) ▸ hsum.hasSum

end LatticeBlockDistribution

namespace LatticeBlockExponential
open LatticeBlockDistribution

theorem generating (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (small : a+b<1) :
    HasSum (fun p : ℕ × ℕ => ((p.1+p.2).choose p.1:ℝ)*a^p.1*b^p.2) (1/(1-a-b)) := by
  have h1 : 0<1-b := by linarith
  let f (p : ℕ × ℕ) : ℝ := ((p.1+p.2).choose p.1:ℝ)*a^p.1*b^p.2
  let g (u : ℕ) : ℝ := (1/(1-b))*(a/(1-b))^u
  have inside (u : ℕ) : HasSum (fun l : ℕ => f (u,l)) (g u) := by
    have e := (hasSum_choose_mul_geometric_of_norm_lt_one u
      (show ‖b‖<1 by rw [Real.norm_eq_abs,abs_of_nonneg hb]; linarith)).mul_left (a^u)
    convert! e using 1
    · funext l; dsimp [f]; rw [Nat.add_comm u l]; ring
    · dsimp [g]; rw [div_pow,pow_succ]; field_simp
  have outer : HasSum g (1/(1-a-b)) := by
    have e := (hasSum_geometric_of_lt_one (div_nonneg ha h1.le)
      ((div_lt_one h1).mpr (by linarith : a<1-b))).mul_left (1/(1-b))
    convert! e using 1
    have id : (1-b)*(1-a/(1-b))=1-a-b := by field_simp; ring
    rw [←id]; simp [one_div,mul_comm]
  have hsum : Summable f := (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
    ⟨fun u => (inside u).summable,by simpa only [(inside _).tsum_eq] using outer.summable⟩
  exact ((hsum.hasSum.prod_fiberwise inside).unique outer) ▸ hsum.hasSum

theorem exponential : HasSum (fun p : ℕ × ℕ => (6/5:ℝ)^(p.1+p.2)*mass p) (5/2) := by
  have h := (generating (3/10) (3/5) (by norm_num) (by norm_num) (by norm_num)).mul_left (1/4:ℝ)
  convert! h using 1
  · funext p
    unfold mass
    rw [pow_add,pow_succ,show (3/10:ℝ)=(6/5)*(1/4) by norm_num,show (3/5:ℝ)=(6/5)*(1/2) by norm_num,mul_pow,mul_pow]
    ring
  · norm_num
end LatticeBlockExponential

namespace LatticeLawMoments
open LatticeBlockDistribution

theorem probability : HasSum mass 1 := by simpa using factorial_moments 0 0
theorem meanU : HasSum (fun p => (p.1:ℝ)*mass p) 1 := by simpa using factorial_moments 1 0
theorem meanL : HasSum (fun p => (p.2:ℝ)*mass p) 2 := by simpa using factorial_moments 0 1
theorem meanUL : HasSum (fun p => (p.1:ℝ)*(p.2:ℝ)*mass p) 4 := by
  convert! factorial_moments 1 1 using 1 <;> norm_num [Nat.choose]

theorem choose_two (n : ℕ) : 2*(n.choose 2:ℝ)=(n:ℝ)^2-n := by
  cases n with
  | zero => norm_num
  | succ t =>
    have h := Nat.choose_succ_right_eq (t+1) 1
    simp only [Nat.choose_one_right,Nat.add_sub_cancel] at h
    have cast : ((t+1).choose 2:ℝ)*2=((t:ℝ)+1)*t := by exact_mod_cast h
    push_cast; nlinarith

theorem varU : HasSum (fun p => ((p.1:ℝ)-1)^2*mass p) 2 := by
  have h := (((factorial_moments 2 0).mul_left (2:ℝ)).sub meanU).add probability
  convert! h using 1
  · funext p
    simp only [Nat.choose_zero_right,Nat.cast_one,mul_one,Pi.add_apply,Pi.sub_apply]
    have := choose_two p.1
    linear_combination (norm := ring) -(mass p)*this
  · norm_num

theorem varL : HasSum (fun p => (2-(p.2:ℝ))^2*mass p) 6 := by
  have h := (((factorial_moments 0 2).mul_left (2:ℝ)).sub (meanL.mul_left 3)).add (probability.mul_left 4)
  convert! h using 1
  · funext p
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Pi.add_apply,Pi.sub_apply]
    have := choose_two p.2
    linear_combination (norm := ring) -(mass p)*this
  · norm_num

theorem centeredU : HasSum (fun p => ((p.1:ℝ)-1)*mass p) 0 := by
  simpa only [sub_mul,one_mul,sub_self] using meanU.sub probability
theorem centeredL : HasSum (fun p => (2-(p.2:ℝ))*mass p) 0 := by
  simpa only [sub_mul,mul_one,sub_self] using (probability.mul_left 2).sub meanL
theorem covUL : HasSum (fun p => ((p.1:ℝ)-1)*(2-(p.2:ℝ))*mass p) (-2) := by
  have h := (((meanU.mul_left 2).sub meanUL).sub (probability.mul_left 2)).add meanL
  convert! h using 1
  · funext p; ring
  · norm_num
end LatticeLawMoments

namespace LatticeWedge
open LatticeBlockDistribution LatticeLawMoments
open scoped RealInnerProductSpace
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def whiten (h j : ℝ) : Plane := !₂[Real.sqrt 2*h/2,(h+j)/2]
noncomputable def incr (p : ℕ × ℕ) := whiten ((p.1:ℝ)-1) (2-(p.2:ℝ))

theorem centered0 : HasSum (fun p => incr p 0*mass p) 0 := by
  convert! centeredU.mul_left (Real.sqrt 2/2) using 1
  · funext p; simp [incr,whiten]; ring
  · ring
theorem centered1 : HasSum (fun p => incr p 1*mass p) 0 := by
  convert! (centeredU.add centeredL).mul_left (1/2:ℝ) using 1
  · funext p; simp [incr,whiten]; ring
  · ring

theorem unit0 : HasSum (fun p => (incr p 0)^2*mass p) 1 := by
  convert! varU.mul_left (1/2:ℝ) using 1
  · funext p; simp [incr,whiten,div_pow,mul_pow,Real.sq_sqrt]; ring
  · norm_num
theorem unit1 : HasSum (fun p => (incr p 1)^2*mass p) 1 := by
  convert! ((varU.add (covUL.mul_left 2)).add varL).mul_left (1/4:ℝ) using 1
  · funext p; simp [incr,whiten]; ring
  · norm_num
theorem orthogonal : HasSum (fun p => incr p 0*incr p 1*mass p) 0 := by
  convert! (varU.add covUL).mul_left (Real.sqrt 2/4) using 1
  · funext p; simp [incr,whiten]; ring
  · ring

theorem angle : InnerProductGeometry.angle (whiten 1 0) (whiten 0 1)=Real.arctan (Real.sqrt 2) := by
  have norm1 : ‖whiten 1 0‖=Real.sqrt 3/2 := by
    have h := EuclideanSpace.real_norm_sq_eq (whiten 1 0)
    have sq : ‖whiten 1 0‖^2=3/4 := h.trans (by norm_num [Fin.sum_univ_two,whiten,div_pow,Real.sq_sqrt])
    have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [norm_nonneg (whiten 1 0),Real.sqrt_nonneg 3]
  have norm2 : ‖whiten 0 1‖=1/2 := by
    have h := EuclideanSpace.real_norm_sq_eq (whiten 0 1)
    have sq : ‖whiten 0 1‖^2=1/4 := h.trans (by norm_num [Fin.sum_univ_two,whiten])
    nlinarith [norm_nonneg (whiten 0 1)]
  have inner : inner ℝ (whiten 1 0) (whiten 0 1)=1/4 := by
    norm_num [PiLp.inner_apply,Fin.sum_univ_two,whiten,Real.inner_apply]
  rw [InnerProductGeometry.angle,inner,norm1,norm2]
  have cos : Real.cos (Real.arctan (Real.sqrt 2))=(1/4)/(Real.sqrt 3/2*(1/2)) := by
    rw [Real.cos_arctan,Real.sq_sqrt (by norm_num)]
    norm_num; ring
  rw [←cos,Real.arccos_cos (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
    (by linarith [Real.arctan_lt_pi_div_two (Real.sqrt 2),Real.pi_pos])]
end LatticeWedge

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
open LatticeWedge LatticeLawMoments LatticeBlockDistribution

noncomputable def increment (p : ℕ × ℕ) : ℂ := point ((p.1:ℝ)-1) (2-(p.2:ℝ))
theorem inc_re (p : ℕ × ℕ) : (increment p).re=incr p 1 := by simp [increment,point,incr,whiten]
theorem inc_im (p : ℕ × ℕ) : (increment p).im=incr p 0 := by simp [increment,point,incr,whiten]

theorem first_complex : HasSum (fun p => increment p*(mass p:ℂ)) 0 := by
  apply (Complex.hasSum_iff _ _).2
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero,
    Complex.zero_re,Complex.zero_im,inc_re,inc_im]
  exact ⟨centered1,centered0⟩

theorem second_complex : HasSum (fun p => increment p^2*(mass p:ℂ)) 0 := by
  apply (Complex.hasSum_iff _ _).2
  constructor
  · convert! unit1.sub unit0 using 1
    · funext p; simp [sq,Complex.mul_re,inc_re,inc_im]; ring
    · norm_num
  · convert! orthogonal.mul_left (2:ℝ) using 1
    · funext p; simp [sq,Complex.mul_im,inc_re,inc_im]; ring
    · norm_num

/-- The Taylor polynomial of degree two has exactly the unperturbed mean for one block. -/
theorem mean_quadratic (z : ℂ) :
    HasSum (fun p => quadratic z (increment p)*(mass p:ℂ)) (z^(order:ℂ)) := by
  have h0 : HasSum (fun p => (mass p:ℂ)) 1 := by simpa only [Complex.ofReal_one] using Complex.hasSum_ofReal.mpr probability
  have h := ((h0.mul_left (jet 0 z)).add (first_complex.mul_left (jet 1 z))).add
    (second_complex.mul_left (jet 2 z/2))
  convert! h using 1
  · funext p; dsimp [quadratic]; ring
  · simp [jet,falling]
end LatticeHarmonicProfile

namespace LatticeHarmonicProfile
open Real Complex Filter LatticeBlockDistribution LatticeBlockExponential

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
open Real Complex Filter Set LatticeBlockDistribution LatticeBlockExponential

private theorem size_bound (p : ℕ × ℕ) : ‖increment p‖≤3*((p.1+p.2+1:ℕ):ℝ) := by
  have u : 0≤(p.1:ℝ) := Nat.cast_nonneg _
  have l : 0≤(p.2:ℝ) := Nat.cast_nonneg _
  have r : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have r0 := Real.sqrt_nonneg 2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [increment,point,Nat.cast_add,Nat.cast_one]
  have hr : |(((p.1:ℝ)-1)+(2-(p.2:ℝ)))/2| ≤ ((p.1:ℝ)+p.2+1) := abs_le.mpr ⟨by linarith,by linarith⟩
  have hu : |(p.1:ℝ)-1| ≤ (p.1:ℝ)+1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hi : |Real.sqrt 2*((p.1:ℝ)-1)/2| ≤ (p.1:ℝ)+1 := by
    rw [abs_div,abs_mul,abs_of_nonneg r0,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul r hu (abs_nonneg _) (by norm_num : (0:ℝ)≤2)]
  linarith


theorem jump_moment (s : ℝ) (hs : 0 ≤ s) (hs4 : s≤4) :
    Summable (fun p => ‖increment p‖^s*mass p) := by
  obtain ⟨B,hB⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<6/5)).bddAbove_range
  have major (n : ℕ) : ((n+1:ℕ):ℝ)^4 ≤ B*(6/5:ℝ)^(n+1) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact hB ⟨n+1,rfl⟩
  have ssum := (exponential.summable.mul_left (3^4*B*(6/5:ℝ)))
  apply Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (nonneg p)) _ ssum
  intro p
  change _ ≤ (3^4*B*(6/5:ℝ))*((6/5:ℝ)^(p.1+p.2)*mass p)
  have hsize := size_bound p
  let T : ℝ := 3*((p.1+p.2+1:ℕ):ℝ)
  have h1 : 1≤T := by dsimp [T]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
  have m : ‖increment p‖^s ≤ T^4 := by
    calc
      _ ≤ T^s := Real.rpow_le_rpow (norm_nonneg _) hsize hs
      _ ≤ T^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs4
      _ = _ := by norm_num
  unfold T at m
  rw [mul_pow] at m
  calc
    _ ≤ (3^4*(B*(6/5:ℝ)^(p.1+p.2+1)))*mass p := by
      apply mul_le_mul_of_nonneg_right _ (nonneg p)
      exact m.trans (mul_le_mul_of_nonneg_left (major _) (by positivity))
    _ = _ := by rw [pow_succ]; ring

/-- For the actual A361190 block law, the free one-step mean differs from the
harmonic profile by O(|z|^(p-3)) uniformly in the covariance-normalized wedge, |z|≥1. -/
theorem mean_defect :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, ‖z‖≤2*z.re → 1≤‖z‖ →
    ∃ m : ℂ, HasSum (fun p => (z+increment p)^(order:ℂ)*(mass p:ℂ)) m ∧
      ‖m-z^(order:ℂ)‖ ≤ C*‖z‖^(order-3) := by
  let m3 (p : ℕ × ℕ) := ‖increment p‖^(3:ℕ)*mass p
  let mp (p : ℕ × ℕ) := ‖increment p‖^order*mass p
  have s3 : Summable m3 := by simpa [m3] using jump_moment 3 (by norm_num) (by norm_num)
  have sp : Summable mp := jump_moment order order_pos.le order_bounds.2.le
  have cn : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have dn : 0≤largeConstant := by unfold largeConstant; positivity
  have sn : 0 ≤ ∑' p, m3 p := tsum_nonneg (fun p => mul_nonneg (pow_nonneg (norm_nonneg _) _) (nonneg p))
  have pn : 0 ≤ ∑' p, mp p := tsum_nonneg (fun p => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (nonneg p))
  refine ⟨smallConstant*(∑' p, m3 p)+largeConstant*(∑' p, mp p),by positivity,?_⟩
  intro z hz hr
  let R := ‖z‖^(order-3)
  let err (p : ℕ × ℕ) := ((z+increment p)^(order:ℂ)-quadratic z (increment p))*(mass p:ℂ)
  let g (p : ℕ × ℕ) := (smallConstant*R)*m3 p+largeConstant*mp p
  have sg : Summable g := (s3.mul_left _).add (sp.mul_left _)
  have bound (p : ℕ × ℕ) : ‖err p‖≤g p := by
    have h := mul_le_mul_of_nonneg_right (all_jumps z (increment p) hz (by linarith)) (nonneg p)
    simp only [err,norm_mul,Complex.norm_real,Real.norm_of_nonneg (nonneg p),g,m3,mp,R]
    nlinarith only [h]
  have se := sg.of_norm_bounded bound
  have sN : Summable (fun p => ‖err p‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound sg
  refine ⟨(∑' p, err p)+z^(order:ℂ),?_,?_⟩
  · convert! se.hasSum.add (mean_quadratic z) using 1
    funext p; dsimp [err]; ring
  · rw [add_sub_cancel_right]
    have v := (norm_tsum_le_tsum_norm sN).trans (sN.tsum_le_tsum bound sg)
    have total := (((s3.hasSum.mul_left (smallConstant*R)).add (sp.hasSum.mul_left largeConstant)).tsum_eq)
    change (∑' p, g p)=_ at total
    rw [total] at v
    have one : 1≤R := Real.one_le_rpow hr (by linarith [order_bounds.1])
    change _ ≤ _*R
    nlinarith only [v,mul_nonneg (mul_nonneg dn pn) (sub_nonneg.mpr one)]
/-- The normalization sends the original cone into the right half-plane with a fixed margin. -/
theorem point_margin {h j : ℝ} (hh : 0≤h) (hj : 0≤j) :
    ‖point h j‖≤2*(point h j).re := by
  have e := Complex.sq_norm_sub_sq_re (point h j)
  change ‖point h j‖^2-((h+j)/2)^2=(Real.sqrt 2*h/2)^2 at e
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at e
  change ‖point h j‖≤2*((h+j)/2)
  nlinarith [norm_nonneg (point h j),sq_nonneg h,sq_nonneg j,mul_nonneg hh hj]

/-- One unrestricted block, starting in the translated original quadrant. The result
is the real harmonic test function that enters the discrete harmonic-correction construction. -/
theorem cone_drift :
    ∃ C : ℝ, 0≤C ∧ ∀ h j : ℝ, 0≤h → 0≤j → 2≤h+j →
      ∃ a : ℝ, HasSum (fun p => profile (point h j+increment p)*mass p) a ∧
        |a-profile (point h j)| ≤ C*‖point h j‖^(order-3) := by
  obtain ⟨C,hC,H⟩ := mean_defect
  refine ⟨C,hC,?_⟩
  intro h j hh hj hs
  have hr := Complex.re_le_norm (point h j)
  change (h+j)/2 ≤ ‖point h j‖ at hr
  obtain ⟨m,hm,bd⟩ := H (point h j) (point_margin hh hj) (by linarith)
  refine ⟨m.im,?_,?_⟩
  · have e := ((Complex.hasSum_iff _ _).1 hm).2
    simpa [profile,Complex.mul_im] using e
  · exact (Complex.abs_im_le_norm (m-(point h j)^(order:ℂ))).trans bd

end LatticeHarmonicProfile

#print axioms LatticeHarmonicProfile.order_bounds
#print axioms LatticeHarmonicProfile.harmonic_extension
#print axioms LatticeHarmonicProfile.positive_inside
#print axioms LatticeHarmonicProfile.wall_values
#print axioms LatticeHarmonicProfile.derivative_size
#print axioms LatticeHarmonicProfile.local_taylor
#print axioms LatticeHarmonicProfile.mean_quadratic
#print axioms LatticeHarmonicProfile.all_jumps
#print axioms LatticeHarmonicProfile.cone_drift
