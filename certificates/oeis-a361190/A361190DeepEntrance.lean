import A361190DualHarmonic
import A361190SurvivalUpper

namespace LatticeWallGrowth
open Real Complex LatticeHarmonicProfile
abbrev Site := LatticeWalkGreen.Site
def depth (x : Site) : ℝ := min ((x.1:ℝ)+1) ((x.2:ℝ)+2)
def size (x : Site) : ℝ := (x.1:ℝ)+x.2+4

private theorem arctan_bound {x y : ℝ} (h : x ≤ y) : Real.arctan y-Real.arctan x  ≤  y-x := by
  have lip : LipschitzWith 1 Real.arctan := lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan (by
    intro t; rw [Real.deriv_arctan,←NNReal.coe_le_coe]
    change ‖1/(1+t^2)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg t]))
  have b := lip.dist_le_mul y x
  simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.arctan_strictMono.monotone h))] using b

private theorem arg_point {a b : ℝ} (h : 0<a+b) :
    (point a b).arg=Real.arctan (Real.sqrt 2*a/(a+b)) := by
  have re : 0<(point a b).re := by change 0<(a+b)/2; positivity
  rw [←Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)),Complex.tan_arg]
  congr 1; change Real.sqrt 2*a/2/((a+b)/2)=_; field_simp

theorem near_wall {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    profile (point a b)  ≤  (Real.sqrt 2*order)*min a b*(a+b)^(order-1) := by
  let t := a+b
  let h := Real.sqrt 2*a/t
  let u := Real.arctan h
  have tp : 0<t := by dsimp [t]; positivity
  have v : 0 ≤ h := by dsimp [h]; positivity
  have w : h ≤ Real.sqrt 2 := by dsimp [h]; apply (div_le_iff₀ tp).mpr; dsimp [t]; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hb.le]
  have up : 0 ≤ u := Real.arctan_nonneg.mpr v
  have ut : u ≤ theta := Real.arctan_strictMono.monotone w
  have lo : u ≤ h := by simpa [u] using arctan_bound v
  have hi : theta-u ≤ Real.sqrt 2-h := arctan_bound w
  have sib (z : ℝ) (hz : 0 ≤ z) : Real.sin z ≤ z :=
    (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hz))
  have s1 : Real.sin (u*order)  ≤  h*order := (sib _ (mul_nonneg up order_pos.le)).trans (mul_le_mul_of_nonneg_right lo order_pos.le)
  have s2 : Real.sin (u*order)  ≤  (Real.sqrt 2-h)*order := by
    have e : (theta-u)*order=Real.pi-u*order := by rw [sub_mul,order_angle]
    calc
      _ = Real.sin ((theta-u)*order) := by rw [e,Real.sin_pi_sub]
      _  ≤  _ := (sib _ (mul_nonneg (sub_nonneg.mpr ut) order_pos.le)).trans (mul_le_mul_of_nonneg_right hi order_pos.le)
  have sb : Real.sin (u*order)  ≤  (Real.sqrt 2*order)*min a b/t := by
    rcases le_total a b with ab|ba
    · rw [min_eq_left ab]; apply s1.trans_eq; dsimp [h]; ring
    · rw [min_eq_right ba]; apply s2.trans_eq; dsimp [h,t]; field_simp; ring
  have nb := point_margin ha.le hb.le
  change ‖point a b‖ ≤ 2*(t/2) at nb
  have sizeb := Real.rpow_le_rpow (norm_nonneg _) (by linarith only [nb] : ‖point a b‖ ≤ t) order_pos.le
  rw [polar,arg_point tp]
  change ‖point a b‖^order*Real.sin (u*order) ≤ _
  calc
    _  ≤  ‖point a b‖^order*((Real.sqrt 2*order)*min a b/t) := mul_le_mul_of_nonneg_left sb (by positivity)
    _  ≤  t^order*((Real.sqrt 2*order)*min a b/t) := by gcongr <;> positivity [order_pos]
    _ = _ := by
      rw [show order=(order-1)+1 by ring,Real.rpow_add tp,Real.rpow_one]
      change _= (Real.sqrt 2*((order-1)+1))*min a b*t^(((order-1)+1)-1)
      rw [show (order-1)+1-1=order-1 by ring]; field_simp <;> ring

private theorem polynomial {a b t d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (atop : a ≤ t) (btop : b ≤ t)
    (small : min a b  ≤  d) : LatticeWalkGreen.barrier a b  ≤  11*d*t^2 := by
  have dn : 0 ≤ d := (le_min ha hb).trans small
  have tn := ha.trans atop
  have prod : a*b ≤ d*t := by
    rcases le_total a b with le|le
    · rw [min_eq_left le] at small; gcongr
    · rw [min_eq_right le] at small; rw [mul_comm]; gcongr
  unfold LatticeWalkGreen.barrier
  calc
    _  ≤  (d*t)*(7*t+4*t) := by gcongr
    _ = _ := by ring

private theorem common {a b B : ℝ} (x : Site) (ha : a=(x.1:ℝ)+1) (hB : B=(x.2:ℝ)+2)
    (hb : 0<b) (le : b ≤ B) (extra : ℝ) (extraB : extra  ≤  depth x*(size x)^2)
    {D : ℝ} (hD : 0 ≤ D) :
    profile (point a b)+D*(LatticeWalkGreen.barrier a B+extra)
       ≤  (Real.sqrt 2*order+12*D)*depth x*(size x)^(order-1) := by
  subst a; subst B
  let A := (x.1:ℝ)+1
  let J := (x.2:ℝ)+2
  have ap : 0<A := by dsimp [A]; positivity
  have jp : 0<J := by dsimp [J]; positivity
  have d0 : 0 ≤ depth x := le_min ap.le jp.le
  have sp : 1 ≤ size x := by dsimp [size]; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have ab : A+b ≤ size x := by dsimp [size,A]; linarith
  have aT : A ≤ size x := by linarith
  have jT : J ≤ size x := by dsimp [size,J]; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have small : min A b  ≤  depth x := min_le_min_left _ le
  have p : (size x)^2  ≤  (size x)^(order-1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le sp (show (2:ℝ) ≤ order-1 by linarith [order_bounds.1])
  have pro := polynomial ap.le jp.le aT jT (show min A J ≤ depth x from le_rfl)
  have u := near_wall ap hb
  have ub : profile (point A b)  ≤  (Real.sqrt 2*order)*depth x*(size x)^(order-1) := by
    apply u.trans; gcongr <;> first | exact small | exact ab | positivity [order_pos] | linarith [order_bounds.1]
  have vb : LatticeWalkGreen.barrier A J+extra  ≤  12*depth x*(size x)^(order-1) := by
    have v := mul_le_mul_of_nonneg_left p d0
    linarith only [v,extraB,pro]
  nlinarith only [ub,mul_le_mul_of_nonneg_left vb hD]

theorem forward {H : LatticeWalkGreen.Field} {D : ℝ} (hD : 0 ≤ D)
    (est : ∀ x, |H x-LatticeDiscreteProfile.u x|  ≤  D*LatticeWalkGreen.V x) (x) :
    H x ≤ (Real.sqrt 2*order+12*D)*depth x*(size x)^(order-1) := by
  let a := (x.1:ℝ)+1
  let b := (x.2:ℝ)+1
  have base := common x (a:=a) rfl (B:=(x.2:ℝ)+2) rfl (b:=b) (by dsimp [b]; positivity)
    (by dsimp [b]; linarith) 0 (by unfold depth size; positivity) hD
  have vb : LatticeWalkGreen.V x  ≤  LatticeWalkGreen.barrier a ((x.2:ℝ)+2) := by
    unfold LatticeWalkGreen.V LatticeWalkGreen.barrier; dsimp [a]; gcongr <;> linarith
  have h := (abs_le.mp (est x)).2
  change H x-profile (point a b) ≤ _ at h
  linarith only [h,base,mul_le_mul_of_nonneg_left vb hD]

theorem backward {H : LatticeWalkGreen.Field} {D : ℝ} (hD : 0 ≤ D)
    (est : ∀ x, |H x-LatticeDualGeometry.u x|  ≤  D*LatticeDualBarrier.Vdual x) (x) :
    H x ≤ (Real.sqrt 2*order+12*D)*depth x*(size x)^(order-1) := by
  let a := (x.1:ℝ)+1
  let b := LatticeDualCoordinates.ordinate x.2
  let t := a^2*(1-(1/2:ℝ)^(x.2+2))
  have asize : a ≤ size x := by dsimp [a,size]; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have dep : 1 ≤ depth x := by unfold depth; apply le_min <;> linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have ts : t ≤ depth x*(size x)^2 := by
    calc
      _  ≤  a^2*1 := by dsimp [t]; gcongr; linarith [show 0 ≤ (1/2:ℝ)^(x.2+2) by positivity]
      _  ≤  (size x)^2*depth x := by gcongr <;> dsimp [a] <;> positivity
      _ = _ := by ring
  have base := common x (a:=a) rfl (B:=(x.2:ℝ)+2) rfl (b:=b)
    (by dsimp [b]; linarith [LatticeDualCoordinates.ordinate_pos x.2,Nat.cast_nonneg (α:=ℝ) x.2])
    (LatticeDualGeometry.ordinate_upper x.2) t ts hD
  have h := (abs_le.mp (est x)).2
  change H x-profile (point a b) ≤ D*(LatticeWalkGreen.barrier a ((x.2:ℝ)+2)+t) at h
  linarith only [h,base]
end LatticeWallGrowth

namespace LatticeHarmonicLift
open LatticeTiltBarrier
open LatticeHarmonicProfile (order order_pos order_bounds)
open LatticeStripStop (Field power)
def size (x : Site) : ℝ := x.1+x.2+4
def depth (x : Site) : ℝ := min ((x.1:ℝ)+1) ((x.2:ℝ)+2)
noncomputable def lift (h : LatticeWalkGreen.Field) (x : Site) : ℝ :=
  if good x then h (x.1.toNat,x.2.toNat) else 0

private theorem step (r : Bool) (H : LatticeWalkGreen.Field) (i j : ℕ) :
    Q r (lift H) (i,j) = (if r then LatticeDualBarrier.R H (i,j) else LatticeWalkGreen.T H (i,j)) := by
  rcases j with _ | (_ | j)
  all_goals cases i <;> cases r
  all_goals simp (disch := omega) [Q,free,lift,sign,good,LatticeWalkGreen.T,LatticeDualBarrier.R]
  all_goals try split_ifs <;> try omega
  all_goals congr 8 <;> omega

structure Witness (r : Bool) (H : Field) (C : ℝ) : Prop where
  pos : ∀ x,good x → 0<H x
  off : ∀ x,¬good x → H x=0
  harm : ∀ x,Q r H x=H x
  coeff : 0<C
  wall : ∀ x,good x → H x ≤ C*depth x*(size x)^(order-1)

theorem exists_witness (r : Bool) : ∃ H C, Witness r H C := by
  have nn : ∃ h : LatticeWalkGreen.Field, ∃ C : ℝ, (∀ x,0<h x) ∧ 0<C ∧
    (∀ x, (if r then LatticeDualBarrier.R h x else LatticeWalkGreen.T h x)=h x) ∧
    (∀ x,h x ≤ C*LatticeWallGrowth.depth x*(LatticeWallGrowth.size x)^(order-1)) := by
    cases r with
    | false =>
      obtain ⟨h,pos,har,⟨D,hD,b⟩,_⟩ := LatticeDiscreteProfile.positive_harmonic
      exact ⟨h,_,pos,by positivity [order_pos],har,LatticeWallGrowth.forward hD b⟩
    | true =>
      obtain ⟨h,pos,har,⟨D,hD,b⟩,_⟩ := LatticeDualPositive.positive_reverse
      exact ⟨h,_,pos,by positivity [order_pos],har,LatticeWallGrowth.backward hD b⟩
  obtain ⟨h,C,pos,c,har,bd⟩ := nn
  refine ⟨lift h,C,⟨fun x hx => by simpa [lift,hx] using pos (x.1.toNat,x.2.toNat),
    fun x hx => by simp [lift,hx],?_,c,?_⟩⟩
  · intro x
    by_cases hx : good x
    · rcases x with ⟨i,j⟩
      obtain ⟨hi,hj⟩ := hx
      lift i to ℕ using hi
      lift j to ℕ using hj
      rw [step,har]; simp [lift,good]
    · simp [Q,lift,hx]
  · intro x hx
    rcases x with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := hx
    lift i to ℕ using hi
    lift j to ℕ using hj
    simpa [lift,good,LatticeWallGrowth.size,LatticeWallGrowth.depth,depth,size] using bd (i,j)

theorem size_pos {x} (hx : good x) : 1 ≤ size x := by
  have a : (0:ℝ) ≤ x.1 := by exact_mod_cast hx.1
  have b : (0:ℝ) ≤ x.2 := by exact_mod_cast hx.2
  unfold size; linarith

theorem growth {r H C} (h : Witness r H C) (x) (hx : good x) : H x ≤ C*(size x)^order := by
  have d : depth x ≤ size x := by
    apply (min_le_left ..).trans
    dsimp [size]; linarith [show (0:ℝ) ≤ x.2 by exact_mod_cast hx.2]
  have pos : 0< size x := lt_of_lt_of_le zero_lt_one (size_pos hx)
  calc
    _  ≤  _ := h.wall x hx
    _  ≤  C*size x*(size x)^(order-1) := by gcongr; exact h.coeff.le
    _ = _ := by
      rw [mul_assoc,show size x*(size x)^(order-1)=(size x)^((order-1)+1) by
        rw [Real.rpow_add pos,Real.rpow_one,mul_comm],sub_add_cancel]

theorem fixed {r H C} (h : Witness r H C) (n : ℕ) (x) : power good r H n x=H x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa only [power,funext ih,Q] using h.harm x
end LatticeHarmonicLift

namespace LatticeGaussian
open LatticeTiltBarrier LatticeStripStop LatticeStripTail Real
def level (x : Site) : ℝ := x.1+x.2+4
noncomputable def tilt (b : ℝ) (x : Site) := Real.exp (b*level x)

theorem free_tilt (r : Bool) (b : ℝ) (x : Site) :
    free r (tilt b) x = Real.cosh b * tilt b x := by
  let d := sign r
  have u : level (x.1+d,x.2)=level x+d := by unfold level; push_cast; ring
  have v : level (x.1-d,x.2+2*d)=level x+d := by unfold level; push_cast; ring
  have w : level (x.1,x.2-d)=level x-d := by unfold level; push_cast; ring
  change tilt b (x.1+d,x.2)/4+tilt b (x.1-d,x.2+2*d)/4+tilt b (x.1,x.2-d)/2=_
  rw [tilt,tilt,tilt,u,v,w,mul_add,mul_sub,Real.exp_add,Real.exp_sub,Real.cosh_eq]
  cases r <;> norm_num [tilt,d,LatticeTiltBarrier.sign,Real.exp_neg] <;> ring

theorem power_tilt (r : Bool) (b : ℝ) (n : ℕ) (x) :
    power good r (tilt b) n x  ≤  Real.exp ((n:ℝ)*b^2/2)*tilt b x := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    simp only [power]; split
    · apply (free_mono r ih x).trans
      rw [free_scale,free_tilt,show ((n+1:ℕ):ℝ)*b^2/2=(n:ℝ)*b^2/2+b^2/2 by push_cast; ring,Real.exp_add]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq b) (Real.exp_pos _).le) (Real.exp_pos _).le
    · unfold tilt; positivity

theorem power_add (A : Site → Prop) [DecidablePred A] (r : Bool) (f g : Field) (n : ℕ) (x) :
    power A r (fun y => f y+g y) n x=power A r f n x+power A r g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,funext ih,free_add]; split <;> simp

noncomputable def beyond (B : ℝ) (f : Field) (x : Site) := if good x ∧ B<level x then f x else 0

theorem weighted_tail {f : Field} {C : ℝ} (hc : 0 ≤ C) (bound : ∀ y, good y → f y ≤ C*level y^4)
    (x : Site) (r : Bool) (n : ℕ) {b : ℝ} (hb : 0<b) (B : ℝ) :
    power good r (beyond B f) n x  ≤  (384*C/b^4)*Real.exp ((n:ℝ)*b^2/2+b*level x-b*B/2) := by
  let a := (384*C/b^4)*Real.exp (-(b*B/2))
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have bd (y : Site) : beyond B f y  ≤  a*tilt b y := by
    unfold beyond; split
    · rename_i h
      have j : 0 ≤ level y := by
        unfold level; linarith [show (0:ℝ) ≤ y.1 by exact_mod_cast h.1.1,show (0:ℝ) ≤ y.2 by exact_mod_cast h.1.2]
      have e := Real.pow_div_factorial_le_exp _ (mul_nonneg (half_pos hb).le j) 4
      norm_num at e
      have vv : level y^4  ≤  384/b^4*Real.exp (b/2*level y) := by
        rw [div_mul_eq_mul_div]; apply (le_div_iff₀ (by positivity)).2
        linear_combination 384*e
      have ex : Real.exp (b/2*level y)  ≤  Real.exp (b*level y-b*B/2) := by
        apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left h.2.le hb.le]
      calc
        _  ≤  _ := bound y h.1
        _  ≤  C*(384/b^4*Real.exp (b*level y-b*B/2)) := by gcongr; exact vv.trans (by gcongr)
        _ = _ := by dsimp [a,tilt]; rw [Real.exp_sub,Real.exp_neg]; ring
    · unfold tilt; positivity
  apply (power_mono good r bd n x).trans
  rw [power_scale]
  apply (mul_le_mul_of_nonneg_left (power_tilt r b n x) ap).trans_eq
  dsimp [a,tilt]; rw [show (n:ℝ)*b^2/2+b*level x-b*B/2= -(b*B/2)+((n:ℝ)*b^2/2+b*level x) by ring,Real.exp_add,Real.exp_add]; ring
end LatticeGaussian

namespace LatticeRadialTail
open LatticeGaussian LatticeTiltBarrier LatticeStripStop Real Filter
open scoped Topology

noncomputable def cutoff (n : ℕ) : ℝ := 8*(Real.sqrt n)*Real.sqrt (Real.log n)

theorem tail {f : Field} {C : ℝ} (hc : 0 ≤ C) (bound : ∀ y, good y → f y ≤ C*level y^4)
    (x : Site) (hx : good x) (r : Bool) (n : ℕ) (hn : 0<n) (logn : 1 ≤ Real.log n) :
    power good r (beyond (cutoff n) f) n x ≤ 384*C*Real.exp (level x)/(n:ℝ) := by
  let v := Real.sqrt (n:ℝ)
  let l := Real.sqrt (Real.log n)
  let b := l/v
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have lp : 0<l := Real.sqrt_pos.mpr (by linarith)
  have vp : 0<v := Real.sqrt_pos.mpr np
  have bp : 0<b := div_pos lp vp
  have vv : v^2=(n:ℝ) := Real.sq_sqrt np.le
  have ll : l^2=Real.log n := Real.sq_sqrt (by linarith)
  have l1 : 1 ≤ l := by nlinarith
  have b1 : b ≤ 1 := by
    apply (div_le_one vp).2
    exact Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos np])
  have sx : 0 ≤ level x := by dsimp [level]; linarith [show (0:ℝ) ≤ x.1 by exact_mod_cast hx.1,show (0:ℝ) ≤ x.2 by exact_mod_cast hx.2]
  have nb : (n:ℝ)*b^2=Real.log n := by dsimp [b]; rw [div_pow,vv,ll]; field_simp
  have br : b*cutoff n/2=4*Real.log n := by
    change l/v*(8*v*l)/2=_; rw [←ll]; field_simp <;> ring
  have ex : Real.exp ((n:ℝ)*b^2/2+b*level x-b*cutoff n/2) ≤ Real.exp (level x)/(n:ℝ)^3 := by
    rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log np,nb,br]
    nlinarith [mul_le_mul_of_nonneg_right b1 sx]
  have coeff : 384*C/b^4 ≤ 384*C*(n:ℝ)^2 := by
    have eq : (n:ℝ)^2*b^4=l^4 := by
      dsimp [b]; rw [←vv]; field_simp <;> ring
    apply (div_le_iff₀ (pow_pos bp 4)).2
    rw [mul_assoc,eq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1)
  apply (weighted_tail hc bound x r n bp (cutoff n)).trans
  calc
    _ ≤ (384*C*(n:ℝ)^2)*(Real.exp (level x)/(n:ℝ)^3) := mul_le_mul coeff ex (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp <;> ring

theorem scales (n : ℕ) (hn : 1 ≤ Real.log n) (np : 0<(n:ℝ)) :
    (cutoff n) ^ LatticeHarmonicProfile.order =
      8^LatticeHarmonicProfile.order*((n:ℝ)*Real.log n)^(LatticeHarmonicProfile.order/2) := by
  have lp : 0 ≤ Real.log n := by linarith
  rw [cutoff,mul_assoc,←Real.sqrt_mul np.le,Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow,←Real.rpow_mul (mul_nonneg np.le lp)]
  congr 2; ring

theorem cutoff_le {e : ℝ} (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, cutoff n ≤ 8*(n:ℝ)^(1/2+e) := by
  have h := (isLittleO_log_rpow_atTop (show 0<2*e by positivity)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hn n1
  have np : 0<(n:ℝ) := by exact_mod_cast n1
  have l : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n1)
  simp only [Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg l,one_mul,abs_of_nonneg (Real.rpow_nonneg np.le _)] at hn
  have ub := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_eq_rpow ((n:ℝ)^(2*e)),←Real.rpow_mul np.le,show (2*e)*(1/2)=e by ring] at ub
  dsimp [cutoff]; rw [Real.rpow_add np,Real.sqrt_eq_rpow]; nlinarith only [mul_le_mul_of_nonneg_left ub (Real.rpow_nonneg np.le (1/2))]
end LatticeRadialTail

namespace LatticeSurvivalLower
open LatticeHarmonicLift LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds order_pos)
open Real Filter
open scoped Topology

theorem log_ready : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)

private theorem quartic {r H C} (h : Witness r H C) (y : Site) (hy : good y) : H y ≤ C*level y^4 := by
  apply (growth h _ hy).trans
  apply mul_le_mul_of_nonneg_left _ h.coeff.le
  change (size y)^order ≤ (size y)^4
  simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le (size_pos hy) order_bounds.2.le

theorem weighted_tail_zero {r H C} (h : Witness r H C) (x : Site) (hx : good x) :
    Tendsto (fun n => power good r (beyond (cutoff n) H) n x) atTop (𝓝 0) := by
  have lim := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (384*C*Real.exp (level x))
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards with n
    have b (y : Site) : 0≤beyond (cutoff n) H y := by
      unfold beyond; split
      · rename_i hy; exact (h.pos y hy.1).le
      · rfl
    have e := power_mono good r b n x
    have z := power_scale good r 0 (fun _ => 0) n x
    simp only [zero_mul] at z
    rw [z] at e; exact e
  · filter_upwards [log_ready,eventually_ge_atTop 1] with n l hn
    simpa [Function.comp_def,div_eq_mul_inv] using tail h.coeff.le (quartic h) x hx r n hn l

theorem bounded_below {r H C} (h : Witness r H C) (x : Site) (hx : good x) {B : ℝ} (hb : 0≤B) (n : ℕ) :
    H x ≤ (C*B^order)*live good r n x+power good r (beyond B H) n x := by
  have comp (y : Site) : H y ≤ (C*B^order)*(if good y then 1 else 0)+beyond B H y := by
    by_cases g : good y
    · by_cases z : B<level y
      · simp only [if_pos g,one_mul,mul_one,beyond,if_pos (And.intro g z)]
        linarith [mul_nonneg h.coeff.le (Real.rpow_nonneg hb order)]
      · simp only [if_pos g,mul_one,beyond,if_neg (show ¬(good y ∧ B<level y) from fun e => z e.2),add_zero]
        apply (growth h y g).trans
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [size_pos g] : 0 ≤ size y) (show size y ≤ B from le_of_not_gt z) order_pos.le) h.coeff.le
    · simp [h.off y g,beyond,g]
  have e := power_mono good r comp n x
  rwa [fixed h,power_add,power_scale] at e

/-- For either time direction, the surviving mass is at least a constant times
(n log n)^(-p/2) for all sufficiently large n. -/
theorem survival_lower (r : Bool) (x : Site) (hx : good x) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ((n:ℝ)*Real.log n)^(order/2)*live good r n x := by
  obtain ⟨H,C,h⟩ := exists_witness r
  have hp := h.pos x hx
  have cpos := h.coeff
  have e := (weighted_tail_zero h x hx).eventually_lt_const (half_pos hp)
  refine ⟨(H x/2)/(C*8^order),by positivity,?_⟩
  filter_upwards [e,log_ready,eventually_ge_atTop 1] with n small lg hn
  have c0 : 0≤cutoff n := by unfold cutoff; positivity
  have b := bounded_below h x hx c0 n
  rw [scales n lg (by exact_mod_cast hn)] at b
  apply (div_le_iff₀ (by positivity)).2
  linarith only [b,small]
end LatticeSurvivalLower

namespace LatticeDeepEntrance
open Real Filter LatticeGaussian LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeRadialTail
open LatticeHarmonicLift LatticeSurvivalLower
open LatticeHarmonicProfile (order order_bounds order_pos)
open scoped Topology

noncomputable def gate (B d : ℝ) (x : Site) : ℝ :=
  if good x ∧ d ≤ depth x ∧ level x ≤ B then 1 else 0

private theorem decomposition {r H C} (h : Witness r H C) (x : Site) {B d : ℝ}
    (bp : 0 ≤ B) (dp : 0 ≤ d) (n : ℕ) :
    H x ≤ power good r (beyond B H) n x +
      (C*d*B^(order-1))*live good r n x +
      (C*B^order)*power good r (gate B d) n x := by
  let A := C*d*B^(order-1)
  let F := C*B^order
  have ap : 0 ≤ A := by dsimp [A]; positivity [h.coeff]
  have fp : 0 ≤ F := by dsimp [F]; positivity [h.coeff]
  have ns (y) : 0 ≤ beyond B H y := by
    unfold beyond; split <;> first | rename_i hi; exact (h.pos y hi.1).le | rfl
  have bound (y : Site) : H y ≤ (beyond B H y + A*(if good y then 1 else 0)) + F*gate B d y := by
    by_cases g : good y
    · have s0 := size_pos g
      by_cases b : B<level y
      · simp [beyond,gate,g,b,not_le_of_gt b,ap]
      · have bb : size y ≤ B := le_of_not_gt b
        by_cases sd : d ≤ depth y
        · simp only [if_pos g,mul_one,gate,g,sd,le_of_not_gt b,true_and,if_true]
          have gh := (growth h y g).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) bb order_pos.le) h.coeff.le)
          change H y ≤ F at gh
          linarith only [gh,ns y,ap]
        · simp [gate,g,sd,beyond,b]
          apply (h.wall y g).trans
          have cd := mul_nonneg h.coeff.le dp
          dsimp [A]; gcongr <;> first | exact (lt_of_not_ge sd).le | exact bb | exact h.coeff.le | linarith [order_bounds.1]
    · simp [h.off y g,gate,beyond,g]
  have e := power_mono good r bound n x
  rwa [fixed h,power_add,power_add,power_scale,power_scale] at e

private theorem near_boundary_zero (r : Bool) (x : Site) (δ C : ℝ) (hδ : 0<δ) (hc : 0<C) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^(1/2-δ)*(cutoff n)^(order-1)*live good r n x) atTop (𝓝 0) := by
  let ε := min (δ/8) (1/8)
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have e1 : ε ≤ 1/8 := min_le_right ..
  have e2 : ε ≤ δ/8 := min_le_left ..
  let t := order/2-ε
  have tp : 0<t := by dsimp [t]; linarith [order_bounds.1]
  have sub : 2*t<order := by dsimp [t]; linarith
  have gap : 0<δ-ε*order := by nlinarith [mul_lt_mul_of_pos_left order_bounds.2 ep]
  obtain ⟨S,s0,bs⟩ := LatticeSurvivalRate.survival_upper tp sub r x
  let K := C*(8:ℝ)^(order-1)*S
  have lim := (tendsto_rpow_neg_atTop gap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(δ-ε*order))) atTop (𝓝 0) := by simpa using lim.const_mul K
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    have c0 : 0 ≤ cutoff n := by unfold cutoff; positivity
    positivity [(bounds good r n x).1]
  · filter_upwards [cutoff_le ep,eventually_ge_atTop 4] with n cut hn
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have he : 0 ≤ order-1 := by linarith [order_bounds.1]
    have b := bs n hn
    have liveb : live good r n x ≤ S/(n:ℝ)^t := (le_div_iff₀ (Real.rpow_pos_of_pos np _)).2 (by linarith only [b])
    have cu : 0 ≤ cutoff n := by unfold cutoff; positivity
    calc
      _ ≤ C*(n:ℝ)^(1/2-δ)*(8*(n:ℝ)^(1/2+ε))^(order-1)*(S/(n:ℝ)^t) := by gcongr <;> exact (bounds good r n x).1
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) (by positivity),←Real.rpow_mul np.le,div_eq_mul_inv S ((n:ℝ)^t),←Real.rpow_neg np.le]
        dsimp only [K]
        calc
          _ = (C*8^(order-1)*S)*(((n:ℝ)^(1/2-δ)*(n:ℝ)^((1/2+ε)*(order-1)))*(n:ℝ)^(-t)) := by ring
          _ = _ := by rw [←Real.rpow_add np,←Real.rpow_add np]; congr 2; dsimp [t]; ring

/-- Both time directions reach sites of depth n^(1/2-δ) by time n with near-critical mass.
The endpoints also obey the explicit diffusive-logarithmic radial cutoff. -/
theorem deep_entrance (r : Bool) (x : Site) (hx : good x) {δ : ℝ} (hδ : 0<δ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ ((n:ℝ)*Real.log n)^(order/2)*
        power good r (gate (cutoff n) ((n:ℝ)^(1/2-δ))) n x := by
  obtain ⟨H,C,h⟩ := exists_witness r
  have hp := h.pos x hx
  have cpos := h.coeff
  have v := ((weighted_tail_zero h x hx).add (near_boundary_zero r x δ C hδ cpos))
  rw [add_zero] at v
  have e := v.eventually_lt_const (half_pos hp)
  refine ⟨(H x/2)/(C*8^order),by positivity,?_⟩
  filter_upwards [e,log_ready,eventually_ge_atTop 1] with n small lg hn
  have c0 : 0 ≤ cutoff n := by unfold cutoff; positivity
  have b := decomposition h x c0 (Real.rpow_nonneg (Nat.cast_nonneg n) (1/2-δ)) n
  rw [scales n lg (by exact_mod_cast hn)] at b
  apply (div_le_iff₀ (by positivity)).2
  change power good r (beyond (cutoff n) H) n x + C*(n:ℝ)^(1/2-δ)*(cutoff n)^(order-1)*live good r n x < H x/2 at small
  linarith only [b,small]
end LatticeDeepEntrance

namespace LatticeSurvivalLog
open Real Filter LatticeSurvivalLower LatticeTiltBarrier
open LatticeHarmonicProfile (order order_bounds)
open LatticeStripStop (live)
open scoped Topology

theorem logarithmic_exponent (r : Bool) (x : Site) (hx : good x) :
    Tendsto (fun n : ℕ => Real.log (live good r n x)/Real.log n) atTop (𝓝 (-(order/2))) := by
  obtain ⟨c,cp,lb⟩ := survival_lower r x hx
  have ltend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lratio : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ltend
  have constlim (a : ℝ) : Tendsto (fun n : ℕ => a/Real.log n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ltend).const_mul a
  have lowerlim : Tendsto (fun n : ℕ => Real.log c/Real.log n-(order/2)*(1+Real.log (Real.log n)/Real.log n))
      atTop (𝓝 (-(order/2))) := by
    simpa using (constlim (Real.log c)).sub (((tendsto_const_nhds (x:=(1:ℝ))).add lratio).const_mul (order/2))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min (ε/3) (order/4)
  have dp : 0<d := lt_min (by positivity) (by linarith [order_bounds.1])
  have de : d≤ε/3 := min_le_left ..; have dO : d≤order/4 := min_le_right ..
  let t := order/2-d
  have tp : 0<t := by dsimp [t]; linarith [order_bounds.1]
  obtain ⟨C,_,up⟩ := LatticeSurvivalRate.survival_upper tp (by dsimp [t]; linarith) r x
  have cp' : 0<C+1 := by linarith
  have lo := lowerlim.eventually_const_lt (show -(order/2)-ε < -(order/2) by linarith)
  have hi := (constlim (Real.log (C+1))).eventually_lt_const (show 0<ε/2 by positivity)
  filter_upwards [lb,lo,hi,log_ready,eventually_ge_atTop 4] with n nlb nlo nhi nlg hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0<Real.log n := by linarith
  have sp : 0<live good r n x := by
    by_contra! z; have h := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (mul_nonneg np.le lp.le) (order/2)) z
    linarith only [nlb,h,cp]
  have l := Real.log_le_log cp nlb
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos np lp) _).ne' sp.ne',Real.log_rpow (mul_pos np lp),Real.log_mul np.ne' lp.ne'] at l
  have u := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos np t) sp) ((up n hn).trans (show C≤C+1 by linarith))
  rw [Real.log_mul (Real.rpow_pos_of_pos np t).ne' sp.ne',Real.log_rpow np] at u
  rw [Real.dist_eq,abs_lt]
  have ldiv := div_le_div_of_nonneg_right l lp.le
  have udiv := div_le_div_of_nonneg_right u lp.le
  simp only [add_div,mul_add,mul_div_assoc,div_self lp.ne',mul_one] at ldiv udiv
  dsimp only [t] at *
  constructor <;> linarith
end LatticeSurvivalLog

#print axioms LatticeWallGrowth.near_wall
#print axioms LatticeSurvivalLower.survival_lower
#print axioms LatticeDeepEntrance.deep_entrance
#print axioms LatticeSurvivalLog.logarithmic_exponent
