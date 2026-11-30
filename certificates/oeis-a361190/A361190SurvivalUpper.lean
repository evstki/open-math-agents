import A361190PositiveHarmonic

namespace LatticeTiltPower
open Complex Real Metric Set
open LatticeHarmonicProfile (order falling derivative_formula derivative_size)
abbrev Exponent := {q : ℝ // 3<q ∧ q<order}
variable (s : Exponent)

noncomputable def jet (k : ℕ) (w : ℂ) : ℂ := (falling (s:ℝ) k:ℂ)*w^(((s:ℝ):ℂ)-k)
private theorem jet_hasDeriv (k : ℕ) {w : ℂ} (hw : w∈Complex.slitPlane) :
    HasDerivAt (jet s k) (jet s (k+1) w) w := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := ((s:ℝ):ℂ)-k) hw).hasDerivAt.const_mul (falling (s:ℝ) k:ℂ)
  convert! h using 1
  unfold jet
  simp only [falling,Nat.cast_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [sub_add_eq_sub_sub]; ring

noncomputable def quadratic (z v : ℂ) := jet s 0 z + v*jet s 1 z + v^2/2*jet s 2 z
private theorem translated_deriv (b w : ℂ) (hw : 0<w.re) :
    HasDerivAt (fun t => quadratic s t (b-t)) ((b-w)^2/2*jet s 3 w) w := by
  have h := (hasDerivAt_const w b).sub (hasDerivAt_id w)
  have slit : w∈Complex.slitPlane := Or.inl hw
  have q := ((jet_hasDeriv s 0 slit).add (h.mul (jet_hasDeriv s 1 slit))).add
    (((h.pow 2).div_const 2).mul (jet_hasDeriv s 2 slit))
  convert! q using 1
  simp; ring

/-- A uniform cubic Taylor bound up to both walls. The step may cross a wedge wall.
It suffices that its disk avoids the imaginary axis, so the complex power stays analytic. -/
theorem local_taylor (z v : ℂ) (inside : ‖v‖<z.re) :
    ‖(z+v)^((s:ℝ):ℂ) - quadratic s z v‖ ≤
      2*|falling (s:ℝ) 3| * (2*‖z‖)^((s:ℝ)-3)*‖v‖^3 := by
  let b := z+v
  let F := fun w => quadratic s w (b-w)
  let C := (2*‖v‖)^2/2 * (|falling (s:ℝ) 3| * (2*‖z‖)^((s:ℝ)-3))
  have he (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖w-z‖≤‖v‖ := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have re (w : ℂ) (hw : w∈closedBall z ‖v‖) : 0<w.re := by
    have := (Complex.re_le_norm (z-w)).trans ((norm_sub_rev z w) ▸ he w hw)
    simp only [Complex.sub_re] at this; linarith
  have hbound (w : ℂ) (hw : w∈closedBall z ‖v‖) : ‖(b-w)^2/2*jet s 3 w‖≤C := by
    have hbw : ‖b-w‖≤2*‖v‖ := by
      have t := norm_add_le v (z-w)
      rw [norm_sub_rev z w] at t
      have eq : b-w=v+(z-w) := by dsimp [b]; ring
      rw [eq]; linarith [he w hw]
    have hnorm : ‖w‖≤2*‖z‖ := by
      have t := norm_add_le (w-z) z
      rw [sub_add_cancel] at t
      linarith [he w hw,Complex.re_le_norm z]
    have hh : ‖jet s 3 w‖ = |falling (s:ℝ) 3| * ‖w‖^((s:ℝ)-3) := by
      have h := derivative_size (s:ℝ) 3 (Or.inl (re w hw))
      rw [derivative_formula (s:ℝ) 3 (Or.inl (re w hw))] at h
      simpa [jet] using h
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hh,C]
    gcongr
    exact sub_nonneg.mpr s.property.1.le
  have M := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := F)
    (fun w hw => (translated_deriv s b w (re w hw)).differentiableAt)
    (fun w hw => (translated_deriv s b w (re w hw)).deriv ▸ hbound w hw)
    (mem_closedBall_self (norm_nonneg v)) (y:=b) (by simp [b,mem_closedBall,dist_eq_norm])
  have f0 : F z=quadratic s z v := by simp [F,b]
  have f1 : F b=b^((s:ℝ):ℂ) := by simp [F,quadratic,jet,falling]
  rw [f0,f1] at M
  simpa only [b,add_sub_cancel_left] using (M.trans_eq (by dsimp [C,b]; rw [add_sub_cancel_left]; ring))
end LatticeTiltPower

namespace LatticeTiltAngle
open LatticeHarmonicProfile Real Complex
open LatticeTiltPower (Exponent)

noncomputable def phase (s : Exponent) := theta*(s:ℝ)/2
noncomputable def rot (s : Exponent) (w : ℂ) : ℝ := Real.cos (phase s)*w.re+Real.sin (phase s)*w.im
noncomputable def profile (s : Exponent) (z : ℂ) := rot s (z^((s:ℝ):ℂ))

theorem bounded (s : Exponent) (w : ℂ) : |rot s w| ≤ 2*‖w‖ := by
  unfold rot
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have c := mul_le_mul (Real.abs_cos_le_one (phase s)) (Complex.abs_re_le_norm w) (abs_nonneg _) zero_le_one
  have v := mul_le_mul (Real.abs_sin_le_one (phase s)) (Complex.abs_im_le_norm w) (abs_nonneg _) zero_le_one
  linarith

theorem coercive (s : Exponent) :
    0<Real.cos (phase s) ∧ ∀ a b : ℝ, 0≤a → 0≤b → 0<a+b →
      Real.cos (phase s)*‖point a b‖^(s:ℝ) ≤ profile s (point a b) := by
  have sp : 0<(s:ℝ) := by linarith [s.property.1]
  have small := mul_lt_mul_of_pos_left s.property.2 theta_pos
  rw [order_angle] at small
  have phip : 0<phase s := by unfold phase; positivity [theta_pos]
  have phib : phase s<Real.pi/2 := by unfold phase; linarith
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],phib⟩,?_⟩
  intro a b ha hb hab
  let z := point a b
  have re : 0<z.re := by change 0<(a+b)/2; positivity
  have ang : z.arg=Real.arctan (Real.sqrt 2*a/(a+b)) := by
    have lo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re)
    have hi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)
    rw [←Real.arctan_tan lo hi,Complex.tan_arg]
    congr 1
    change Real.sqrt 2*a/2/((a+b)/2)=_
    field_simp
  have bounds : 0≤z.arg ∧ z.arg≤theta := by
    rw [ang]; constructor
    · exact Real.arctan_nonneg.mpr (by positivity)
    · apply Real.arctan_strictMono.monotone
      apply (div_le_iff₀ hab).2; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hb]
  have ab : |z.arg*(s:ℝ)-phase s| ≤ phase s := by
    apply abs_le.mpr
    have h := mul_le_mul_of_nonneg_right bounds.2 sp.le
    have g := mul_nonneg bounds.1 sp.le
    unfold phase; constructor <;> linarith
  have cosb := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos] : phase s ≤ Real.pi) ab
  rw [Real.cos_abs] at cosb
  change Real.cos (phase s)*‖z‖^(s:ℝ) ≤ profile s z
  unfold profile rot
  rw [Complex.cpow_ofReal_re,Complex.cpow_ofReal_im,←mul_assoc,←mul_assoc]
  have h := mul_le_mul_of_nonneg_left cosb (Real.rpow_nonneg (norm_nonneg z) (s:ℝ))
  rw [Real.cos_sub] at h
  linarith only [h]
end LatticeTiltAngle

namespace LatticeTiltDrift
open Real Complex LatticeDiscreteProfile
open LatticeTiltPower (Exponent jet quadratic)
open LatticeHarmonicProfile (falling point order_bounds point_margin)
open LatticeTiltAngle (rot profile)

noncomputable def L : ℝ := ‖up‖+‖down‖+‖leftStep‖+4
theorem L_four : 4≤L := by unfold L; linarith [norm_nonneg up,norm_nonneg down,norm_nonneg leftStep]
noncomputable def E (s : Exponent) := 8*|falling (s:ℝ) 3| * L^3
theorem E_nn (s : Exponent) : 0≤E s := by unfold E L; positivity

private theorem moments : up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem quadratic_mean (s : Exponent) (z d : ℂ) :
    quadratic s z (d*up)/4+quadratic s z (d*down)/4+quadratic s z (d*leftStep)/2=z^((s:ℝ):ℂ) := by
  unfold quadratic
  rw [show jet s 0 z=z^((s:ℝ):ℂ) by simp [jet,falling]]
  linear_combination (d*jet s 1 z/4)*moments.1+(d^2*jet s 2 z/8)*moments.2

private theorem remainder_bd (s : Exponent) {z v : ℂ} (hz : L≤z.re) (hv : ‖v‖<L) :
    |profile s (z+v)-rot s (quadratic s z v)| ≤ E s*‖z‖ := by
  have t := LatticeTiltPower.local_taylor s z v (hv.trans_le hz)
  have e := LatticeTiltAngle.bounded s ((z+v)^((s:ℝ):ℂ)-quadratic s z v)
  have eq : profile s (z+v)-rot s (quadratic s z v)=rot s ((z+v)^((s:ℝ):ℂ)-quadratic s z v) := by
    simp [profile,rot,Complex.sub_re,Complex.sub_im]; ring
  have r : 1≤2*‖z‖ := by linarith [L_four,Complex.re_le_norm z]
  have pow : (2*‖z‖)^((s:ℝ)-3) ≤ 2*‖z‖ := by
    simpa using (Real.rpow_le_rpow_of_exponent_le r (show (s:ℝ)-3 ≤ 1 by linarith [s.property.2,order_bounds.2]))
  rw [eq]
  calc
    _ ≤ _ := e
    _ ≤ 2*(2*|falling (s:ℝ) 3| * (2*‖z‖)^((s:ℝ)-3)*‖v‖^3) := by gcongr
    _ ≤ 2*(2*|falling (s:ℝ) 3| * (2*‖z‖)*L^3) := by gcongr
    _ = _ := by unfold E; ring

theorem drift (s : Exponent) (z d : ℂ) (hz : L≤z.re) (hd : ‖d‖=1) :
    profile s (z+d*up)/4+profile s (z+d*down)/4+profile s (z+d*leftStep)/2
        ≤ profile s z+E s*‖z‖ := by
  have u : ‖d*up‖<L := by rw [norm_mul,hd,one_mul]; unfold L; linarith [norm_nonneg down,norm_nonneg leftStep]
  have v : ‖d*down‖<L := by rw [norm_mul,hd,one_mul]; unfold L; linarith [norm_nonneg up,norm_nonneg leftStep]
  have w : ‖d*leftStep‖<L := by rw [norm_mul,hd,one_mul]; unfold L; linarith [norm_nonneg up,norm_nonneg down]
  have bound (a : ℂ) (h : ‖a‖<L) := (abs_le.mp (remainder_bd s hz h)).2
  have e := congrArg (rot s) (quadratic_mean s z d)
  have avg : rot s (quadratic s z (d*up))/4+rot s (quadratic s z (d*down))/4+
      rot s (quadratic s z (d*leftStep))/2=profile s z := by
    dsimp only [rot,profile] at *
    simp only [Complex.add_im,Complex.add_re,Complex.div_ofNat_re,Complex.div_ofNat_im] at e
    linarith only [e]
  linarith only [avg,bound _ u,bound _ v,bound _ w]
end LatticeTiltDrift

namespace LatticeTiltBarrier
open Real Complex LatticeTiltDrift
open LatticeDiscreteProfile (up down leftStep)
open LatticeHarmonicProfile (point point_margin)
open LatticeTiltPower (Exponent)
open LatticeTiltAngle (profile phase coercive)
open LatticeWalkGreen (barrier)

abbrev Site := ℤ × ℤ
def good (x : Site) : Prop := 0≤x.1 ∧ 0≤x.2
instance (x : Site) : Decidable (good x) := by unfold good; infer_instance
def sign (rev : Bool) : ℤ := if rev then -1 else 1
noncomputable def free (rev : Bool) (f : Site → ℝ) (x : Site) : ℝ :=
  let d := sign rev
  f (x.1+d,x.2)/4+f (x.1-d,x.2+2*d)/4+f (x.1,x.2-d)/2
noncomputable def Q (rev : Bool) (f : Site → ℝ) (x : Site) : ℝ := if good x then free rev f x else 0

noncomputable def raw (s : Exponent) (a b : ℝ) := profile s (point a b)+(4*E s)*barrier a b
noncomputable def major (s : Exponent) (x : Site) :=
  if good x then raw s (x.1+L) (x.2+L) else 0
noncomputable def radius (x : Site) := ‖point ((x.1:ℝ)+L) ((x.2:ℝ)+L)‖

private theorem raw_nn (s : Exponent) {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0≤raw s a b := by
  have u := (coercive s).2 a b ha.le hb.le (by linarith)
  have pos := (coercive s).1
  unfold raw barrier; positivity [le_trans (mul_nonneg pos.le (Real.rpow_nonneg (norm_nonneg _) _)) u,E_nn s]

theorem major_nn (s : Exponent) (x : Site) : 0≤ major s x := by
  unfold major; split
  · rename_i h; obtain ⟨a,b⟩ := h
    apply raw_nn <;> linarith [L_four,show (0:ℝ) ≤ x.1 by exact_mod_cast a,show (0:ℝ) ≤ x.2 by exact_mod_cast b]
  · rfl

theorem lower (s : Exponent) (x : Site) (hx : good x) :
    Real.cos (phase s)*(radius x)^(s:ℝ) ≤ major s x := by
  obtain ⟨ha,hb⟩ := hx
  have a : 0<(x.1:ℝ)+L := by linarith [L_four,show (0:ℝ) ≤ x.1 by exact_mod_cast ha]
  have b : 0<(x.2:ℝ)+L := by linarith [L_four,show (0:ℝ) ≤ x.2 by exact_mod_cast hb]
  rw [major,if_pos (show good x from ⟨ha,hb⟩)]
  apply ((coercive s).2 _ _ a.le b.le (by linarith)).trans
  unfold raw barrier; apply le_add_of_nonneg_right; positivity [E_nn s]

private theorem point_step (a b c d k : ℝ) :
    point (a+k*c) (b+k*d)=point a b+(k:ℂ)*point c d := by
  apply Complex.ext <;> simp [point,Complex.mul_re,Complex.mul_im] <;> ring

theorem raw_step (s : Exponent) {a b : ℝ} (ha : L≤a) (hb : L≤b) (k : ℝ) (hk : k=1 ∨ k= -1) :
    raw s (a+k) b/4+raw s (a-k) (b+2*k)/4+raw s a (b-k)/2 ≤ raw s a b := by
  have zn := point_margin (h:=a) (j:=b) (by linarith [L_four]) (by linarith [L_four])
  change ‖point a b‖ ≤ 2*((a+b)/2) at zn
  have h := drift s (point a b) (k:ℂ) (by change L≤(a+b)/2; linarith)
    (by rcases hk with rfl | rfl <;> norm_num)
  have z1 : point (a+k) b=point a b+(k:ℂ)*up := by simpa [up] using point_step a b 1 0 k
  have z2 : point (a-k) (b+2*k)=point a b+(k:ℂ)*down := by
    simpa [down,sub_eq_add_neg,mul_comm] using point_step a b (-1) 2 k
  have z3 : point a (b-k)=point a b+(k:ℂ)*leftStep := by
    simpa [leftStep,sub_eq_add_neg] using point_step a b 0 (-1) k
  rw [←z1,←z2,←z3] at h
  have loss : (a+b)/4 ≤ barrier a b-(barrier (a+k) b/4+barrier (a-k) (b+2*k)/4+barrier a (b-k)/2) := by
    rcases hk with rfl|rfl <;> unfold barrier <;> ring_nf <;> linarith [L_four]
  have e := mul_le_mul_of_nonneg_left loss (show 0≤4*E s by positivity [E_nn s])
  have r := mul_le_mul_of_nonneg_left zn (E_nn s)
  unfold raw
  linarith only [e,r,h]

private theorem cut (s : Exponent) (x : Site) (hi : -2≤x.1) (hj : -2≤x.2) :
    major s x≤raw s (x.1+L) (x.2+L) := by
  unfold major; split
  · rfl
  · apply raw_nn <;> linarith [L_four,show (-2:ℝ)≤x.1 by exact_mod_cast hi,show (-2:ℝ)≤x.2 by exact_mod_cast hj]

theorem superharmonic (s : Exponent) (rev : Bool) (x : Site) : Q rev (major s) x ≤ major s x := by
  by_cases g : good x
  · obtain ⟨ha,hb⟩ := g
    let d := sign rev
    have sd : d=1 ∨ d= -1 := by cases rev <;> decide +revert
    have sdr : (d:ℝ)=1 ∨ (d:ℝ)= -1 := by rcases sd with h|h <;> simp [h]
    have u := cut s (x.1+d,x.2) (by dsimp; omega) (by dsimp; omega)
    have v := cut s (x.1-d,x.2+2*d) (by dsimp; omega) (by dsimp; omega)
    have w := cut s (x.1,x.2-d) (by dsimp; omega) (by dsimp; omega)
    dsimp only [Prod.fst,Prod.snd] at u v w
    push_cast at u v w
    have r := raw_step s (a:=(x.1:ℝ)+L) (b:=(x.2:ℝ)+L)
      (by linarith [show (0:ℝ) ≤ x.1 by exact_mod_cast ha]) (by linarith [show (0:ℝ) ≤ x.2 by exact_mod_cast hb]) (d:ℝ) sdr
    rw [Q,if_pos (show good x from ⟨ha,hb⟩),major,if_pos (show good x from ⟨ha,hb⟩)]
    change major s (x.1+d,x.2)/4+major s (x.1-d,x.2+2*d)/4+major s (x.1,x.2-d)/2≤_
    simp only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] at u v w r ⊢
    linarith only [u,v,w,r]
  · simp [Q,major,g]
end LatticeTiltBarrier

namespace LatticeStripStop
open LatticeTiltBarrier LatticeTiltPower LatticeTiltAngle
abbrev Field := Site → ℝ

theorem free_mono (rev : Bool) {f g : Field} (h : ∀ x,f x≤g x) (x) : free rev f x≤free rev g x := by
  dsimp only [free]; gcongr <;> apply h

theorem free_add (rev : Bool) (f g : Field) (x) : free rev (fun y => f y+g y) x=free rev f x+free rev g x := by
  unfold free; ring

theorem free_scale (rev : Bool) (a : ℝ) (f : Field) (x) : free rev (fun y => a*f y) x=a*free rev f x := by
  unfold free; ring

noncomputable def power (A : Site → Prop) [DecidablePred A] (rev : Bool) (f : Field) : ℕ → Field
  | 0 => f
  | n+1 => fun x => if A x then free rev (power A rev f n) x else 0

noncomputable def live (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) :=
  power A rev (fun x => if A x then 1 else 0) n

theorem live_step (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) (x) :
    live A rev (n+1) x=if A x then free rev (live A rev n) x else 0 := rfl

theorem bounds (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) (x) : 0≤live A rev n x ∧ live A rev n x≤1 := by
  induction n generalizing x with
  | zero => change _ ≤ (if A x then 1 else 0:ℝ) ∧ _; by_cases h : A x <;> simp [live,power,h]
  | succ n ih =>
    rw [live_step]; split
    · have lo := free_mono rev (f:=fun _ => 0) (fun y => (ih y).1) x
      have hi := free_mono rev (g:=fun _ => 1) (fun y => (ih y).2) x
      exact ⟨by simpa [free] using lo,by norm_num [free] at hi ⊢; exact hi⟩
    · norm_num

def strip (N : ℕ) (x : Site) : Prop := good x ∧ x.1<N
instance (N : ℕ) : DecidablePred (strip N) := by intro x; unfold strip; infer_instance

/-- First arrival in the target by the stated time, discarding paths killed in the quadrant. -/
noncomputable def hit (B : Site → Prop) [DecidablePred B] (rev : Bool) : ℕ → Field
  | 0 => fun x => if good x ∧ B x then 1 else 0
  | n+1 => fun x => if good x then (if B x then 1 else free rev (hit B rev n) x) else 0

theorem stopping (B : Site → Prop) [DecidablePred B] (rev : Bool) (s : Exponent) {c : ℝ} (hc : 0<c)
    (target : ∀ x,good x → B x → c≤ major s x) (n : ℕ) (x : Site) : c*hit B rev n x ≤ major s x := by
  induction n generalizing x with
  | zero =>
    change c*(if good x ∧ B x then 1 else 0)≤_
    split_ifs with h <;> simp only [mul_one,mul_zero]
    · exact target x h.1 h.2
    · exact major_nn s x
  | succ n ih =>
    simp only [hit]
    split_ifs with g b
    · simpa using target x g b
    · rw [←free_scale]
      apply (free_mono rev ih x).trans
      simpa [Q,g] using superharmonic s rev x
    · simpa using major_nn s x

theorem split_survival (N : ℕ) (rev : Bool) (n : ℕ) (x : Site) :
    live good rev n x ≤ hit (fun y => (N:ℤ)≤y.1) rev n x+live (strip N) rev n x := by
  induction n generalizing x with
  | zero =>
    by_cases g : good x <;> by_cases b : (N:ℤ)≤x.1 <;> simp [live,power,hit,strip,g,b,lt_of_not_ge,not_lt_of_ge] at *
  | succ n ih =>
    by_cases g : good x
    · by_cases b : (N:ℤ)≤x.1
      · simp only [hit,if_pos g,if_pos b]
        linarith only [(bounds good rev (n+1) x).2,(bounds (strip N) rev (n+1) x).1]
      · simp only [live_step,hit,if_pos g,if_neg b,if_pos (show strip N x from ⟨g,lt_of_not_ge b⟩),←free_add]
        exact free_mono rev ih x
    · simp [live_step,hit,g,strip]

theorem strip_hit (s : Exponent) (rev : Bool) {N : ℕ} (hn : 0<N) (n : ℕ) (x : Site) :
    (Real.cos (phase s)*((N:ℝ)/2)^(s:ℝ))*hit (fun y => (N:ℤ)≤y.1) rev n x ≤ major s x := by
  apply stopping _ _ _ (by positivity [(coercive s).1])
  intro y g b
  apply le_trans _ (lower s y g)
  have r := Complex.re_le_norm (LatticeHarmonicProfile.point ((y.1:ℝ)+LatticeTiltDrift.L) ((y.2:ℝ)+LatticeTiltDrift.L))
  change ((y.1:ℝ)+LatticeTiltDrift.L+((y.2:ℝ)+LatticeTiltDrift.L))/2 ≤ radius y at r
  have j : (0:ℝ)≤y.2 := by exact_mod_cast g.2
  have i : (N:ℝ)≤y.1 := by exact_mod_cast b
  apply mul_le_mul_of_nonneg_left _ (coercive s).1.le
  exact Real.rpow_le_rpow (by positivity) (by linarith [LatticeTiltDrift.L_four]) (by linarith [s.property.1])
end LatticeStripStop

namespace LatticeStripTail
open LatticeTiltBarrier LatticeStripStop
private noncomputable def raw (N : ℕ) (i : ℤ) : ℝ := 2*((N:ℝ)^2-(i:ℝ)^2)
private noncomputable def V (N : ℕ) (x : Site) := if strip N x then raw N x.1 else 0

private theorem raw_nn {N : ℕ} {i : ℤ} (lo : -(N:ℤ)≤ i) (hi : i≤(N:ℤ)) : 0≤raw N i := by
  have a : -(N:ℝ)≤ i := by exact_mod_cast lo
  have b : (i:ℝ)≤N := by exact_mod_cast hi
  unfold raw
  nlinarith [mul_nonneg (show 0≤(N:ℝ)-(i:ℝ) by linarith) (show 0≤(N:ℝ)+(i:ℝ) by linarith)]

private theorem V_bounds (N : ℕ) (x : Site) : 0≤V N x ∧ V N x≤2*(N:ℝ)^2 := by
  unfold V; split
  · rename_i h; obtain ⟨⟨i,j⟩,k⟩ := h
    exact ⟨raw_nn (by omega) (by omega),by unfold raw; nlinarith [sq_nonneg (x.1:ℝ)]⟩
  · exact ⟨le_rfl,by positivity⟩

private theorem loss {N : ℕ} (rev : Bool) (x : Site) (hx : strip N x) : 1+free rev (V N) x ≤ V N x := by
  obtain ⟨⟨i,j⟩,k⟩ := hx
  let d := sign rev
  have hd : d=1 ∨ d= -1 := by cases rev <;> decide +revert
  have cut (y : Site) (lo : -(N:ℤ)≤y.1) (hi : y.1≤(N:ℤ)) : V N y ≤ raw N y.1 := by
    unfold V; split <;> first | exact le_rfl | exact raw_nn lo hi
  have u := cut (x.1+d,x.2) (by dsimp; omega) (by dsimp; omega)
  have v := cut (x.1-d,x.2+2*d) (by dsimp; omega) (by dsimp; omega)
  have w := cut (x.1,x.2-d) (by dsimp; omega) (by dsimp; omega)
  rw [V,if_pos (show strip N x from ⟨⟨i,j⟩,k⟩)]
  change 1+(V N (x.1+d,x.2)/4+V N (x.1-d,x.2+2*d)/4+V N (x.1,x.2-d)/2)≤_
  have eq : 1+(raw N (x.1+d)/4+raw N (x.1-d)/4+raw N x.1/2)=raw N x.1 := by
    rcases hd with h|h <;> rw [h] <;> unfold raw <;> push_cast <;> ring
  dsimp only [Prod.fst] at u v w
  linarith only [u,v,w,eq]

theorem power_mono (A : Site → Prop) [DecidablePred A] (rev : Bool) {f g : Field} (h : ∀ x,f x≤g x) (n : ℕ) (x) :
    power A rev f n x≤power A rev g n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => simp only [power]; split <;> first | apply free_mono rev ih | rfl

theorem power_scale (A : Site → Prop) [DecidablePred A] (rev : Bool) (c : ℝ) (f : Field) (n : ℕ) (x) :
    power A rev (fun y => c*f y) n x=c*power A rev f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,funext ih,free_scale]; split <;> simp

private theorem power_nn (A : Site → Prop) [DecidablePred A] (rev : Bool) {f : Field} (h : ∀ x,0≤f x) (n : ℕ) (x) :
    0≤power A rev f n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    simp only [power]; split
    · have bound := free_mono rev (f:=fun _ => 0) ih x
      simpa [free] using bound
    · rfl

private theorem potential (N : ℕ) (rev : Bool) (n : ℕ) (x) :
    (n:ℝ)*live (strip N) rev n x+power (strip N) rev (V N) n x ≤ V N x := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    simp only [live_step,power]
    split_ifs with h
    · have t := free_mono rev ih x
      rw [free_add,free_scale] at t
      have l := (bounds (strip N) rev (n+1) x).2
      rw [live_step,if_pos h] at l
      push_cast
      linarith only [t,l,loss rev x h]
    · simpa using (V_bounds N x).1

theorem mean_bound (N : ℕ) (rev : Bool) (n : ℕ) (x) :
    (n:ℝ)*live (strip N) rev n x ≤ 2*(N:ℝ)^2 := by
  have a := power_nn (strip N) rev (fun y => (V_bounds N y).1) n x
  linarith only [a,potential N rev n x,(V_bounds N x).2]

theorem composition (A : Site → Prop) [DecidablePred A] (rev : Bool) (m n : ℕ) (x) :
    power A rev (live A rev m) n x=live A rev (m+n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [power,Nat.add_succ,live_step,funext ih]

theorem live_off (A : Site → Prop) [DecidablePred A] (rev : Bool) (n : ℕ) {x} (h : ¬A x) :
    live A rev n x=0 := by cases n <;> simp [live,power,h]

theorem tail {N : ℕ} (hN : 0<N) (rev : Bool) (k n : ℕ) (x : Site) :
    live (strip N) rev ((4*N^2)*k+n) x ≤ (1/2:ℝ)^k := by
  let m := 4*N^2
  let A := strip N
  have half (y : Site) : live A rev m y ≤ (1/2:ℝ)*(if A y then 1 else 0) := by
    by_cases h : A y
    · rw [if_pos h,mul_one]
      have e := mean_bound N rev m y
      dsimp [m] at e ⊢
      push_cast at e
      have p : 0<(N:ℝ)^2 := by positivity
      apply le_of_mul_le_mul_left (a:=(N:ℝ)^2) _ p
      change (N:ℝ)^2*live (strip N) rev (4*N^2) y≤_
      linarith only [e]
    · simp [live_off A rev m h,h]
  change live A rev (m*k+n) x≤_
  induction k generalizing x with
  | zero => simpa using (bounds A rev n x).2
  | succ k ih =>
    rw [show m*(k+1)+n=m+(m*k+n) by ring,←composition]
    have e := power_mono A rev half (m*k+n) x
    rw [power_scale] at e
    apply e.trans
    change (1/2:ℝ)*live A rev (m*k+n) x ≤ _
    rw [pow_succ]; linarith only [ih x]
end LatticeStripTail

namespace LatticeSurvivalRate
open Real Filter LatticeStripStop LatticeStripTail LatticeTiltBarrier LatticeTiltPower LatticeTiltAngle
open scoped Topology

theorem finite_estimate (s : Exponent) (rev : Bool) (x : Site) {N : ℕ} (hn : 0<N) (k r : ℕ) :
    live good rev (4*N^2*k+r) x ≤ major s x/(Real.cos (phase s)*((N:ℝ)/2)^(s:ℝ))+(1/2:ℝ)^k := by
  have e := strip_hit s rev hn (4*N^2*k+r) x
  have c : 0<Real.cos (phase s)*((N:ℝ)/2)^(s:ℝ) := by positivity [(coercive s).1]
  have h : hit (fun y => (N:ℤ)≤y.1) rev (4*N^2*k+r) x ≤ major s x/(Real.cos (phase s)*((N:ℝ)/2)^(s:ℝ)) := (le_div_iff₀ c).2 (by rw [mul_comm]; exact e)
  exact (split_survival N rev _ x).trans (add_le_add h (tail hn rev k r x))

private theorem point_scale (d : ℕ) (hd : 0<d) (n : ℕ) (hn : 4≤n) :
    ∃ m : ℕ, 0< m ∧ 4*m^d≤n ∧ n<4*(m+1)^d := by
  classical
  have ex : ∃ m : ℕ, n<4*(m+1)^d := ⟨n,by have := Nat.le_self_pow hd.ne' (n+1); omega⟩
  let m := Nat.find ex
  have top : n<4*(m+1)^d := Nat.find_spec ex
  have pm : 0< m := by
    by_contra! h
    have z : m=0 := by omega
    simp [z] at top; omega
  refine ⟨m,pm,?_,top⟩
  have lo : ¬n<4*((m-1)+1)^d := Nat.find_min ex (show m-1< m by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤ m),not_lt] at lo

private theorem half_geom (e : ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ m : ℕ, 0< m → (m:ℝ)^e*(1/2:ℝ)^m≤C := by
  obtain ⟨k,hk⟩ := exists_nat_gt e
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro m hm
  apply le_trans _ (le_trans (hC ⟨m,rfl⟩) (le_max_left _ _))
  dsimp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤ m by exact_mod_cast hm) hk.le

/-- Survival of either killed walk is O(n^(-t)) for every t below half its cone order. -/
theorem survival_upper {t : ℝ} (ht : 0<t) (less : 2*t<LatticeHarmonicProfile.order) (rev : Bool) (x : Site) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 4≤n → (n:ℝ)^t * live good rev n x ≤ C := by
  obtain ⟨s,hs,hu⟩ := exists_between (max_lt (LatticeHarmonicProfile.order_bounds.1) less)
  let q : Exponent := ⟨s,lt_of_le_of_lt (le_max_left ..) hs,hu⟩
  have gap : 0<s-2*t := by linarith [lt_of_le_of_lt (le_max_right ..) hs]
  obtain ⟨a,ha⟩ := exists_nat_gt (t/(s-2*t))
  have ea := (div_lt_iff₀ gap).mp ha
  let d := 2*a+1
  have dpos : 0<d := by dsimp [d]; omega
  have exps : (d:ℝ)*t ≤ (a:ℝ)*s := by dsimp [d]; push_cast; linarith only [ea]
  let K : ℝ := (4*2^(d:ℕ):ℝ)^t
  let B := major q x*(2:ℝ)^s/Real.cos (phase q)
  have bp : 0≤B := by dsimp [B]; positivity [major_nn q x,(coercive q).1]
  have kp : 0≤K := by dsimp [K]; positivity
  obtain ⟨G,gp,gb⟩ := half_geom ((d:ℝ)*t)
  refine ⟨K*(B+G),by positivity,?_⟩
  intro n hn
  obtain ⟨m,hm,bot,top⟩ := point_scale d dpos n hn
  have m1 : (1:ℝ)≤ m := by exact_mod_cast hm
  have mm : 0<(m:ℝ) := by exact_mod_cast hm
  have factor : 4*(m^a)^2*m=4*m^d := by
    dsimp [d]; rw [pow_succ m (2*a),←pow_mul,mul_comm a 2]; ring
  have est := finite_estimate q rev x (N:=m^a) (pow_pos hm _) m (n-4*m^d)
  rw [factor,Nat.add_sub_of_le bot] at est
  have right : major q x/(Real.cos (phase q)*(((m^a:ℕ):ℝ)/2)^s)=B/(m:ℝ)^((a:ℝ)*s) := by
    push_cast
    rw [Real.div_rpow (by positivity) (by norm_num),←Real.rpow_natCast_mul mm.le]
    dsimp [B]; field_simp
  change _ ≤ major q x/(Real.cos (phase q)*(((m^a:ℕ):ℝ)/2)^s)+_ at est
  rw [right] at est
  have size : (n:ℝ)^t ≤ K*(m:ℝ)^((d:ℝ)*t) := by
    have nbound : n ≤ (4*2^d)*m^d := by
      apply top.le.trans
      rw [mul_assoc,←mul_pow]
      gcongr <;> omega
    have b : (n:ℝ) ≤ (4*2^d)*(m:ℝ)^d := by exact_mod_cast nbound
    have r := Real.rpow_le_rpow (by positivity) b ht.le
    simpa only [Real.mul_rpow (show (0:ℝ)≤4*2^d by positivity) (by positivity : 0≤(m:ℝ)^d),←Real.rpow_natCast_mul mm.le,K] using r
  have wr : (m:ℝ)^((d:ℝ)*t) ≤ (m:ℝ)^((a:ℝ)*s) := Real.rpow_le_rpow_of_exponent_le m1 exps
  have one : (m:ℝ)^((d:ℝ)*t)*(B/(m:ℝ)^((a:ℝ)*s)) ≤ B := by
    calc
      _ ≤ (m:ℝ)^((a:ℝ)*s)*(B/(m:ℝ)^((a:ℝ)*s)) := by gcongr
      _ = _ := by field_simp
  have b := mul_le_mul_of_nonneg_left est (show 0≤(m:ℝ)^((d:ℝ)*t) by positivity)
  have useb : (m:ℝ)^((d:ℝ)*t)*live good rev n x ≤ B+G := by linarith only [b,one,gb m hm]
  calc
    _ ≤ (K*(m:ℝ)^((d:ℝ)*t))*live good rev n x := mul_le_mul_of_nonneg_right size (bounds good rev n x).1
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left useb kp
end LatticeSurvivalRate

#print axioms LatticeTiltBarrier.superharmonic
#print axioms LatticeStripStop.strip_hit
#print axioms LatticeStripTail.tail
#print axioms LatticeSurvivalRate.finite_estimate
#print axioms LatticeSurvivalRate.survival_upper
