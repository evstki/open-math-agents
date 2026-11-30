import A361190ReverseAngularLaw

import A361190ExcursionExponent

import A361190QuadrantProperties

section
namespace LatticeWedgeDistance
open Real LatticeHarmonicProfile
lemma angle {a b : ℝ} (ap : 0 < a) (bp : 0 < b) : 0 ≤ (point a b).arg ∧ (point a b).arg ≤ theta := by
  have re : 0 < (point a b).re := by change 0 < (a+b)/2; positivity
  have eq : (point a b).arg=arctan (sqrt 2*a/(a+b)) := by
    rw [←Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl re)) (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl re)),Complex.tan_arg]
    congr 1; change sqrt 2*a/2/((a+b)/2)=_; field_simp
  rw [eq]; refine ⟨Real.arctan_nonneg.mpr (by positivity),?_⟩
  apply Real.arctan_strictMono.monotone
  apply (div_le_iff₀ (add_pos ap bp)).2; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) bp.le]

lemma sine_lower {a b : ℝ} (ap : 0 < a) (bp : 0 < b) :
    min a b/4 ≤ ‖point a b‖*sin ((point a b).arg*order) := by
  let z := point a b
  let t := z.arg
  let r := ‖z‖
  have rp : 0 < r := lt_of_lt_of_le (show 0 < z.re by change 0 < (a+b)/2; positivity) (Complex.re_le_norm _)
  obtain ⟨t0,t1⟩ := angle ap bp
  change 0 ≤ t at t0; change t ≤ theta at t1
  have p1 : 1 ≤ order := by linarith [order_bounds.1]
  have st : r*sin t=sqrt 2*a/2 := Complex.norm_mul_sin_arg _
  have ct : r*cos t=(a+b)/2 := Complex.norm_mul_cos_arg _
  change min a b/4 ≤ r*sin (t*order)
  by_cases lo : t*order ≤ π/2
  · have l := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(π/2) ≤ t) lo
      (by nlinarith [mul_le_mul_of_nonneg_left p1 t0] : t≤t*order)
    nlinarith only [mul_le_mul_of_nonneg_left l rp.le,st,min_le_left a b,mul_le_mul_of_nonneg_right Real.one_lt_sqrt_two.le ap.le,ap]
  · have d : 0 ≤ theta-t := sub_nonneg.mpr t1
    have hi : (theta-t)*order ≤ π/2 := by nlinarith only [order_angle,not_le.mp lo]
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(π/2) ≤ theta-t) hi
      (by nlinarith [mul_le_mul_of_nonneg_left p1 d] : theta-t ≤ (theta-t)*order)
    rw [sub_mul,order_angle,Real.sin_pi_sub] at h
    have stheta : sin theta=cos theta*sqrt 2 := by rw [theta,Real.sin_arctan,Real.cos_arctan]; ring
    have ctpos : 1/2 ≤ cos theta := by
      rw [theta,Real.cos_arctan,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (1/2:ℝ)*2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (by norm_num)
        _ = _ := by norm_num
    have sc : 1/2 ≤ cos theta*sqrt 2 := by nlinarith [mul_le_mul_of_nonneg_left Real.one_lt_sqrt_two.le (show 0 ≤ cos theta by linarith)]
    have v : r*sin (theta-t)=cos theta*sqrt 2*b/2 := by
      rw [Real.sin_sub,stheta]; linear_combination (cos theta*sqrt 2)*ct - cos theta*st
    linarith only [mul_le_mul_of_nonneg_left h rp.le,v,mul_le_mul_of_nonneg_right sc bp.le,min_le_right a b]

theorem lower {a b : ℝ} (ap : 0<a) (bp : 0<b) :
    min a b/4*‖point a b‖^(order-1) ≤ profile (point a b) := by
  have rp := lt_of_lt_of_le (show 0 < (point a b).re by change 0 < (a+b)/2; positivity) (Complex.re_le_norm _)
  have h := mul_le_mul_of_nonneg_right (sine_lower ap bp) (Real.rpow_nonneg rp.le (order-1))
  rw [polar]
  calc
    _ ≤ _ := h
    _ = _ := by
      have e := Real.rpow_add_one (x:=‖point a b‖) (y:=order-1) rp.ne'
      rw [sub_add_cancel] at e
      rw [e]; ring
end LatticeWedgeDistance
end

section
namespace LatticeWallCoercivity
open Real Filter LatticeHarmonicProfile LatticeWallGrowth LatticeCanonicalHarmonics
open scoped Topology
noncomputable def coefficient : ℝ := (1/4:ℝ)^(order-1)/8
lemma coeff_pos : 0 < coefficient := by dsimp [coefficient]; positivity
lemma geom (x : Site) : 1 ≤ depth x ∧ 1 ≤ size x := by
  have i := Nat.cast_nonneg (α:=ℝ) x.1; have j := Nat.cast_nonneg (α:=ℝ) x.2
  refine ⟨le_min (by linarith) (by linarith),?_⟩; unfold size; linarith

theorem main (rev : Bool) (x : Site) :
    coefficient*depth x*(size x)^(order-1) ≤ mainTerm rev x := by
  let a := (x.1:ℝ)+1
  let b := if rev then LatticeDualCoordinates.ordinate x.2 else (x.2:ℝ)+1
  have ap : 0 < a := by dsimp [a]; positivity
  have bl : (x.2:ℝ)+1 ≤ b := by cases rev <;> simp [b,LatticeDualCoordinates.ordinate_pos]
  have bp : 0 < b := by linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have ma : depth x ≤ a := min_le_left .. 
  have mb : depth x ≤ (x.2:ℝ)+2 := min_le_right ..
  have dep : depth x/2 ≤ min a b := le_min (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) x.2])
  have sn : 0 ≤ size x := zero_le_one.trans (geom x).2
  have dn : 0 ≤ depth x := zero_le_one.trans (geom x).1
  have re := Complex.re_le_norm (point a b)
  change (a+b)/2 ≤ ‖point a b‖ at re
  have rad : (1/4:ℝ)*size x ≤ ‖point a b‖ := by
    dsimp only [size,a] at *; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have t := Real.rpow_le_rpow (mul_nonneg (by norm_num) sn) rad (show 0 ≤ order-1 by linarith [order_bounds.1])
  rw [Real.mul_rpow (by norm_num) sn] at t
  have u := mul_le_mul (show depth x/8 ≤ min a b/4 by linarith) t (by positivity) (by positivity)
  have eq : mainTerm rev x=profile (point a b) := by cases rev <;> rfl
  rw [eq]; unfold coefficient
  apply le_trans _ (LatticeWedgeDistance.lower ap bp)
  linarith only [u]

theorem remainder (rev : Bool) (x : Site) : errorWeight rev x ≤ 12*depth x*size x^2 := by
  let a := (x.1:ℝ)+1
  let b := (x.2:ℝ)+2
  let s := size x
  let d := depth x
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have aT : a ≤ s := by dsimp [a,s,size]; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have bT : b ≤ s := by dsimp [b,s,size]; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have d1 : 1 ≤ d := (geom x).1
  have sn : 0 ≤ s := ap.trans aT
  have ab : a*b ≤ d*s := by
    change a*b ≤ min a b * s
    rcases le_total a b with l|l
    · rw [min_eq_left l]; gcongr
    · rw [min_eq_right l,mul_comm a b]; gcongr
  have poly : LatticeWalkGreen.barrier a b ≤ 11*d*s^2 := by
    unfold LatticeWalkGreen.barrier
    calc
      _ ≤ (d*s)*(7*s+4*s) := by gcongr
      _ = _ := by ring
  have extra : a^2*(1-(1/2:ℝ)^(x.2+2)) ≤ d*s^2 := by
    calc
      _ ≤ a^2*1 := by gcongr; linarith [show 0 ≤ (1/2:ℝ)^(x.2+2) by positivity]
      _ ≤ d*s^2 := by rw [mul_comm d]; gcongr
  cases rev
  · have mono : LatticeWalkGreen.V x ≤ LatticeWalkGreen.barrier a b := by
      unfold LatticeWalkGreen.V LatticeWalkGreen.barrier; dsimp only [a,b]; gcongr <;> linarith
    change _ ≤ 12*d*s^2
    change LatticeWalkGreen.V x ≤ _
    linarith only [mono,poly,mul_nonneg (zero_le_one.trans d1) (sq_nonneg s)]
  · change LatticeWalkGreen.barrier a b+a^2*(1-(1/2:ℝ)^(x.2+2)) ≤ 12*d*s^2
    linarith only [poly,extra]

theorem far {r : Bool} {H : Field} (hm : normalized r H) :
    ∃ R : ℝ, ∀ x : Site, R ≤ size x → (coefficient/2)*depth x*(size x)^(order-1) ≤ H x := by
  obtain ⟨D,dp,bd⟩ := hm.2
  have lim := (tendsto_rpow_atTop (show 0<order-3 by linarith [order_bounds.1])).eventually_ge_atTop (24*D/coefficient)
  obtain ⟨R,hR⟩ := eventually_atTop.mp lim
  refine ⟨R,?_⟩; intro x hx
  have sp := lt_of_lt_of_le zero_lt_one (geom x).2
  have dn := zero_le_one.trans (geom x).1
  have h := (div_le_iff₀ coeff_pos).mp (hR (size x) hx)
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg dn (sq_nonneg (size x)))
  have p : (size x)^(order-1) = (size x)^(order-3)*(size x)^2 := by
    rw [show order-1=order-3+2 by ring,Real.rpow_add sp,Real.rpow_ofNat]
  have a := main r x
  have b := (abs_le.mp (bd x)).1
  have e := mul_le_mul_of_nonneg_left (remainder r x) dp
  rw [p] at a ⊢
  change 24*D ≤ (size x)^(order-3)*coefficient at h
  linarith only [a,b,e,h']
end LatticeWallCoercivity
end

section
namespace LatticeGlobalWallBound
open Real Finset LatticeHarmonicProfile LatticeCanonicalHarmonics LatticeWallGrowth
noncomputable def weight (x : Site) := depth x*(size x)^(order-1)
theorem global {r : Bool} {H : Field} (hp : ∀ x,0 < H x) (hm : normalized r H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site, weight x ≤ C*H x := by
  obtain ⟨R,far⟩ := LatticeWallCoercivity.far hm
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let f (i j : ℕ) := weight (i,j)/H (i,j)
  have nn (i j : ℕ) : 0 ≤ f i j := by
    dsimp [f,weight]; exact div_nonneg (mul_nonneg (zero_le_one.trans (LatticeWallCoercivity.geom _).1)
      (Real.rpow_nonneg (zero_le_one.trans (LatticeWallCoercivity.geom _).2) _)) (hp _).le
  let A := ∑ i ∈ range (N+1),∑ j ∈ range (N+1),f i j
  let c := LatticeWallCoercivity.coefficient/2
  have cp : 0 < c := by dsimp [c]; positivity [LatticeWallCoercivity.coeff_pos]
  refine ⟨max c⁻¹ A,lt_of_lt_of_le (inv_pos.mpr cp) (le_max_left ..),?_⟩
  rintro ⟨i,j⟩
  by_cases h : R ≤ size (i,j)
  · have a := far (i,j) h
    change c*depth (i,j)*size (i,j)^(order-1) ≤ H (i,j) at a
    have b : weight (i,j) ≤ c⁻¹*H (i,j) := by
      rw [←div_eq_inv_mul]; apply (le_div_iff₀ cp).2
      dsimp only [weight]; linarith only [a]
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hp _).le)
  · have s : (i:ℝ)+j+4 < N := lt_of_lt_of_le (lt_of_not_ge h) hN
    have il : i ∈ range (N+1) := by
      have hreal : (i:ℝ)<N := by linarith [Nat.cast_nonneg j (α:=ℝ)]
      have hi : i<N := by exact_mod_cast hreal
      exact mem_range.mpr (by omega)
    have jl : j ∈ range (N+1) := by
      have hreal : (j:ℝ)<N := by linarith [Nat.cast_nonneg i (α:=ℝ)]
      have hj : j<N := by exact_mod_cast hreal
      exact mem_range.mpr (by omega)
    have a := single_le_sum (f:=f i) (fun k _ => nn i k) jl
    have b := single_le_sum (f:=fun u => ∑ v ∈ range (N+1),f u v) (fun u _ => sum_nonneg (fun v _ => nn u v)) il
    have v : weight (i,j)/H (i,j) ≤ max c⁻¹ A := (a.trans b).trans (le_max_right ..)
    exact (div_le_iff₀ (hp _)).mp v
end LatticeGlobalWallBound
end

section
namespace LatticeDyadicSurvival
open Real
theorem bound {S : ℕ → ℝ} {a B D : ℝ} (an : 0≤a) (four : (2:ℝ)^a ≤ 4)
    (bp : 0 ≤ B) (dp : 0 ≤ D) (init : S 1 ≤ D) (sn : ∀ n,0 ≤ S n) (anti : Antitone S)
    (step : ∀ n : ℕ, 0<n → S (n+n) ≤ B/(n:ℝ)^a+(1/16:ℝ)*S n) (n : ℕ) (np : 0<n) :
    (n:ℝ)^a*S n ≤ 4*(8*B+D) := by
  let K := 8*B+D
  have kp : 0 ≤ K := by dsimp [K]; positivity
  have dy (k : ℕ) : ((2^k:ℕ):ℝ)^a*S (2^k) ≤ K := by
    induction k with
    | zero => simpa [K] using (init.trans (show D ≤ 8*B+D by linarith))
    | succ k ih =>
      let m : ℕ := 2^k
      have mp : 0 < m := by dsimp [m]; positivity
      have den : 0 < (m:ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast mp) _
      have e : 2^(k+1)=m+m := by dsimp [m]; rw [pow_succ]; omega
      rw [e]
      have sc : ((m+m:ℕ):ℝ)^a=(2:ℝ)^a*(m:ℝ)^a := by push_cast; rw [←two_mul,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      rw [sc,mul_assoc]
      have w := mul_le_mul_of_nonneg_left (step m mp) den.le
      have z : (m:ℝ)^a*(B/(m:ℝ)^a+(1/16:ℝ)*S m)=B+((m:ℝ)^a*S m)/16 := by field_simp
      rw [z] at w
      have v : 0 ≤ (m:ℝ)^a*S (m+m) := mul_nonneg den.le (sn _)
      apply (mul_le_mul_of_nonneg_right four v).trans
      change (m:ℝ)^a*S m ≤ K at ih
      dsimp only [K] at ih ⊢; linarith
  let k := Nat.log 2 n
  let m : ℕ := 2^k
  have lo : m≤n := Nat.pow_log_le_self _ np.ne'
  have hi : n≤2*m := by
    have b := Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
    change n ≤ 2*2^k; rw [←pow_succ']; exact b.le
  have mpos : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have nh : (n:ℝ)^a ≤ (2:ℝ)^a*(m:ℝ)^a := by
    rw [←Real.mul_rpow (by norm_num) mpos]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ an; exact_mod_cast hi
  have h := mul_le_mul nh (anti lo) (sn _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg mpos _))
  apply h.trans; rw [mul_assoc]
  exact mul_le_mul four (dy k) (mul_nonneg (Real.rpow_nonneg mpos _) (sn _)) (by norm_num)
end LatticeDyadicSurvival
end

section
namespace LatticeSurvivalContraction
open Real LatticeHarmonicProfile LatticeStripStop LatticeStripTail LatticeTiltBarrier LatticeHarmonicLift
open LatticeGlobalWallBound (weight)
open LatticeCanonicalHarmonics (normalized)
noncomputable def expo := order/2
noncomputable def legal (x : Site) : ℝ := if good x then 1 else 0

lemma depth_power (y : LatticeWalkGreen.Site) :
    (LatticeWallGrowth.depth y)^order ≤ weight y := by
  let d := LatticeWallGrowth.depth y
  let s := LatticeWallGrowth.size y
  have dn : 0 < d := zero_lt_one.trans_le (LatticeWallCoercivity.geom y).1
  have ds : d ≤ s := by
    apply (min_le_left ..).trans; dsimp [s,LatticeWallGrowth.size]; linarith [Nat.cast_nonneg y.2 (α:=ℝ)]
  change d^order ≤ d*s^(order-1)
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dn.le ds (show 0 ≤ order-1 by linarith [order_bounds.1])) dn.le
  rw [show d*d^(order-1)=d^order by rw [mul_comm,←Real.rpow_add_one dn.ne',sub_add_cancel]] at h
  exact h

lemma single (r : Bool) (n : ℕ) (np : 0<n) (i j : ℕ) :
    sqrt n*live good r n (i,j) ≤ 14*LatticeWallGrowth.depth (i,j) := by
  have g : good ((i:ℤ),(j:ℤ)) := by simp [good]
  have a := LatticeSingleWallSurvival.boundary np false r _ g
  have b := LatticeSingleWallSurvival.boundary np true r _ g
  simp only [LatticeSingleWallSurvival.coord,if_true,Bool.false_eq_true,if_false,Int.cast_natCast] at a b
  unfold LatticeWallGrowth.depth; dsimp only [Prod.fst,Prod.snd] at *
  rcases le_total ((i:ℝ)+1) ((j:ℝ)+2) with lo|hi
  · rw [min_eq_left lo]; linarith [Nat.cast_nonneg i (α:=ℝ)]
  · rw [min_eq_right hi]; linarith [Nat.cast_nonneg j (α:=ℝ)]

theorem one_block {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x)
    {C : ℝ} (cp : 0 < C) (bd : ∀ x,weight x ≤ C*H x) (m : ℕ) (mp : 0 < m) (y : Site) :
    live good r m y ≤ (((256:ℝ)^order*C)/(m:ℝ)^expo)*lift H y+(1/16:ℝ)*legal y := by
  by_cases gy : good y
  · obtain ⟨i,j⟩ := y; obtain ⟨ii,jj⟩ := gy
    lift i to ℕ using ii; lift j to ℕ using jj
    simp only [lift,legal,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true,mul_one]
    let d := LatticeWallGrowth.depth (i,j)
    have dr : 0 ≤ d := zero_le_one.trans (LatticeWallCoercivity.geom _).1
    have ep := Real.rpow_pos_of_pos (by exact_mod_cast mp : 0 < (m:ℝ)) expo
    have sp : 0 < sqrt (m:ℝ) := by positivity
    have pos : 0 ≤ ((256:ℝ)^order*C/(m:ℝ)^expo)*H (i,j) := by positivity [hp (i,j)]
    by_cases near : 256*d ≤ sqrt m
    · have b := single r m mp i j
      change sqrt (m:ℝ)*live good r m (i,j) ≤ 14*d at b
      have l : live good r m (i,j) ≤ 1/16 := by
        apply le_of_mul_le_mul_left (a:=sqrt (m:ℝ)) _ sp; linarith
      linarith
    · have den : (sqrt (m:ℝ))^order=(m:ℝ)^expo := by rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]; unfold expo; congr 1; ring
      have b := Real.rpow_le_rpow sp.le (le_of_not_ge near) order_pos.le
      rw [den,Real.mul_rpow (by norm_num) dr] at b
      have b' := mul_le_mul_of_nonneg_left ((depth_power (i,j)).trans (bd _)) (by positivity : 0 ≤ (256:ℝ)^order)
      change _ ≤ (256:ℝ)^order*(C*H (i,j)) at b'
      have l : 1 ≤ ((256:ℝ)^order*C/(m:ℝ)^expo)*H (i,j) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ ep]; dsimp only [d] at b; linarith only [b,b']
      linarith only [l,(bounds good r m ((i:ℤ),(j:ℤ))).2]
  · simp [live_off good r m gy,lift,legal,gy]

lemma conserved {r : Bool} {H : LatticeWalkGreen.Field} (hm : normalized r H) (n : ℕ) :
    power good r (lift H) n=lift H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    simp only [power,ih]
    exact LatticeCanonicalHarmonics.lifted hm.1 y

theorem twice {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : normalized r H)
    {C : ℝ} (cp : 0 < C) (bd : ∀ x,weight x ≤ C*H x) (n : ℕ) (np : 0<n) (x : Site) :
    live good r (n+n) x ≤ (((256:ℝ)^order*C)/(n:ℝ)^expo)*lift H x+(1/16:ℝ)*live good r n x := by
  have a := power_mono good r (one_block (r:=r) hp cp bd n np) n x
  rw [composition,LatticeGaussian.power_add,power_scale,power_scale,conserved hm] at a
  exact a
end LatticeSurvivalContraction
end

section
namespace LatticeCriticalSurvival
open Real LatticeHarmonicProfile LatticeStripStop LatticeStripTail LatticeTiltBarrier LatticeHarmonicLift LatticeSurvivalContraction
open LatticeGlobalWallBound (weight)
open LatticeCanonicalHarmonics (normalized)
lemma anti (r : Bool) (x : Site) : Antitone (fun n => live good r n x) := by
  apply antitone_nat_of_succ_le; intro n
  have h (y : Site) : live good r 1 y ≤ legal y := by
    by_cases gy : good y
    · simpa [legal,gy] using (bounds good r 1 y).2
    · simp [live_off good r 1 gy,legal,gy]
  have b := power_mono good r h n x
  rw [composition,Nat.one_add] at b
  exact b

lemma lift_nn {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (x : Site) : 0 ≤ lift H x := by
  by_cases g : good x <;> simp [lift,g,(hp _).le]

theorem uniform {r : Bool} {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : normalized r H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 0 < n → ∀ x : Site, (n:ℝ)^expo*live good r n x ≤ A*lift H x := by
  obtain ⟨C,cp,bd⟩ := LatticeGlobalWallBound.global hp hm
  let B := (256:ℝ)^order*C
  have bp : 0 < B := by dsimp [B]; positivity
  refine ⟨4*(8*B+C),by positivity,?_⟩; intro n np x
  have hx := lift_nn hp x
  have init : live good r 1 x ≤ C*lift H x := by
    by_cases gx : good x
    · obtain ⟨i,j⟩ := x; obtain ⟨ii,jj⟩ := gx
      lift i to ℕ using ii; lift j to ℕ using jj
      have b := Real.one_le_rpow (LatticeWallCoercivity.geom (i,j)).1 order_pos.le
      have h := (bounds good r 1 ((i:ℤ),(j:ℤ))).2.trans (b.trans ((depth_power (i,j)).trans (bd _)))
      simpa only [lift,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true] using h
    · simp [live_off good r 1 gx,lift,gx]
  have four : (2:ℝ)^expo ≤ 4 := by
    have s := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show expo ≤ 2 by dsimp [expo]; linarith [order_bounds.2])
    exact s.trans_eq (by norm_num)
  have recurBound (m : ℕ) (mp : 0 < m) :
      live good r (m+m) x ≤ (B*lift H x)/(m:ℝ)^expo+(1/16:ℝ)*live good r m x := by
    simpa only [B,div_mul_eq_mul_div] using twice hp hm cp bd m mp x
  have b := LatticeDyadicSurvival.bound (show 0 ≤ expo by dsimp [expo]; positivity [order_pos]) four
    (mul_nonneg bp.le hx) (mul_nonneg cp.le hx) init (fun t => (bounds good r t x).1) (anti r x) recurBound n np
  linarith only [b]
end LatticeCriticalSurvival
end

section
namespace LatticeCriticalKernel
open Real LatticeWordKernel LatticeDualKernel LatticeWordExpectation LatticeWordSurvival
open LatticeWordSlacks (Point)
open LatticeStripStop LatticeTiltBarrier LatticeHarmonicLift LatticeHarmonicProfile
open LatticeSurvivalContraction (expo)
open LatticeCanonicalHarmonics (normalized)
open scoped Classical
lemma join (x y : Point) (h b : ℕ) :
    transition false x y (h+(b+h))=evolve false h (fun u => evolve true h (fun v => transition false u v b) y) x := by
  rw [←LatticeReturnJoin.atom,add]
  congr 1; funext u
  rw [add]
  have e : evolve false h (LatticeReturnJoin.delta y)=fun z => transition false z y h := by funext z; rw [LatticeReturnJoin.atom]
  rw [e,LatticeReturnJoin.switch]
lemma cap (r : Bool) (x : Point) (h : ℕ) {f : Point → ℝ} {C : ℝ} (bd : ∀ y,f y ≤ C) :
    evolve r h f x ≤ C*live good r h x := by
  classical
  unfold evolve
  rw [←sum_live,←scale]; apply mono
  intro w _; by_cases e : admits r x w <;> simp [e,bd]
lemma sandwich {n : ℕ} (hn : 2 ≤ n) (x y : Point) :
    (n:ℝ)*transition false x y (4*n) ≤ 3*live good false (2*(n-n/2)) x*live good true (2*(n-n/2)) y := by
  let m := n/2
  let h := 2*(n-m)
  have mp : 0 < m := by dsimp [m]; omega
  have np : 0 < (m:ℝ) := by exact_mod_cast mp
  have nm : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast (show n ≤ 3*m by dsimp [m]; omega)
  have bound (u v : Point) : transition false u v (4*m) ≤ 1/(m:ℝ) :=
    (le_div_iff₀ np).2 (by simpa only [mul_comm _ (m:ℝ)] using (LatticeKernelEndpointGradient.bounds false m u v).2)
  have back (u : Point) := cap true y h (bound u)
  have front := cap false x h back
  have eq : 4*n=h+(4*m+h) := by dsimp [h,m]; omega
  rw [eq,join]
  apply (mul_le_mul_of_nonneg_left front (Nat.cast_nonneg n)).trans
  have ratio : (n:ℝ)*(1/(m:ℝ)) ≤ 3 := by rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ np).mpr nm
  have a := mul_le_mul_of_nonneg_right ratio (mul_nonneg (bounds good false h x).1 (bounds good true h y).1)
  dsimp only [h,m] at *; linarith only [a]

theorem uniform {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (fnorm : normalized false F)
    (gp : ∀ x,0 < G x) (gnorm : normalized true G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x y : Point,
      (n:ℝ)^(1+order)*transition false x y (4*n) ≤ C*lift F x*lift G y := by
  obtain ⟨A,ap,af⟩ := LatticeCriticalSurvival.uniform fp fnorm
  obtain ⟨B,bp,bg⟩ := LatticeCriticalSurvival.uniform gp gnorm
  refine ⟨3*A*B,by positivity,?_⟩; intro n hn x y
  let h := 2*(n-n/2)
  have nh : n ≤ h := by dsimp [h]; omega
  have hp : 0 < h := by omega
  have rp : 0 < (n:ℝ) := by positivity
  have cmp := Real.rpow_le_rpow rp.le (by exact_mod_cast nh : (n:ℝ) ≤ h) (show 0 ≤ expo by dsimp [expo]; positivity [order_pos])
  have u := (mul_le_mul_of_nonneg_right cmp (bounds good false h x).1).trans (af h hp x)
  have v := (mul_le_mul_of_nonneg_right cmp (bounds good true h y).1).trans (bg h hp y)
  have p := mul_le_mul u v (mul_nonneg (Real.rpow_nonneg rp.le _) (bounds good true h y).1) (mul_nonneg ap.le (LatticeCriticalSurvival.lift_nn fp _))
  have s := sandwich hn x y
  have e : (n:ℝ)^(1+order)=(n:ℝ)*((n:ℝ)^expo*(n:ℝ)^expo) := by
    rw [Real.rpow_add rp,Real.rpow_one,←Real.rpow_add rp]; dsimp only [expo]; congr 2; ring
  rw [e]
  have sn := mul_le_mul_of_nonneg_left s (mul_nonneg (Real.rpow_nonneg rp.le expo) (Real.rpow_nonneg rp.le expo))
  change (n:ℝ)^expo*(n:ℝ)^expo*_ ≤ _*(3*live good false h x*live good true h y) at sn
  linarith only [sn,p]
end LatticeCriticalKernel
end

section
namespace LatticeCriticalReturn
open Real LatticeHarmonicProfile LatticeWalkGreen LatticeCanonicalHarmonics LatticeHarmonicLift
open OMA.S_oeis_a361190
theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (n:ℝ)^(1+order)*((a n:ℝ)/64^n) ≤ C := by
  obtain ⟨F,fp,hf,_⟩ := LatticeFixedSiteMoments.entrance
  obtain ⟨G,gp,gg,bd,_⟩ := LatticeDualPositive.positive_reverse
  have hg : normalized true G := ⟨gg,bd⟩
  obtain ⟨C,cp,h⟩ := LatticeCriticalKernel.uniform fp hf gp hg
  refine ⟨C*F (0,0)*G (0,0),by positivity [fp (0,0),gp (0,0)],?_⟩
  intro n hn
  have v := h n hn 0 0
  rw [LatticeFiniteReturn.registered] at v
  simpa [lift,LatticeTiltBarrier.good] using v
end LatticeCriticalReturn
end

section
namespace LatticeBothMovingProfiles
open Filter Real LatticeHarmonicProfile LatticeWalkGreen LatticeCanonicalHarmonics
open scoped Topology
noncomputable def height (r : Bool) (j : ℕ) : ℝ := if r then LatticeDualCoordinates.ordinate j else (j:ℝ)+1
noncomputable def coord (r : Bool) (q : Site) := point ((q.1:ℝ)+1) (height r q.2)
lemma height_bounds (r : Bool) (j : ℕ) : j+1 ≤ height r j ∧ height r j ≤ j+2 := by
  cases r
  · simp [height]
  · exact ⟨LatticeDualCoordinates.ordinate_pos j,LatticeDualGeometry.ordinate_upper j⟩
lemma repr (r : Bool) (q : Site) : mainTerm r q=profile (coord r q) := by cases r <;> rfl

theorem along {r : Bool} {H : LatticeWalkGreen.Field} (hm : normalized r H)
    (q : ℕ → Site) (S : ℕ → ℝ) (grow : Tendsto S atTop atTop) {X Y : ℝ}
    (hx : Tendsto (fun n => ((q n).1:ℝ)/S n) atTop (𝓝 X))
    (hy : Tendsto (fun n => ((q n).2:ℝ)/S n) atTop (𝓝 Y)) :
    Tendsto (fun n => H (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
  obtain ⟨D,dp,bd⟩ := hm.2
  let a (n : ℕ) := ((q n).1:ℝ)+1
  let b (n : ℕ) := height r (q n).2
  have pos := grow.eventually_gt_atTop 0
  have one : Tendsto (fun n => 1/S n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have ax : Tendsto (fun n => a n/S n) atTop (𝓝 X) := by simpa [a,add_div] using hx.add one
  have low : Tendsto (fun n => (((q n).2:ℝ)+1)/S n) atTop (𝓝 Y) := by simpa only [add_div,add_zero] using hy.add one
  have hi : Tendsto (fun n => (((q n).2:ℝ)+2)/S n) atTop (𝓝 Y) := by
    simpa only [add_div,add_zero] using hy.add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop grow)
  have by' : Tendsto (fun n => b n/S n) atTop (𝓝 Y) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hi <;> filter_upwards [pos] with n p
    · exact div_le_div_of_nonneg_right (height_bounds r _).1 p.le
    · exact div_le_div_of_nonneg_right (height_bounds r _).2 p.le
  have gx : 0 ≤ X := le_of_tendsto_of_tendsto tendsto_const_nhds hx (pos.mono fun n p => by positivity)
  have gy : 0 ≤ Y := le_of_tendsto_of_tendsto tendsto_const_nhds hy (pos.mono fun n p => by positivity)
  have cont : Continuous (fun P : ℝ × ℝ => point P.1 P.2) := by
    have cf : Continuous (fun P : ℝ × ℝ => (((P.1+P.2)/2:ℝ):ℂ)+((Real.sqrt 2*P.1/2:ℝ):ℂ)*Complex.I) := by fun_prop
    exact cf.congr (fun P => by apply Complex.ext <;> simp [point])
  have coords := cont.continuousAt.tendsto.comp (ax.prodMk_nhds by')
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point X Y) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (X+Y)/2 by positivity)) (by simpa using order_pos)
  have appr : Tendsto (fun n => mainTerm r (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
    apply (Complex.continuous_im.continuousAt.tendsto.comp (pw.tendsto.comp coords)).congr'
    filter_upwards [pos] with n p
    have eq : coord r (q n)=(S n:ℂ)*point (a n/S n) (b n/S n) := by
      apply Complex.ext <;> simp [coord,point,a,b,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring
    change profile (point (a n/S n) (b n/S n))=mainTerm r (q n)/(S n)^order
    rw [repr,eq,homogeneity _ p]; field_simp [(Real.rpow_pos_of_pos p order).ne']
  let size := LatticeWallGrowth.size
  have sz : Tendsto (fun n => size (q n)/S n) atTop (𝓝 (X+Y)) := by
    simpa only [size,LatticeWallGrowth.size,add_div,add_zero] using (hx.add hy).add ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop grow)
  have dec := (tendsto_rpow_neg_atTop (show 0 < order-3 by linarith [order_bounds.1])).comp grow
  have z := ((sz.pow 3).const_mul (12*D)).mul dec
  simp only [mul_zero] at z
  have small : Tendsto (fun n => |(H (q n)-mainTerm r (q n))/(S n)^order|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ z
    filter_upwards [pos] with n p
    have h := (bd (q n)).trans (mul_le_mul_of_nonneg_left (cubic_bound r (q n).1 (q n).2) dp)
    change _ ≤ D*(12*(size (q n))^3) at h
    rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos p _)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos p _)).2
    apply h.trans_eq
    change _=12*D*(size (q n)/S n)^3*((S n)^(-(order-3)))*(S n)^order
    rw [mul_assoc _ ((S n)^(-(order-3))) _,←Real.rpow_add p,show -(order-3)+order=3 by ring,Real.rpow_ofNat]
    field_simp
  have err : Tendsto (fun n => (H (q n)-mainTerm r (q n))/(S n)^order) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq,sub_zero] using small)
  simpa only [sub_div,sub_add_cancel,zero_add] using err.add appr
end LatticeBothMovingProfiles
end

section
namespace LatticeNormalizedKernel
open Real Filter Set LatticeHarmonicProfile LatticeWalkGreen LatticeDualKernel LatticeInteriorSequences
open LatticeQuadrantLocalLimit LatticeUniformGaussian
open LatticeCanonicalHarmonics (normalized)
open LatticeWordSlacks (Point)
open scoped Topology
def lattice (x : Site) : Point := (x.1,x.2)
noncomputable def harmonic (X : ℝ × ℝ) := profile (point X.1 X.2)
noncomputable def limit (X Y : ℝ × ℝ) := density X Y/(harmonic X*harmonic Y)
noncomputable def kernel (F G : LatticeWalkGreen.Field) (n : ℕ) (x y : Site) :=
  (n:ℝ)^(1+order)*transition false (lattice x) (lattice y) (4*n)/(F x*G y)
lemma bounded {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (fnorm : normalized false F)
    (gp : ∀ x,0 < G x) (gnorm : normalized true G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x y : Site, |kernel F G n x y| ≤ C := by
  obtain ⟨C,cp,h⟩ := LatticeCriticalKernel.uniform fp fnorm gp gnorm
  refine ⟨C,cp,?_⟩; intro n hn x y
  have b := h n hn (lattice x) (lattice y)
  simp only [lattice,LatticeHarmonicLift.lift,LatticeTiltBarrier.good,Nat.cast_nonneg,and_self,if_true,Int.toNat_natCast] at b
  have nn := (LatticeKernelEndpointGradient.bounds false n (lattice x) (lattice y)).1
  unfold kernel; rw [abs_of_nonneg (by positivity [fp x,gp y]),div_le_iff₀ (mul_pos (fp _) (gp _))]
  simpa only [lattice,Prod.mk.eta,mul_assoc] using b

lemma continuous_harmonic {X : ℝ × ℝ} (px : positive X) : ContinuousAt harmonic X := by
  have c : Continuous (fun P : ℝ × ℝ => point P.1 P.2) := by
    have h : Continuous (fun P : ℝ × ℝ => (((P.1+P.2)/2:ℝ):ℂ)+((Real.sqrt 2*P.1/2:ℝ):ℂ)*Complex.I) := by fun_prop
    exact h.congr (fun P => by apply Complex.ext <;> simp [point])
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point X.1 X.2) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (X.1+X.2)/2 by positivity [px.1,px.2])) (by simpa using order_pos)
  have h : ContinuousAt (fun z : ℂ => z^(order:ℂ)) (point X.1 X.2) := pw
  exact Complex.continuous_im.continuousAt.comp (h.comp (f:=fun P : ℝ × ℝ => point P.1 P.2) c.continuousAt)

lemma continuous_limit {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) :
    ContinuousAt (fun P : (ℝ × ℝ) × (ℝ × ℝ) => limit P.1 P.2) (X,Y) :=
  by
    have a := (continuous_harmonic px).tendsto.comp (continuous_fst.tendsto (X,Y))
    have b := (continuous_harmonic py).tendsto.comp (continuous_snd.tendsto (X,Y))
    change Tendsto (fun P : (ℝ×ℝ)×(ℝ×ℝ) => harmonic P.1) (𝓝 (X,Y)) (𝓝 (harmonic X)) at a
    change Tendsto (fun P : (ℝ×ℝ)×(ℝ×ℝ) => harmonic P.2) (𝓝 (X,Y)) (𝓝 (harmonic Y)) at b
    exact (LatticeQuadrantRegularity.continuous_density.tendsto (X,Y)).div (a.mul b)
      (mul_ne_zero (positive_inside px.1 px.2).ne' (positive_inside py.1 py.2).ne')

theorem along {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) {φ : ℕ → ℕ} (inc : StrictMono φ)
    (x y : ℕ → Site)
    (cx : Tendsto (fun k => scaled (φ k) (lattice (x k))) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (lattice (y k))) atTop (𝓝 Y))
    (per : ∀ᶠ k in atTop,LatticeRectangleIntegral.compatible (lattice (y k)-lattice (x k))) :
    Tendsto (fun k => kernel F G (φ k) (x k) (y k)) atTop (𝓝 (limit X Y)) := by
  let s (k : ℕ) := sqrt (φ k)
  have grow : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop)
  have castx {z : ℕ → Site} {Z : ℝ × ℝ} (v : Tendsto (fun k => scaled (φ k) (lattice (z k))) atTop (𝓝 Z)) :
      Tendsto (fun k => ((z k).1:ℝ)/s k) atTop (𝓝 Z.1) ∧ Tendsto (fun k => ((z k).2:ℝ)/s k) atTop (𝓝 Z.2) := by
    constructor
    · simpa only [scaled,lattice,Function.comp_def,s,Int.cast_natCast] using continuous_fst.continuousAt.tendsto.comp v
    · simpa only [scaled,lattice,Function.comp_def,s,Int.cast_natCast] using continuous_snd.continuousAt.tendsto.comp v
  have a := LatticeBothMovingProfiles.along hf x s grow (castx cx).1 (castx cx).2
  have b := LatticeBothMovingProfiles.along hg y s grow (castx cy).1 (castx cy).2
  have h := LatticeInteriorUniform.along inc px py (fun k => lattice (x k)) (fun k => lattice (y k)) cx cy per
  have L := h.div (a.mul b) (mul_ne_zero (positive_inside px.1 px.2).ne' (positive_inside py.1 py.2).ne')
  apply L.congr'; filter_upwards [inc.tendsto_atTop.eventually_gt_atTop 0] with k hk
  have pn : 0 < (φ k:ℝ) := by exact_mod_cast hk
  have v : (s k)^order*(s k)^order=(φ k:ℝ)^order := by
    dsimp only [s]; rw [Real.sqrt_eq_rpow,←Real.rpow_mul pn.le,←Real.rpow_add pn]; congr 1; ring
  change (φ k:ℝ)*_/(F (x k)/(s k)^order*(G (y k)/(s k)^order))=_
  simp only [kernel,Real.rpow_add pn,Real.rpow_one,div_eq_mul_inv,mul_inv_rev,inv_inv]
  linear_combination (φ k:ℝ)*transition false (lattice (x k)) (lattice (y k)) (4*φ k)*(F (x k))⁻¹*(G (y k))⁻¹*v
end LatticeNormalizedKernel
end

section
namespace LatticeCompactKernel
open Real Filter Set LatticeHarmonicProfile LatticeWalkGreen LatticeNormalizedKernel LatticeInteriorSequences
open LatticeCanonicalHarmonics (normalized)
open LatticeUniformGaussian (scaled)
open LatticeRectangleIntegral (compatible)
open scoped Topology
abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)
theorem uniform {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    (C : Set Pair) (hc : IsCompact C) (inside : ∀ P ∈ C,positive P.1 ∧ positive P.2) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Site, compatible (lattice y-lattice x) →
      (scaled n (lattice x),scaled n (lattice y)) ∈ C →
      |kernel F G n x y-limit (scaled n (lattice x)) (scaled n (lattice y))| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ x y : Site, compatible (lattice y-lattice x) ∧
      (scaled n (lattice x),scaled n (lattice y)) ∈ C ∧
      ε ≤ |kernel F G n x y-limit (scaled n (lattice x)) (scaled n (lattice y))| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop bad
  choose x y per loc gap using w
  obtain ⟨P,hP,ψ,hψ,cv⟩ := hc.tendsto_subseq loc
  have cx := (continuous_fst.tendsto P).comp cv
  have cy := (continuous_snd.tendsto P).comp cv
  obtain ⟨a,b⟩ := inside P hP
  have h := along hf hg a b (hφ.comp hψ) (fun k => x (ψ k)) (fun k => y (ψ k)) cx cy
    (Eventually.of_forall (fun k => per (ψ k)))
  have z := h.sub ((continuous_limit a b).tendsto.comp cv)
  obtain ⟨k,small⟩ := (Metric.tendsto_nhds.mp z ε ep).exists
  exact (not_lt_of_ge (gap (ψ k))) (by simpa only [Real.dist_eq,sub_self,sub_zero,Function.comp_def] using small)
end LatticeCompactKernel
end

section
namespace LatticeHarmonicJoin
open LatticeWordSlacks (Word Point)
open LatticeWalkGreen LatticeWordExpectation LatticeWordKernel LatticeWordSurvival LatticeDualKernel
open LatticeHarmonicLift (lift)
open LatticeTiltBarrier (good)
open LatticeNormalizedKernel (lattice kernel)
open scoped Classical
def natSite (z : Point) : Site := (z.1.toNat,z.2.toNat)
lemma end_good {r : Bool} {z : Point} {w : Word} (h : admits r z w) : good (walkEnd r z w) := by
  simpa using h w.length le_rfl
lemma evolve_congr (r : Bool) (t : ℕ) (x : Point) (f g : Point → ℝ) (eq : ∀ z,good z → f z=g z) :
    evolve r t f x=evolve r t g x := by
  unfold evolve; congr 1; funext w; by_cases a : admits r x w
  · simp [a,eq _ (end_good a)]
  · simp [a]
lemma at_site (r : Bool) (t : ℕ) (x : Site) (v : Point → ℝ) :
    evolve r t v (lattice x)=(if r then (LatticeDualGreen.op^t) (fun z => v (lattice z)) x else iter t (fun z => v (lattice z)) x) := by
  let f (z : Site) := v (lattice z)
  have eq (z : Point) (g : good z) : v z=lift f z := by
    obtain ⟨i,j⟩ := z; obtain ⟨a,b⟩ := g
    lift i to ℕ using a; lift j to ℕ using b
    simp [lift,good,f,lattice]
  rw [evolve_congr r t (lattice x) v (lift f) eq,←LatticeEntranceTransfer.power_eq _ _ _ _ (fun z hz => by simp [lift,hz])]
  cases r
  · rw [LatticeFixedSiteMoments.lifted_iter]; simp [lift,lattice,good,f]
  · rw [LatticeReverseLift.lift_power]; simp [lift,lattice,good,f]

noncomputable def expect (F G : LatticeWalkGreen.Field) (n : ℕ) (x y : Site) (f : Site → Site → ℝ) :=
  LatticeAngularWeightedLaw.expect F x (4*n) (fun u => LatticeReverseAngularWeightedLaw.expect G y (4*n) (f u))

theorem identity {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (gp : ∀ x,0 < G x) (n : ℕ) (x y : Site) :
    expect F G n x y (kernel F G n) =
      (n:ℝ)^(1+LatticeHarmonicProfile.order)*transition false (lattice x) (lattice y) (12*n)/(F x*G y) := by
  let h := 4*n
  let K (u v : Site) := transition false (lattice u) (lattice v) h
  let c := (n:ℝ)^(1+LatticeHarmonicProfile.order)
  have back (u : Site) : LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u) =
      (c/(F u*G y))*(LatticeDualGreen.op^h) (K u) y := by
    have e : (fun v => G v*kernel F G n u v)=(c/F u) • K u := by
      funext v; simp only [kernel,Pi.smul_apply,smul_eq_mul,c,h,K]; field_simp [(gp v).ne']
    rw [LatticeReverseAngularWeightedLaw.expect,e,map_smul,Pi.smul_apply,smul_eq_mul]; ring
  let B (u : Site) := (LatticeDualGreen.op^h) (K u) y
  have eq : (fun u => F u*LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u)) =
      fun u => (c/G y)*B u := by
    funext u; rw [back]; dsimp only [B]; field_simp [(fp u).ne']
  have join := LatticeCriticalKernel.join (lattice x) (lattice y) h h
  rw [at_site] at join
  have inside (u : Site) : evolve true h (fun v => transition false (lattice u) v h) (lattice y) = B u := by
    rw [at_site]; rfl
  simp only [Bool.false_eq_true,if_false,inside] at join
  have time : h+(h+h)=12*n := by dsimp [h]; omega
  rw [time] at join
  unfold expect LatticeAngularWeightedLaw.expect
  change iter h (fun u => F u*LatticeReverseAngularWeightedLaw.expect G y h (kernel F G n u)) x/F x=_
  rw [eq,iter_smul,join]; dsimp only [c]; ring
end LatticeHarmonicJoin
end

#print axioms LatticeGlobalWallBound.global

#print axioms LatticeCriticalSurvival.uniform

#print axioms LatticeCriticalKernel.uniform

#print axioms LatticeCriticalReturn.upper

#print axioms LatticeNormalizedKernel.bounded

#print axioms LatticeCompactKernel.uniform

#print axioms LatticeHarmonicJoin.identity
