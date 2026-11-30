import A361190DeepEntrance

section
namespace LatticeSubcriticalGrowth
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds order_pos)
open scoped Topology
noncomputable def radial (q : ℝ) (y : Site) := if good y then level y^q else 0

theorem decay {q : ℝ} (hq : 0 ≤ q) (less : q < order) (r : Bool) (x : Site) (hx : good x) :
    Tendsto (fun n => power good r (radial q) n x) atTop (𝓝 0) := by
  let e := (order-q)/32
  let t := (order+q)/4
  let δ := t-(1/2+e)*q
  have ep : 0 < e := by dsimp [e]; linarith
  have tp : 0 < t := by dsimp [t]; linarith [order_pos]
  have gap : 2*t<order := by dsimp [t]; linarith
  have dp : 0 < δ := by
    have z := mul_lt_mul_of_pos_right (less.trans order_bounds.2) ep
    dsimp [δ,t,e] at *; nlinarith only [z,less]
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp gap r x
  have pos (y : Site) : 0 ≤ radial q y := by unfold radial; split <;> first | rfl | exact Real.rpow_nonneg (le_trans zero_le_one (LatticeHarmonicLift.size_pos (by assumption))) _
  have bd (y : Site) (hy : good y) : radial q y ≤ 1*level y^4 := by
    simp only [radial,if_pos hy,one_mul]
    rw [←Real.rpow_natCast (level y) 4]
    exact Real.rpow_le_rpow_of_exponent_le (show 1 ≤ level y from LatticeHarmonicLift.size_pos hy) (less.trans order_bounds.2).le
  have pospow (n : ℕ) : 0 ≤ power good r (radial q) n x := by
    have z := power_scale good r 0 (radial q) n x
    simp only [zero_mul] at z
    rw [←z]; exact power_mono good r pos n x
  have split (n : ℕ) (p : 0 ≤ cutoff n) :
      power good r (radial q) n x ≤ (cutoff n)^q*live good r n x+power good r (beyond (cutoff n) (radial q)) n x := by
    have ub (y : Site) : radial q y ≤ (cutoff n)^q*(if good y then 1 else 0)+beyond (cutoff n) (radial q) y := by
      by_cases hy : good y
      · by_cases low : level y ≤ cutoff n
        · simp only [radial,beyond,hy,not_lt.mpr low,and_false,if_false,if_true,mul_one,add_zero]
          exact Real.rpow_le_rpow (le_trans zero_le_one (LatticeHarmonicLift.size_pos hy)) low hq
        · simp [beyond,hy,lt_of_not_ge low,Real.rpow_nonneg p q]
      · simp [radial,beyond,hy]
    simpa only [power_add,power_scale,live] using power_mono good r ub n x
  have d := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul ((8:ℝ)^q*C)).add
    ((tendsto_const_nhds (x:=384*Real.exp (level x))).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall pospow) _ (by simpa only [mul_zero,add_zero] using d)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn limit hn
  have np : 0<(n:ℝ) := by positivity
  have cut0 : 0 ≤ cutoff n := by dsimp [cutoff]; positivity
  have u := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow cut0 limit hq) (bounds good r n x).1
  have id : (8*(n:ℝ)^(1/2+e))^q=(8:ℝ)^q*((n:ℝ)^(-δ)*(n:ℝ)^t) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (Real.rpow_nonneg np.le _),←Real.rpow_mul np.le,←Real.rpow_add np]
    rw [show -δ+t=(1/2+e)*q by dsimp [δ]; ring]
  rw [id,mul_assoc,mul_assoc] at u
  have small : cutoff n^q * live good r n x ≤ (8:ℝ)^q*C*(n:ℝ)^(-δ) := by
    calc
      _ ≤ _ := u
      _ ≤ (8:ℝ)^q*((n:ℝ)^(-δ)*C) := by gcongr; exact hc n hn
      _ = _ := by ring
  apply (split n cut0).trans
  exact add_le_add small (by simpa using LatticeRadialTail.tail (by norm_num : (0:ℝ) ≤ 1) bd x hx r n (by omega) logn)
end LatticeSubcriticalGrowth
end

section
namespace LatticeHarmonicUniqueness
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeSubcriticalGrowth
open LatticeHarmonicProfile (order order_bounds)
open scoped Topology

theorem decay_of_bound {q : ℝ} (hq : 0 ≤ q) (less : q < order) (r : Bool) (x : Site) (hx : good x)
    {f : Field} {C : ℝ} (bd : ∀ y, |f y| ≤ C*radial q y) :
    Tendsto (fun n => power good r f n x) atTop (𝓝 0) := by
  have limit := (decay hq less r x hx).const_mul C
  simp only [mul_zero] at limit
  have lower := limit.neg
  rw [neg_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower limit
  · intro n
    have a (y : Site) : (-C)*radial q y ≤ f y := by linarith only [(abs_le.mp (bd y)).1]
    have b := power_mono good r a n x
    rw [power_scale] at b
    simpa only [neg_mul] using b
  · intro n
    simpa only [power_scale] using power_mono good r (fun y => (abs_le.mp (bd y)).2) n x

/-- Subcritical polynomial growth and zero killing boundary imply a harmonic function vanishes. -/
theorem liouville {q : ℝ} (hq : 0 ≤ q) (less : q < order) {r : Bool} {H : Field} {C : ℝ}
    (harm : ∀ x,Q r H x=H x) (bound : ∀ x, good x → |H x| ≤ C*level x^q) : ∀ x,H x=0 := by
  have off (x : Site) (hx : ¬good x) : H x=0 := by simpa [Q,hx] using (harm x).symm
  have bd (x : Site) : |H x| ≤ C*radial q x := by
    by_cases hx : good x
    · simpa [radial,hx] using bound x hx
    · simp [off x hx,radial,hx]
  have fixed (n : ℕ) (x : Site) : power good r H n x = H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [power,funext ih,Q] using harm x
  intro x
  by_cases hx : good x
  · have l := decay_of_bound hq less r x hx bd
    simp only [fixed] at l
    exact tendsto_nhds_unique tendsto_const_nhds l
  · exact off x hx

theorem unique {q : ℝ} (hq : 0 ≤ q) (less : q < order) {r : Bool} {H G : Field} {C : ℝ}
    (hh : ∀ x,Q r H x=H x) (hg : ∀ x,Q r G x=G x) (bd : ∀ x,good x → |H x-G x| ≤ C*level x^q) : H=G := by
  have harmonic (x : Site) : Q r (fun y => H y-G y) x=H x-G x := by
    rw [←hh x,←hg x]
    unfold Q; split
    · unfold free; ring
    · simp
  funext x
  exact sub_eq_zero.mp (liouville hq less harmonic bd x)
end LatticeHarmonicUniqueness
end

section
namespace LatticeCanonicalHarmonics
open Real LatticeTiltBarrier LatticeHarmonicLift LatticeGaussian LatticeHarmonicProfile
abbrev Field := LatticeWalkGreen.Field
abbrev NatSite := LatticeWalkGreen.Site
noncomputable def operator (r : Bool) (f : Field) := if r then LatticeDualBarrier.R f else LatticeWalkGreen.T f
noncomputable def mainTerm (r : Bool) := if r then LatticeDualGeometry.u else LatticeDiscreteProfile.u
noncomputable def errorWeight (r : Bool) := if r then LatticeDualBarrier.Vdual else LatticeWalkGreen.V

lemma step (r : Bool) (H : Field) (i j : ℕ) : Q r (lift H) (i,j) = operator r H (i,j) := by
  rcases j with _ | (_ | j)
  all_goals cases i <;> cases r
  all_goals simp (disch := omega) [operator,Q,free,lift,LatticeTiltBarrier.sign,good,LatticeWalkGreen.T,LatticeDualBarrier.R]
  all_goals try split_ifs <;> try omega
  all_goals congr 8 <;> omega

lemma lifted {r : Bool} {H : Field} (har : ∀ y, operator r H y=H y) (x : Site) : Q r (lift H) x=lift H x := by
  by_cases hx : good x
  · obtain ⟨i,j⟩ := x
    obtain ⟨hi,hj⟩ := hx
    lift i to ℕ using hi
    lift j to ℕ using hj
    rw [step,har]; simp [lift,good]
  · simp [Q,lift,hx]

lemma cubic_bound (r : Bool) (i j : ℕ) : errorWeight r (i,j) ≤ 12*level (i,j)^3 := by
  let s := level ((i:ℤ),(j:ℤ))
  have a : (i:ℝ)+1 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have b : (j:ℝ)+2 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have sp : 1 ≤ s := by dsimp [s,level]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have poly {u v : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) (us : u ≤ s) (vs : v ≤ s) :
      LatticeWalkGreen.barrier u v ≤ 11*s^3 := by
    unfold LatticeWalkGreen.barrier
    calc
      _ ≤ s*s*(7*s+4*s) := by gcongr
      _ = _ := by ring
  have sq : ((i:ℝ)+1)^2 ≤ s^3 := (pow_le_pow_left₀ (by positivity) a 2).trans (pow_le_pow_right₀ sp (by decide))
  have cu : 0 ≤ s^3 := pow_nonneg (zero_le_one.trans sp) 3
  cases r
  · have v := poly (by positivity : (0:ℝ) ≤ i+1) (by positivity : (0:ℝ) ≤ j+1) a (by linarith : (j:ℝ)+1 ≤ s)
    change LatticeWalkGreen.barrier _ _ ≤ 12*s^3
    linarith
  · have v := poly (by positivity : (0:ℝ) ≤ i+1) (by positivity : (0:ℝ) ≤ j+2) a b
    have h := mul_le_mul_of_nonneg_left (show 1-(1/2:ℝ)^(j+2) ≤ 1 by linarith [show 0 ≤ (1/2:ℝ)^(j+2) by positivity]) (sq_nonneg ((i:ℝ)+1))
    change LatticeWalkGreen.barrier _ _ + ((i:ℝ)+1)^2*(1-(1/2:ℝ)^(j+2)) ≤ 12*s^3
    linarith

def normalized (r : Bool) (H : Field) := (∀ y,operator r H y=H y) ∧
  ∃ D : ℝ, 0 ≤ D ∧ ∀ y, |H y-mainTerm r y| ≤ D*errorWeight r y

theorem unique (r : Bool) : ∃! H : Field, normalized r H := by
  have existsH : ∃ H : Field, normalized r H := by
    cases r
    · obtain ⟨H,_,har,bd,_⟩ := LatticeDiscreteProfile.positive_harmonic
      exact ⟨H,har,bd⟩
    · obtain ⟨H,_,har,bd,_⟩ := LatticeDualPositive.positive_reverse
      exact ⟨H,har,bd⟩
  obtain ⟨H,hH⟩ := existsH
  refine ⟨H,hH,?_⟩
  intro G hG
  obtain ⟨gg,D,d,gb⟩ := hG
  obtain ⟨hh,E,e,hb⟩ := hH
  have eq : lift G=lift H := by
    apply LatticeHarmonicUniqueness.unique (q:=3) (by norm_num) order_bounds.1 (lifted gg) (lifted hh) (C:=12*(D+E))
    intro z hz
    obtain ⟨i,j⟩ := z
    obtain ⟨hi,hj⟩ := hz
    lift i to ℕ using hi
    lift j to ℕ using hj
    have diff : |mainTerm r (i,j)-H (i,j)| ≤ E*errorWeight r (i,j) := by rw [abs_sub_comm]; exact hb _
    have b := (abs_sub_le (G (i,j)) (mainTerm r (i,j)) (H (i,j))).trans (add_le_add (gb _) diff)
    have c := mul_le_mul_of_nonneg_left (cubic_bound r i j) (add_nonneg d e)
    simp only [lift,good,Nat.cast_nonneg,Int.toNat_natCast,and_self,if_true,Real.rpow_ofNat]
    linarith only [b,c]
  funext y
  obtain ⟨i,j⟩ := y
  simpa [lift,good] using congrFun eq ((i:ℤ),(j:ℤ))
end LatticeCanonicalHarmonics
end

section
namespace LatticeRadialJet
open Complex Real LatticeHarmonicProfile LatticeDiscreteProfile
open scoped ComplexConjugate
noncomputable def average (f : ℂ → ℂ) := f up/4+f down/4+f leftStep/2
noncomputable def model (z A B C v : ℂ) := (Complex.normSq (z+v):ℂ)*(A+v*B+v^2/2*C)

theorem polynomial (z A B C : ℂ) :
    average (model z A B C) = (Complex.normSq z:ℂ)*A + A/2 + z*B/2 +
      B/8 + ((z-3*conj z)/16-1/32)*C := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,s]; norm_num
  apply Complex.ext <;> simp [average,model,up,down,leftStep,point,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,pow_two] <;> ring_nf <;> simp only [s,s4] <;> ring

theorem product {z : ℂ} (hz : z ≠ 0) : z*jet 1 z=(order:ℂ)*z^(order:ℂ) := by
  have eq := Complex.cpow_add (x:=z) (y:=(order:ℂ)-1) (z:=1) hz
  simp only [sub_add_cancel,Complex.cpow_one] at eq
  simp only [jet,falling,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one]
  rw [eq]; ring

noncomputable def residual (z : ℂ) := jet 1 z/8+((z-3*conj z)/16-1/32)*jet 2 z

theorem leading {z : ℂ} (hz : z ≠ 0) :
    average (fun v => (Complex.normSq (z+v):ℂ)*quadratic z v) =
      (Complex.normSq z:ℂ)*z^(order:ℂ)+((order+1:ℝ):ℂ)/2*z^(order:ℂ)+residual z := by
  have p := polynomial z (jet 0 z) (jet 1 z) (jet 2 z)
  change average (model z (jet 0 z) (jet 1 z) (jet 2 z))=_
  rw [p,product hz,show jet 0 z=z^(order:ℂ) by simp [jet,falling]]
  dsimp only [residual]; push_cast; ring
end LatticeRadialJet
end

section
namespace LatticeRadialError
open Complex Real LatticeHarmonicProfile LatticeDiscreteProfile LatticeRadialJet
open scoped ComplexConjugate

noncomputable def errConst (v : ℂ) := (1+‖v‖)^2*(smallConstant*‖v‖^3+largeConstant*‖v‖^order)
noncomputable def jetConst := |falling order 1|+2*|falling order 2|

lemma small_error {z : ℂ} (cone : ‖z‖ ≤ 2*z.re) (hz : 1 ≤ ‖z‖) (v : ℂ) :
    ‖(Complex.normSq (z+v):ℂ)*((z+v)^(order:ℂ)-quadratic z v)‖ ≤ errConst v * ‖z‖^3 := by
  have h := all_jumps z v cone (zero_lt_one.trans_le hz)
  have sub : ‖z‖^(order-3) ≤ ‖z‖ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hz (show order-3≤1 by linarith [order_bounds.2])
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have bg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have e : ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤ (smallConstant*‖v‖^3+largeConstant*‖v‖^order)*‖z‖ := by
    apply h.trans
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sub sm) (pow_nonneg (norm_nonneg v) 3)
    have q := le_mul_of_one_le_right (mul_nonneg bg (Real.rpow_nonneg (norm_nonneg v) order)) hz
    linarith only [p,q]
  have r : ‖z+v‖ ≤ (1+‖v‖)*‖z‖ := (norm_add_le ..).trans (by nlinarith only [le_mul_of_one_le_right (norm_nonneg v) hz])
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) r 2) e (norm_nonneg _) (sq_nonneg _)).trans_eq
  unfold errConst; ring

lemma residual {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖LatticeRadialJet.residual z‖ ≤ jetConst*‖z‖^3 := by
  have coeff : ‖(z-3*conj z)/16-1/32‖ ≤ 2*‖z‖ := by
    have a := norm_sub_le z (3*conj z)
    have b := norm_sub_le ((z-3*conj z)/16) (1/32:ℂ)
    simp only [norm_mul,Complex.norm_conj,Complex.norm_ofNat,norm_div,norm_one] at a b
    linarith only [a,b,hz]
  have jetbd (k m : ℕ) (le : order-k ≤ m) : ‖jet k z‖ ≤ |falling order k| * ‖z‖^m := by
    have eq : ‖jet k z‖ = |falling order k| * ‖z‖^(order-k) := by
      simp only [jet,norm_mul,Complex.norm_real,Real.norm_eq_abs,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real]
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hz le) (abs_nonneg _)
  have a := jetbd 1 3 (by push_cast; linarith [order_bounds.2])
  have b := jetbd 2 2 (by push_cast; linarith [order_bounds.2])
  unfold LatticeRadialJet.residual
  apply (norm_add_le ..).trans
  rw [norm_div,Complex.norm_ofNat,norm_mul]
  have ub := mul_le_mul coeff b (norm_nonneg _) (by positivity)
  unfold jetConst
  nlinarith only [a,ub,norm_nonneg (jet 1 z)]
end LatticeRadialError
end

section
namespace LatticeRadialDrift
open Real Complex LatticeHarmonicProfile LatticeDiscreteProfile LatticeWalkGreen LatticeRadialJet LatticeRadialError

noncomputable def radialValue (z : ℂ) := Complex.normSq z*profile z
noncomputable def moment (x : Site) := radialValue (z x)
noncomputable def size (x : Site) : ℝ := (x.1:ℝ)+x.2+4
noncomputable def constant := (errConst up/4+errConst down/4+errConst leftStep/2)+jetConst

lemma step_eq (x : Site) : T moment x =
    radialValue (z x+up)/4+radialValue (z x+down)/4+radialValue (z x+leftStep)/2 := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have left (b : ℝ) (hb : 0 ≤ b) : radialValue (point 0 b)=0 := by simp [radialValue,(wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : radialValue (point a 0)=0 := by simp [radialValue,(wall_values ha).1]
  obtain ⟨i,j⟩ := x
  dsimp only [T,moment,z,up,down,leftStep,Prod.fst,Prod.snd]
  rw [add,add,add]
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

theorem bound (x : Site) :
    |T moment x-moment x-((order+1)/2)*u x| ≤ constant*(size x)^3 := by
  let Z := z x
  have cone : ‖Z‖ ≤ 2*Z.re := point_margin (by positivity) (by positivity)
  have one : 1 ≤ ‖Z‖ := by
    have re := Complex.re_le_norm Z
    change (((x.1:ℝ)+1)+((x.2:ℝ)+1))/2 ≤ _ at re
    linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have hi : ‖Z‖ ≤ size x := by
    change _ ≤ 2 * ((((x.1:ℝ)+1) + ((x.2:ℝ)+1)) / 2) at cone
    dsimp [size]; linarith
  let E (v : ℂ) := (Complex.normSq (Z+v):ℂ)*((Z+v)^(order:ℂ)-quadratic Z v)
  have defect : T moment x-moment x-((order+1)/2)*u x =
      (E up).im/4+(E down).im/4+(E leftStep).im/2+(LatticeRadialJet.residual Z).im := by
    have p := congrArg Complex.im (leading (z:=Z) (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.div_ofNat_re,zero_div,zero_mul,add_zero] at p
    rw [step_eq]
    simp only [E,moment,u,radialValue,profile,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.sub_im]
    dsimp only [Z] at *
    linarith only [p]
  rw [defect]
  have eb (v : ℂ) : |(E v).im| ≤ errConst v*‖Z‖^3 := (Complex.abs_im_le_norm _).trans (small_error cone one v)
  have ub := (Complex.abs_im_le_norm _).trans (LatticeRadialError.residual one)
  have tri := abs_add_le ((E up).im/4+(E down).im/4+(E leftStep).im/2) (LatticeRadialJet.residual Z).im
  have tri' := abs_add_le ((E up).im/4+(E down).im/4) ((E leftStep).im/2)
  have tri'' := abs_add_le ((E up).im/4) ((E down).im/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at tri' tri''
  have nn (v : ℂ) : 0 ≤ errConst v := by unfold errConst smallConstant largeConstant; positivity
  have cn : 0 ≤ constant := by dsimp [constant,jetConst]; positivity [nn up,nn down,nn leftStep]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Z) hi 3) cn)
  unfold constant
  linarith only [eb up,eb down,eb leftStep,ub,tri,tri',tri'']
end LatticeRadialDrift
end

section
namespace LatticeFixedSiteMoments
open Filter Real Finset LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
open LatticeHarmonicLift LatticeRadialDrift
open scoped Topology

lemma lifted_iter (f : LatticeWalkGreen.Field) (n : ℕ) :
    LatticeStripStop.power LatticeTiltBarrier.good false (lift f) n=lift (iter n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    change (if LatticeTiltBarrier.good x then LatticeTiltBarrier.free false _ x else 0)=_
    rw [ih]
    change LatticeTiltBarrier.Q false (lift (iter n f)) x=lift (T (iter n f)) x
    by_cases hx : LatticeTiltBarrier.good x
    · obtain ⟨i,j⟩ := x; obtain ⟨a,b⟩ := hx
      lift i to ℕ using a; lift j to ℕ using b
      rw [LatticeCanonicalHarmonics.step]; simp [lift,LatticeTiltBarrier.good,LatticeCanonicalHarmonics.operator]
    · simp [LatticeTiltBarrier.Q,lift,hx]

lemma cubic_decay {f : LatticeWalkGreen.Field} {C : ℝ} (bd : ∀ q, |f q| ≤ C*(LatticeRadialDrift.size q)^3)
    (x : LatticeWalkGreen.Site) : Tendsto (fun n => iter n f x) atTop (𝓝 0) := by
  have bound (y : LatticeTiltBarrier.Site) : |lift f y| ≤ C*LatticeSubcriticalGrowth.radial 3 y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨i,j⟩ := y; obtain ⟨a,b⟩ := gy
      lift i to ℕ using a; lift j to ℕ using b
      simpa [lift,LatticeTiltBarrier.good,LatticeSubcriticalGrowth.radial,LatticeRadialDrift.size,LatticeGaussian.level]
        using bd (i,j)
    · simp [lift,gy,LatticeSubcriticalGrowth.radial]
  obtain ⟨i,j⟩ := x
  have l := LatticeHarmonicUniqueness.decay_of_bound (by norm_num : (0:ℝ) ≤ 3) order_bounds.1 false
    ((i:ℤ),(j:ℤ)) (by simp [LatticeTiltBarrier.good]) bound
  simpa [lifted_iter,lift,LatticeTiltBarrier.good] using l

theorem second_moment {H : LatticeWalkGreen.Field}
    (hu : ∀ x,Tendsto (fun n => iter n u x) atTop (𝓝 (H x))) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n moment x / n) atTop (𝓝 (((order+1)/2)*H x)) := by
  let c := (order+1)/2
  let d (y : LatticeWalkGreen.Site) := T moment y-moment y
  let e (y : LatticeWalkGreen.Site) := d y-c*u y
  have small := cubic_decay (f:=e) (C:=LatticeRadialDrift.constant) LatticeRadialDrift.bound x
  have identity : d=fun y => c*u y+e y := by funext y; dsimp [e]; ring
  have dr : Tendsto (fun n => iter n d x) atTop (𝓝 (c*H x)) := by
    have l := ((hu x).const_mul c).add small
    simp only [add_zero] at l
    apply l.congr; intro n
    rw [identity,iter_add,iter_smul]
  have telesc (n : ℕ) : iter n moment x=moment x+∑ k ∈ range n, iter k d x := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have st : T moment=fun y => moment y+d y := by funext y; dsimp [d]; ring
      rw [←congrFun (iterate_step n moment) x,st,iter_add,ih,sum_range_succ]; ring
  have init : Tendsto (fun n : ℕ => moment x/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := init.add dr.cesaro
  simp only [zero_add] at lim
  apply lim.congr; intro n; rw [telesc,add_div]; ring

theorem entrance : ∃ H : LatticeWalkGreen.Field, (∀ x,0 < H x) ∧ LatticeCanonicalHarmonics.normalized false H ∧
    (∀ x, Tendsto (fun n : ℕ => iter n u x) atTop (𝓝 (H x))) ∧
    (∀ x,Tendsto (fun n : ℕ => iter n moment x / n) atTop (𝓝 (((order+1)/2)*H x))) := by
  obtain ⟨D,d,G,lim,har,bd⟩ := approx_harmonic
  obtain ⟨H,pos,hH,bH,_⟩ := positive_harmonic
  obtain ⟨U,_,unique⟩ := LatticeCanonicalHarmonics.unique false
  have same := (unique G ⟨har,D,d,bd⟩).trans (unique H ⟨hH,bH⟩).symm
  subst G
  exact ⟨H,pos,⟨hH,bH⟩,lim,second_moment lim⟩
end LatticeFixedSiteMoments
end

section
namespace LatticeFifthMoment
open Real Filter LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticeHarmonicProfile (order order_bounds)
open scoped Topology
lemma finite_speed (r : Bool) (n : ℕ) (x : Site) {f g : Field}
    (bd : ∀ y, level y ≤ level x+n → f y ≤ g y) : power good r f n x ≤ power good r g n x := by
  induction n generalizing x with
  | zero => exact bd x (by simp)
  | succ n ih =>
    simp only [power]
    split
    · unfold free; dsimp only
      gcongr <;> apply ih <;> intro y reach <;> apply bd y
      all_goals
        rcases x with ⟨i,j⟩; cases r <;> simp [level,LatticeTiltBarrier.sign] at reach ⊢ <;> linarith
    · rfl

noncomputable def moment (k : ℕ) (y : Site) := if good y then level y^k else 0

theorem decay (r : Bool) (x : Site) (hx : good x) :
    Tendsto (fun n : ℕ => power good r (moment 5) n x/n) atTop (𝓝 0) := by
  let e := (order-3)/32
  let t := 3/2+8*e
  have ep : 0 < e := by dsimp [e]; linarith [order_bounds.1]
  have tp : 0 < t := by dsimp [t]; positivity
  have gap : 2*t<order := by dsimp [t,e]; linarith [order_bounds.1]
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp gap r x
  have lx : 1 ≤ level x := LatticeHarmonicLift.size_pos hx
  have pos (k y) : 0 ≤ moment k y := by
    unfold moment; split <;> first | rfl | exact pow_nonneg (le_trans zero_le_one (LatticeHarmonicLift.size_pos (by assumption))) _
  have pospow (n : ℕ) : 0 ≤ power good r (moment 5) n x := by
    have z := power_scale good r 0 (moment 5) n x
    simp only [zero_mul] at z; rw [←z]; exact power_mono good r (pos 5) n x
  have tail (n : ℕ) (hn : 0 < n) (logn : 1 ≤ Real.log n) :
      power good r (beyond (cutoff n) (moment 4)) n x ≤ 384*Real.exp (level x)/n := by
    simpa using LatticeRadialTail.tail (f:=moment 4) (C:=1) (by norm_num)
      (fun y gy => by simp [moment,gy]) x hx r n hn logn
  have split (n : ℕ) (cut0 : 0 ≤ cutoff n) :
      power good r (moment 5) n x ≤ (cutoff n)^5*live good r n x+
        (level x+n)*power good r (beyond (cutoff n) (moment 4)) n x := by
    have bd (y : Site) (reach : level y ≤ level x+n) :
        moment 5 y ≤ cutoff n^5*(if good y then 1 else 0)+(level x+n)*beyond (cutoff n) (moment 4) y := by
      by_cases gy : good y
      · have ny : 0 ≤ level y := zero_le_one.trans (LatticeHarmonicLift.size_pos gy)
        by_cases low : level y ≤ cutoff n
        · simpa [moment,beyond,gy,not_lt.mpr low] using pow_le_pow_left₀ ny low 5
        · have far : good y ∧ cutoff n < level y := ⟨gy,lt_of_not_ge low⟩
          simp only [beyond,if_pos far,moment,if_pos gy,mul_one]
          nlinarith only [pow_nonneg cut0 5,mul_le_mul_of_nonneg_right reach (pow_nonneg ny 4)]
      · simp [moment,beyond,gy]
    simpa only [power_add,power_scale,live] using finite_speed r n x bd
  have l := (((tendsto_rpow_neg_atTop (show 0 < 3*e by positivity)).comp tendsto_natCast_atTop_atTop).const_mul ((8:ℝ)^5*C)).add
    ((tendsto_const_nhds (x:=(level x+1)*(384*Real.exp (level x)))).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pospow n) (Nat.cast_nonneg n)) _ (by simpa only [mul_zero,add_zero] using l)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn cutoffbd hn
  have np : 0 < (n:ℝ) := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have cut0 : 0 ≤ cutoff n := by dsimp [cutoff]; positivity
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cut0 cutoffbd 5) (bounds good r n x).1
  have id : (8*(n:ℝ)^(1/2+e))^5=8^5*((n:ℝ)^(-(3*e))*(n:ℝ)^t)*(n:ℝ) := by
    rw [mul_pow,←Real.rpow_mul_natCast np.le,←Real.rpow_add np,mul_assoc,←Real.rpow_add_one np.ne']
    rw [show -(3*e)+t+1=(1/2+e)*(5:ℕ) by dsimp [t]; push_cast; ring]
  have inner : cutoff n^5*live good r n x ≤ (8^5*C*(n:ℝ)^(-(3*e)))*n := by
    apply u.trans
    rw [id]
    have v := mul_le_mul_of_nonneg_left (hc n hn) (show 0 ≤ 8^5*(n:ℝ)^(-(3*e))*(n:ℝ) by positivity)
    linarith only [v]
  have outside := mul_le_mul_of_nonneg_left (tail n (by omega) logn) (show 0 ≤ level x+(n:ℝ) by linarith)
  have geom : level x+(n:ℝ) ≤ (level x+1)*n := by nlinarith only [le_mul_of_one_le_right (zero_le_one.trans lx) n1]
  apply (div_le_iff₀ np).mpr
  have ext := outside.trans (mul_le_mul_of_nonneg_right geom (show 0 ≤ 384*Real.exp (level x)/(n:ℝ) by positivity))
  have eq : ((level x+1)*n)*(384*Real.exp (level x)/(n:ℝ))=((level x+1)*(384*Real.exp (level x))/(n:ℝ))*n := by ring
  rw [eq] at ext
  change _ ≤ (8^5*C*(n:ℝ)^(-(3*e))+_)*n
  rw [add_mul]; exact (split n cut0).trans (add_le_add inner ext)
end LatticeFifthMoment
end

section
namespace LatticeDoobRadius
open Filter Real LatticeDiscreteProfile LatticeWalkGreen LatticeHarmonicProfile LatticeFixedSiteMoments
open LatticeHarmonicLift
open scoped Topology

lemma fifth_decay {f : LatticeWalkGreen.Field} {C : ℝ} (bd : ∀ q, |f q| ≤ C*(LatticeRadialDrift.size q)^5)
    (x : LatticeWalkGreen.Site) : Tendsto (fun n : ℕ => iter n f x/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good false
  have bound (y) : |lift f y| ≤ C*LatticeFifthMoment.moment 5 y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFifthMoment.moment,LatticeRadialDrift.size,LatticeGaussian.level] using bd (a,b)
    · simp [lift,gy,LatticeFifthMoment.moment]
  have ab (n : ℕ) : |iter n f (i,j)| ≤ C*P (LatticeFifthMoment.moment 5) n X := by
    have a (y) : (-C)*LatticeFifthMoment.moment 5 y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good false a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good false (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,lifted_iter] at lo hi
    change _ ≤ lift (iter n f) X at lo
    change lift (iter n f) X ≤ _ at hi
    have eq : lift (iter n f) X=iter n f (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeFifthMoment.decay false X (by simp [X,LatticeTiltBarrier.good])).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ)),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (Nat.cast_nonneg _)

noncomputable def weightedRadius (H : LatticeWalkGreen.Field) (x : LatticeWalkGreen.Site) :=
  Complex.normSq (z x)*H x

theorem second {H : LatticeWalkGreen.Field} (pos : ∀ x,0 < H x) (norm : LatticeCanonicalHarmonics.normalized false H)
    (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n (weightedRadius H) x / (n:ℝ) / H x) atTop (𝓝 ((order+1)/2)) := by
  obtain ⟨G,_,normal,_,rad⟩ := entrance
  obtain ⟨U,_,unique⟩ := LatticeCanonicalHarmonics.unique false
  have eq := (unique G normal).trans (unique H norm).symm
  subst G
  obtain ⟨_,D,dp,bd⟩ := norm
  let f (y : LatticeWalkGreen.Site) := weightedRadius H y-LatticeRadialDrift.moment y
  have err (y : LatticeWalkGreen.Site) : |f y| ≤ (12*D)*(LatticeRadialDrift.size y)^5 := by
    obtain ⟨i,j⟩ := y
    let Z := z (i,j)
    let s := LatticeRadialDrift.size (i,j)
    have sm : ‖Z‖ ≤ s := by
      have v := point_margin (show (0:ℝ) ≤ i+1 by positivity) (show (0:ℝ) ≤ j+1 by positivity)
      change ‖Z‖ ≤ 2 * ((((i:ℝ)+1) + ((j:ℝ)+1)) / 2) at v
      dsimp [s,LatticeRadialDrift.size]; linarith only [v]
    have b := (bd (i,j)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i j) dp)
    change |H (i,j)-u (i,j)| ≤ D*(12*s^3) at b
    change |Complex.normSq Z*H (i,j)-Complex.normSq Z*u (i,j)| ≤ (12*D)*s^5
    rw [←mul_sub,abs_mul,abs_of_nonneg (Complex.normSq_nonneg Z),Complex.normSq_eq_norm_sq]
    have ub := mul_le_mul (pow_le_pow_left₀ (norm_nonneg Z) sm 2) b (abs_nonneg _) (sq_nonneg s)
    linarith only [ub]
  have l := (fifth_decay err x).add (rad x)
  simp only [zero_add] at l
  have tot : Tendsto (fun n : ℕ => iter n (weightedRadius H) x/(n:ℝ)) atTop (𝓝 (((order+1)/2)*H x)) := by
    apply l.congr; intro n
    have e : weightedRadius H=fun y => f y+LatticeRadialDrift.moment y := by funext y; dsimp [f]; ring
    rw [e,iter_add,add_div]
  simpa only [mul_div_cancel_right₀ _ (pos x).ne'] using tot.div_const (H x)
end LatticeDoobRadius
end

section
namespace LatticeDoobTightness
open Real Filter LatticeDiscreteProfile LatticeHarmonicProfile LatticeWalkGreen LatticeDoobRadius
open scoped Topology
noncomputable def outside (H : LatticeWalkGreen.Field) (n : ℕ) (R : ℝ) (y : Site) :=
  if R*Real.sqrt n ≤ ‖z y‖ then H y else 0

/-- From every fixed starting site, the rescaled Doob endpoints are tight, with an explicit radial bound. -/
theorem tail {H : LatticeWalkGreen.Field} (pos : ∀ x,0 < H x) (normal : LatticeCanonicalHarmonics.normalized false H)
    (x : Site) {R ε : ℝ} (rp : 0 < R) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, iter n (outside H n R) x/H x ≤ (((order+1)/2)+ε)/R^2 := by
  have h := (second pos normal x).eventually_lt_const (show (order+1)/2 < (order+1)/2+ε by linarith)
  filter_upwards [h,eventually_ge_atTop 1] with n hn np
  have p : 0 < (n:ℝ) := by positivity
  have sq (y : Site) : (R^2*(n:ℝ))*outside H n R y ≤ weightedRadius H y := by
    unfold outside weightedRadius
    split
    · rename_i far
      rw [Complex.normSq_eq_norm_sq]
      apply mul_le_mul_of_nonneg_right _ (pos y).le
      simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using pow_le_pow_left₀ (by positivity) far 2
    · simp [mul_nonneg (Complex.normSq_nonneg _) (pos y).le]
  have b := iter_mono sq n x
  rw [iter_smul] at b
  have u := (div_lt_iff₀ (pos x)).mp hn
  have v := (div_lt_iff₀ p).mp u
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pos x)).mpr
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [b,v]
end LatticeDoobTightness
end

#print axioms LatticeSubcriticalGrowth.decay

#print axioms LatticeHarmonicUniqueness.liouville

#print axioms LatticeCanonicalHarmonics.unique

#print axioms LatticeRadialDrift.bound

#print axioms LatticeFixedSiteMoments.entrance

#print axioms LatticeFifthMoment.decay

#print axioms LatticeDoobRadius.second

#print axioms LatticeDoobTightness.tail
