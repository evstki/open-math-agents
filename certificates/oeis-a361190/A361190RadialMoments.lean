import A361190CornerRadius

import Mathlib.Probability.Distributions.Gamma

section
namespace LatticePolynomialTails
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open scoped Topology
noncomputable def radius (m n : ℕ) := (m+2:ℝ)*cutoff n

theorem far (r : Bool) (x : Site) (hx : good x) (m n : ℕ) (hn : 0 < n) (logn : 1 ≤ Real.log n) :
    power good r (beyond (radius m n) (LatticeFifthMoment.moment m)) n x ≤
      (1+level x)^m*Real.exp (level x)/n := by
  let S := Real.sqrt (n:ℝ)
  let l := Real.sqrt (Real.log n)
  let b := l/S
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sp : 0 < S := Real.sqrt_pos.mpr np
  have lp : 0 < l := Real.sqrt_pos.mpr (by linarith)
  have bp : 0 < b := div_pos lp sp
  have b1 : b ≤ 1 := (div_le_one sp).mpr (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos np]))
  have ss : S^2=(n:ℝ) := Real.sq_sqrt np.le
  have ll : l^2=Real.log n := Real.sq_sqrt (by linarith)
  have nb : (n:ℝ)*b^2=Real.log n := by dsimp [b]; rw [div_pow,ss,ll]; field_simp
  have br : b*radius m n=8*((m:ℝ)+2)*Real.log n := by
    change l/S*((m+2:ℝ)*(8*S*l))=_; rw [←ll]; field_simp
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  let A := ((level x+n)^m)*Real.exp (-(b*radius m n))
  have an : 0 ≤ A := by dsimp [A]; positivity
  have bound (y : Site) (reach : level y ≤ level x+n) :
      beyond (radius m n) (LatticeFifthMoment.moment m) y ≤ A*tilt b y := by
    unfold beyond; split
    · rename_i yes
      have ny : 0 ≤ level y := zero_le_one.trans (LatticeHarmonicLift.size_pos yes.1)
      have ex : 1 ≤ Real.exp (-(b*radius m n)+b*level y) := Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left yes.2.le bp.le])
      simp only [LatticeFifthMoment.moment,if_pos yes.1,A,tilt,mul_assoc,←Real.exp_add]
      exact (pow_le_pow_left₀ ny reach m).trans (le_mul_of_one_le_right (by positivity) ex)
    · unfold tilt; positivity
  have u := LatticeFifthMoment.finite_speed r n x bound
  rw [power_scale] at u
  apply u.trans
  apply (mul_le_mul_of_nonneg_left (power_tilt r b n x) an).trans
  have boundExp : Real.exp (-(b*radius m n)+((n:ℝ)*b^2/2+b*level x)) ≤ Real.exp (level x)/(n:ℝ)^(m+1) := by
    rw [←Real.exp_log np,←Real.exp_nat_mul,←Real.exp_sub,Real.exp_log np,nb,br]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right b1 lx,logn,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (show 0 ≤ Real.log n by linarith)]
  have geom : level x+(n:ℝ) ≤ (1+level x)*n := by nlinarith only [le_mul_of_one_le_right lx n1]
  change ((level x+n)^m*Real.exp _)*(Real.exp _*Real.exp _) ≤ _
  rw [mul_assoc,←Real.exp_add,←Real.exp_add]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) geom m) boundExp (Real.exp_pos _).le (by positivity)).trans_eq
  rw [mul_pow,pow_succ]
  field_simp
end LatticePolynomialTails
end

section
namespace LatticeMomentHierarchy
open Filter Real LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment LatticeHarmonicProfile
open scoped Topology
/-- At every order the cubic Taylor error is negligible on its natural time scale. -/
theorem below (r : Bool) (x : Site) (hx : good x) (k : ℕ) :
    Tendsto (fun n : ℕ => power good r (moment (2*k+3)) n x/(n:ℝ)^k) atTop (𝓝 0) := by
  let m := 2*k+3
  let d := (order-3)/8
  let e := d/(m:ℝ)
  let t := (order+3)/4
  have mp : 0 < (m:ℝ) := by dsimp [m]; positivity
  have dp : 0 < d := by dsimp [d]; linarith [order_bounds.1]
  have ep : 0 < e := div_pos dp mp
  have tp : 0 < t := by dsimp [t]; positivity [order_pos]
  have gap : 2*t < order := by dsimp [t]; linarith [order_bounds.1]
  have rel : (1/2+e)*(m:ℝ) = -d+t+k := by
    rw [add_mul,show e*(m:ℝ)=d from div_mul_cancel₀ d mp.ne']
    dsimp only [m,t,d]; push_cast; ring
  obtain ⟨C,cp,hc⟩ := LatticeSurvivalRate.survival_upper tp gap r x
  let A := (((m:ℝ)+2)*8)^m
  let J := (1+level x)^m*Real.exp (level x)
  have lx : 0 ≤ level x := zero_le_one.trans (LatticeHarmonicLift.size_pos hx)
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have pos (y : Site) : 0 ≤ moment m y := by
    unfold moment; split <;> first | rfl | exact pow_nonneg (le_trans zero_le_one (LatticeHarmonicLift.size_pos (by assumption))) _
  have pospow (n : ℕ) : 0 ≤ power good r (moment m) n x := by
    have z := power_scale good r 0 (moment m) n x
    simp only [zero_mul] at z; rw [←z]; exact power_mono good r pos n x
  have l := (((tendsto_rpow_neg_atTop dp).comp tendsto_natCast_atTop_atTop).const_mul (A*C)).add
    ((tendsto_const_nhds (x:=J)).div_atTop tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (pospow n) (by positivity)) _ (by simpa only [mul_zero,add_zero] using l)
  filter_upwards [LatticeSurvivalLower.log_ready,cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  have np : 0 < (n:ℝ) := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have split : power good r (moment m) n x ≤ R^m*live good r n x+power good r (beyond R (moment m)) n x := by
    have bd (y : Site) : moment m y ≤ R^m*(if good y then 1 else 0)+beyond R (moment m) y := by
      by_cases gy : good y
      · by_cases low : level y ≤ R
        · simpa [moment,beyond,gy,not_lt.mpr low] using pow_le_pow_left₀ (show 0 ≤ level y from zero_le_one.trans (LatticeHarmonicLift.size_pos gy)) low m
        · simp [beyond,gy,lt_of_not_ge low,pow_nonneg rp m]
      · simp [moment,beyond,gy]
    simpa only [power_add,power_scale,live] using power_mono good r bd n x
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have mass := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp rad m) (bounds good r n x).1
  have id : (((m:ℝ)+2)*8*(n:ℝ)^(1/2+e))^m=A*((n:ℝ)^(-d)*(n:ℝ)^t)*(n:ℝ)^k := by
    rw [mul_pow,←Real.rpow_mul_natCast np.le,rel,Real.rpow_add np,Real.rpow_add np,Real.rpow_natCast]
    dsimp [A]; ring
  rw [id] at mass
  have inner : R^m*live good r n x ≤ A*C*(n:ℝ)^(-d)*n^k := by
    apply mass.trans
    have bd := mul_le_mul_of_nonneg_left (hc n hn) (show 0 ≤ A*(n:ℝ)^(-d)*n^k by positivity)
    linarith only [bd]
  have outer : power good r (beyond R (moment m)) n x ≤ (J/n)*n^k :=
    (far r x hx m n (by omega) logn).trans (le_mul_of_one_le_right (div_nonneg jp np.le) (one_le_pow₀ n1))
  apply (div_le_iff₀ (pow_pos np k)).mpr
  change _ ≤ (A*C*(n:ℝ)^(-d)+J/n)*n^k
  rw [add_mul]; exact split.trans (add_le_add inner outer)
end LatticeMomentHierarchy
end

section
namespace LatticeMomentSummation
open Real Filter Finset Asymptotics
open scoped Topology
noncomputable def increment (k n : ℕ) : ℝ := ((n:ℝ)+1)^(k+1)-(n:ℝ)^(k+1)

lemma scale (k : ℕ) : Tendsto (fun n : ℕ => increment k n/(n:ℝ)^k) atTop (𝓝 ((k:ℝ)+1)) := by
  induction k with
  | zero => simpa [increment] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
  | succ k ih =>
    have one : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have l := (((one.const_add 1).mul ih).add_const 1)
    simp only [add_zero,one_mul,Nat.cast_succ]
    simp only [add_zero,one_mul] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (n:ℝ) ≠ 0 := by positivity
    dsimp [increment]; simp only [pow_succ]; field_simp; ring

lemma sum (k n : ℕ) : ∑ j ∈ range n, increment k j = (n:ℝ)^(k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,increment,Nat.cast_succ]; ring

theorem integrate {f : ℕ → ℝ} {k : ℕ} {L : ℝ}
    (der : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)^(k+1)) atTop (𝓝 (L/((k:ℝ)+1))) := by
  let c := L/((k:ℝ)+1)
  let err (n : ℕ) := (f (n+1)-f n)-c*increment k n
  have pos (n : ℕ) : 0 < increment k n :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith : (n:ℝ)<n+1) (Nat.cast_nonneg n) (by omega))
  have l : Tendsto (fun n : ℕ => (f (n+1)-f n)/increment k n) atTop (𝓝 c) := by
    apply (der.div (scale k) (by positivity)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn; exact div_div_div_cancel_right₀ (by positivity) _ _
  have e : err =o[atTop] increment k := by
    apply isLittleO_of_tendsto (fun n eq => False.elim ((pos n).ne' eq))
    have h := l.sub_const c
    simp only [sub_self] at h
    apply h.congr; intro n
    simp [err,sub_div,(pos n).ne']
  have big : Tendsto (fun n : ℕ => (n:ℝ)^(k+1)) atTop atTop := (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have es := e.sum_range (fun n => (pos n).le) (by simpa only [sum] using big)
  simp only [sum] at es
  have o := es.tendsto_div_nhds_zero
  have prefixSum (n : ℕ) : ∑ j ∈ range n,err j=f n-f 0-c*(n:ℝ)^(k+1) := by
    unfold err
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum,Finset.sum_range_sub]
  have offset : Tendsto (fun n : ℕ => f 0/(n:ℝ)^(k+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
  have z := (o.add offset).add_const c
  simp only [add_zero,zero_add] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [prefixSum]; field_simp; ring
end LatticeMomentSummation
end

section
namespace LatticeRadialPolynomial
noncomputable def linear (p : ℂ) (k : ℕ) (a b : ℂ) := (p+k)*a+k*b
noncomputable def second (p : ℂ) (k : ℕ) (a b : ℂ) :=
  (p+k)*(p+k-1)/2*a^2+(k:ℂ)*(p+k)*a*b+(k:ℂ)*(k-1)/2*b^2
noncomputable def jet (p : ℂ) (k : ℕ) (a b : ℂ) := 1+linear p k a b+second p k a b
noncomputable def product (p : ℂ) (k : ℕ) (a b : ℂ) :=
  (1+p*a+p*(p-1)/2*a^2)*((1+a)*(1+b))^k

theorem step (p : ℂ) (k : ℕ) (a b : ℂ) :
    jet p k a b*((1+a)*(1+b))-jet p (k+1) a b =
      linear p k a b*(a*b)+second p k a b*(a+b+a*b) := by
  simp only [jet,linear,second,Nat.cast_succ]; ring

theorem error (p : ℂ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℂ) {s : ℝ},
    ‖a‖ ≤ s → ‖b‖ ≤ s → s ≤ 1 → ‖product p k a b-jet p k a b‖ ≤ C*s^3 := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩; intro a b s _ _ _
    simp [product,jet,linear,second]
  | succ k ih =>
    obtain ⟨C,cp,ih⟩ := ih
    let L := ‖p+k‖+‖(k:ℂ)‖
    let A := (p+k)*(p+k-1)/2
    let B := (k:ℂ)*(p+k)
    let D := (k:ℂ)*(k-1)/2
    let Q := ‖A‖+‖B‖+‖D‖
    have lp : 0 ≤ L := by dsimp [L]; positivity
    have qp : 0 ≤ Q := by dsimp [Q]; positivity
    refine ⟨4*C+L+3*Q,by positivity,?_⟩
    intro a b s ha hb s1
    have sp : 0 ≤ s := (norm_nonneg a).trans ha
    have ab : ‖a*b‖ ≤ s^2 := by rw [norm_mul,pow_two]; gcongr
    have s2 : s^2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left s1 sp]
    have lin : ‖linear p k a b‖ ≤ L*s := by
      unfold linear L; apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul,add_mul]; gcongr
    have quad : ‖second p k a b‖ ≤ Q*s^2 := by
      change ‖A*a^2+B*a*b+D*b^2‖ ≤ Q*s^2
      have h₁ := norm_add_le (A*a^2+B*a*b) (D*b^2)
      have h₂ := norm_add_le (A*a^2) (B*a*b)
      rw [mul_assoc B] at h₁ h₂
      simp only [norm_mul,norm_pow] at h₁ h₂ ab
      have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha 2) (norm_nonneg A)
      have v := mul_le_mul_of_nonneg_left ab (norm_nonneg B)
      have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb 2) (norm_nonneg D)
      rw [mul_assoc B]
      dsimp [Q]; linarith only [h₁,h₂,u,v,w]
    have hsum : ‖a+b+a*b‖ ≤ 3*s := by linarith only [norm_add_le (a+b) (a*b),norm_add_le a b,ha,hb,ab,s2]
    have hfac : ‖(1+a)*(1+b)‖ ≤ 4 := by
      rw [norm_mul]
      have x : ‖1+a‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
      have y : ‖1+b‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul x y (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have algebra : product p (k+1) a b-jet p (k+1) a b =
        (product p k a b-jet p k a b)*((1+a)*(1+b))+(linear p k a b*(a*b)+second p k a b*(a+b+a*b)) := by
      rw [←step,product,product,pow_succ]; ring
    rw [algebra]
    apply (norm_add_le ..).trans
    have h := norm_add_le (linear p k a b*(a*b)) (second p k a b*(a+b+a*b))
    simp only [norm_mul] at h ⊢
    have P := mul_le_mul (ih a b ha hb s1) hfac (norm_nonneg _) (by positivity)
    have J := mul_le_mul lin ab (norm_nonneg _) (by positivity)
    have F := mul_le_mul quad hsum (norm_nonneg _) (by positivity)
    simp only [norm_mul] at P J
    linarith only [h,P,J,F]
end LatticeRadialPolynomial
end

section
namespace LatticeRadialJetAverage
open Real Complex LatticeRadialJet LatticeDiscreteProfile LatticeHarmonicProfile
open scoped ComplexConjugate

lemma moments : average id=0 ∧ average (fun v => v^2)=0 ∧ average (fun v => v*conj v)=1/2 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [average,up,down,leftStep,point,Complex.mul_re,Complex.mul_im,pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im] <;>
    ring_nf <;> simp only [s] <;> ring

lemma mean (p : ℂ) (k : ℕ) (z : ℂ) :
    average (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z))) =
      1+((k:ℂ)*(p+k)/(z*conj z))/2 := by
  have u := moments.1
  have v := moments.2.1
  have w := moments.2.2
  have cu := congrArg (conj : ℂ → ℂ) u
  have cv := congrArg (conj : ℂ → ℂ) v
  simp only [average,id_eq,map_add,map_div₀,map_ofNat,map_pow,map_zero] at u v w cu cv
  simp only [average,LatticeRadialPolynomial.jet,LatticeRadialPolynomial.linear,LatticeRadialPolynomial.second,
    map_mul,map_inv₀,div_eq_mul_inv,mul_inv_rev] at *
  linear_combination ((p+k)*z⁻¹)*u + ((k:ℂ)*(conj z)⁻¹)*cu +
    ((p+k)*(p+k-1)/2*(z⁻¹)^2)*v + ((k:ℂ)*(k-1)/2*((conj z)⁻¹)^2)*cv +
    ((k:ℂ)*(p+k)*z⁻¹*(conj z)⁻¹)*w

lemma relative_quadratic (z v : ℂ) (hz : z ≠ 0) :
    quadratic z v = z^(order:ℂ)*(1+(order:ℂ)*(v/z)+(order:ℂ)*((order:ℂ)-1)/2*(v/z)^2) := by
  have b := LatticeRadialJet.product hz
  have c : z^2*jet 2 z=(order:ℂ)*((order:ℂ)-1)*z^(order:ℂ) := by
    have eq := Complex.cpow_add ((order:ℂ)-2) 2 hz
    rw [sub_add_cancel,Complex.cpow_ofNat] at eq
    simp only [jet,falling,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [eq]; ring
  simp only [quadratic,show jet 0 z=z^(order:ℂ) by simp [jet,falling]]
  field_simp
  linear_combination 2*z*v*b + v^2*c

lemma rescale (k : ℕ) (z v : ℂ) (hz : z ≠ 0) :
    (Complex.normSq (z+v):ℂ)^k*quadratic z v =
    ((Complex.normSq z:ℂ)^k*z^(order:ℂ))*LatticeRadialPolynomial.product (order:ℂ) k (v/z) (conj (v/z)) := by
  have split : z+v=z*(1+v/z) := by field_simp
  have q : (Complex.normSq (z+v):ℂ)=(Complex.normSq z:ℂ)*((1+v/z)*(1+conj (v/z))) := by
    conv_lhs => rw [split,Complex.normSq_mul,Complex.ofReal_mul]
    rw [←Complex.mul_conj (1+v/z)]; simp
  rw [relative_quadratic z v hz,q,mul_pow,LatticeRadialPolynomial.product]; ring
end LatticeRadialJetAverage
end

section
namespace LatticeRadialArbitraryError
open Real Complex LatticeHarmonicProfile
open scoped ComplexConjugate
noncomputable def value (k : ℕ) (z : ℂ) := (Complex.normSq z:ℂ)^k*z^(order:ℂ)
noncomputable def approx (k : ℕ) (z v : ℂ) :=
  value k z*LatticeRadialPolynomial.jet (order:ℂ) k (v/z) (conj (v/z))

theorem error (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z v : ℂ), 1 ≤ ‖z‖ → ‖z‖ ≤ 2*z.re → ‖v‖ ≤ 1 →
    ‖value (k+1) (z+v)-approx (k+1) z v‖ ≤ C*‖z‖^(2*k+3) := by
  obtain ⟨D,dp,hD⟩ := LatticeRadialPolynomial.error (order:ℂ) (k+1)
  let A := smallConstant+largeConstant
  have sm : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have bg : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have ap : 0 ≤ A := add_nonneg sm bg
  refine ⟨(2:ℝ)^(2*(k+1))*A+D,by positivity,?_⟩
  intro z v one cone v1
  let r := ‖z‖
  have rp : 0 < r := zero_lt_one.trans_le one
  have nz : z ≠ 0 := norm_pos_iff.mp rp
  have scale : ‖v/z‖ ≤ 1/r := by rw [norm_div]; exact div_le_div_of_nonneg_right v1 rp.le
  have inv : 1/r ≤ 1 := (div_le_one rp).mpr one
  have small := hD (v/z) (conj (v/z)) scale (by simpa using scale) inv
  have growth : ‖z‖^order ≤ r^4 := by simpa using Real.rpow_le_rpow_of_exponent_le one order_bounds.2.le
  have ratio : r^(order-3) ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_le one (show order-3 ≤ 1 by linarith [order_bounds.2])
  have h := all_jumps z v cone rp
  have vr : ‖v‖^order ≤ 1 := Real.rpow_le_one (norm_nonneg _) v1 order_pos.le
  have u : ‖(z+v)^(order:ℂ)-quadratic z v‖ ≤ A*r := by
    have s := mul_le_mul (mul_le_mul_of_nonneg_left ratio sm) (pow_le_one₀ (norm_nonneg v) v1 (n:=3)) (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_left vr bg
    dsimp [A]; linarith only [s,b,h,le_mul_of_one_le_right bg one]
  have rad : ‖z+v‖ ≤ 2*r := (norm_add_le ..).trans (by linarith only [v1,one,show r=‖z‖ from rfl])
  let c := (Complex.normSq (z+v):ℂ)^(k+1)
  have cn : ‖c‖ ≤ ((2:ℝ)*r)^(2*(k+1)) := by
    dsimp [c]; rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) rad _
  have main : ‖value (k+1) z‖ ≤ r^(2*(k+1))*r^4 := by
    dsimp [value]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,
      ←pow_mul,Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_left growth (by positivity)
  have eq : value (k+1) (z+v)-approx (k+1) z v =
      c*((z+v)^(order:ℂ)-quadratic z v)+value (k+1) z*
        (LatticeRadialPolynomial.product (order:ℂ) (k+1) (v/z) (conj (v/z))-
          LatticeRadialPolynomial.jet (order:ℂ) (k+1) (v/z) (conj (v/z))) := by
    have f := LatticeRadialJetAverage.rescale (k+1) z v nz
    change c*quadratic z v=value (k+1) z*_ at f
    unfold approx; change c*_ - _ = _
    rw [mul_sub,mul_sub,←f]; ring
  rw [eq]; apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul cn u (norm_nonneg _) (by positivity)) (mul_le_mul main small (norm_nonneg _) (by positivity))).trans_eq
  rw [mul_pow,show 2*(k+1)=2*k+2 by omega,pow_add,pow_add]
  field_simp
  ring
end LatticeRadialArbitraryError
end

section
namespace LatticeRadialRecursion
open Real Complex LatticeDiscreteProfile LatticeWalkGreen LatticeHarmonicProfile LatticeRadialArbitraryError LatticeRadialJet
open scoped ComplexConjugate
noncomputable def radial (k : ℕ) (x : Site) := (value k (z x)).im
noncomputable def factor (k : ℕ) : ℝ := (k+1:ℝ)*(order+(k+1:ℝ))/2

lemma mean (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    average (approx (k+1) z) = value (k+1) z+(factor k:ℂ)*value k z := by
  have linear (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  unfold approx; rw [linear,LatticeRadialJetAverage.mean,Complex.mul_conj]
  have nz : (Complex.normSq z:ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
  dsimp only [value,factor]; push_cast; rw [pow_succ]; field_simp

lemma radial_step (k : ℕ) (x : Site) : T (radial k) x = (average (fun v => value k (z x+v))).im := by
  have add (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
    apply Complex.ext <;> simp [point] <;> ring
  have repr (w : ℂ) : (value k w).im=Complex.normSq w^k*profile w := by
    simp [value,←Complex.ofReal_pow,Complex.mul_im,profile]
  let F (w : ℂ) := (value k w).im
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [F,repr,(wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [F,repr,(wall_values ha).1]
  obtain ⟨i,j⟩ := x
  simp only [average,Complex.add_im,Complex.div_ofNat_im]
  change T (fun y => F (z y)) (i,j)=F (z (i,j)+up)/4+F (z (i,j)+down)/4+F (z (i,j)+leftStep)/2
  dsimp only [T,z,up,down,leftStep,Prod.fst,Prod.snd]; rw [add,add,add]
  cases i <;> cases j <;> simp [Nat.cast_add,add_assoc,add_comm,add_left_comm] <;> ring_nf <;>
    simp (disch := positivity) [left,right]

lemma units : ‖up‖ ≤ 1 ∧ ‖down‖ ≤ 1 ∧ ‖leftStep‖ ≤ 1 := by
  have unit {v : ℂ} (h : Complex.normSq v ≤ 1) : ‖v‖ ≤ 1 := by rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg v]
  refine ⟨unit ?_,unit ?_,unit ?_⟩ <;> simp [up,down,leftStep,point,Complex.normSq_apply] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem drift (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
    |T (radial (k+1)) x-radial (k+1) x-factor k*radial k x| ≤ C*(LatticeRadialDrift.size x)^(2*k+3) := by
  obtain ⟨C,cp,err⟩ := error k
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
  let e (v : ℂ) := (value (k+1) (Z+v)-approx (k+1) Z v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖Z‖^(2*k+3) := (Complex.abs_im_le_norm _).trans (err Z v one cone hv)
  have defeq : T (radial (k+1)) x - radial (k+1) x - factor k*radial k x = e up/4+e down/4+e leftStep/2 := by
    have μ := congrArg Complex.im (mean k Z (norm_pos_iff.mp (zero_lt_one.trans_le one)))
    simp only [average,Complex.add_im,Complex.div_ofNat_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at μ
    rw [radial_step]; simp only [radial,average,Complex.add_im,Complex.div_ofNat_im,e,Complex.sub_im]
    dsimp only [Z] at μ ⊢; linarith only [μ]
  rw [defeq]
  have a := abs_add_le (e up/4+e down/4) (e leftStep/2)
  have d := abs_add_le (e up/4) (e down/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Z) hi (2*k+3)) cp)
  linarith only [a,d,b up units.1,b down units.2.1,b leftStep units.2.2]
end LatticeRadialRecursion
end

section
namespace LatticeAllRadialMoments
open Real Filter LatticeWalkGreen LatticeDiscreteProfile LatticeHarmonicProfile LatticeHarmonicLift
open LatticeFixedSiteMoments LatticeRadialRecursion
open scoped Topology

lemma negligible (k : ℕ) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ q, |f q| ≤ C*(LatticeRadialDrift.size q)^(2*k+3)) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => iter n f x/(n:ℝ)^k) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good false
  let m := 2*k+3
  have bound (y) : |lift f y| ≤ C*LatticeFifthMoment.moment m y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFifthMoment.moment,LatticeRadialDrift.size,LatticeGaussian.level,m] using bd (a,b)
    · simp [lift,gy,LatticeFifthMoment.moment]
  have ab (n : ℕ) : |iter n f (i,j)| ≤ C*P (LatticeFifthMoment.moment m) n X := by
    have a (y) : (-C)*LatticeFifthMoment.moment m y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good false a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good false (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,lifted_iter] at lo hi
    have eq : lift (iter n f) X=iter n f (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeMomentHierarchy.below false X (by simp [X,LatticeTiltBarrier.good]) k).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) k),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)

noncomputable def coefficient : ℕ → ℝ
  | 0 => 1
  | k+1 => (order+(k+1:ℝ))/2*coefficient k

lemma continuum_weight {H : LatticeWalkGreen.Field} (h : ∀ x,Tendsto (fun n => iter n u x) atTop (𝓝 (H x)))
    (x : LatticeWalkGreen.Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (radial k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
  induction k with
  | zero =>
    have eq : radial 0 = u := by funext y; simp [radial,LatticeRadialArbitraryError.value,u,profile]
    simpa [eq,coefficient] using h x
  | succ k ih =>
    let e (y : LatticeWalkGreen.Site) := T (radial (k+1)) y-radial (k+1) y-factor k*radial k y
    obtain ⟨C,_,bd⟩ := drift k
    have small := negligible k (f:=e) bd x
    have eq : T (radial (k+1)) = fun y => (radial (k+1) y+factor k*radial k y)+e y := by funext y; dsimp [e]; ring
    let f (n : ℕ) := iter n (radial (k+1)) x
    have d : Tendsto (fun n : ℕ => (f (n+1)-f n)/(n:ℝ)^k) atTop (𝓝 (factor k*(coefficient k*H x))) := by
      have l := (ih.const_mul (factor k)).add small
      simp only [add_zero] at l
      apply l.congr; intro n
      dsimp only [f]
      rw [←congrFun (iterate_step n (radial (k+1))) x,eq,iter_add,iter_add,iter_smul]
      ring
    have mean := LatticeMomentSummation.integrate d
    convert mean using 2
    dsimp only [coefficient,factor]; field_simp [show (k:ℝ)+1 ≠ 0 by positivity]

noncomputable def weighted (H : LatticeWalkGreen.Field) (k : ℕ) (x : LatticeWalkGreen.Site) :=
  Complex.normSq (z x)^k*H x

/-- Every radial moment of the rescaled fixed-site Doob endpoint has an exact limit. -/
theorem all_moments {H : LatticeWalkGreen.Field} (pos : ∀ x,0 < H x) (normal : LatticeCanonicalHarmonics.normalized false H)
    (x : LatticeWalkGreen.Site) (k : ℕ) :
    Tendsto (fun n : ℕ => iter n (weighted H k) x/(n:ℝ)^k/H x) atTop (𝓝 (coefficient k)) := by
  obtain ⟨G,_,nG,lim,_⟩ := entrance
  obtain ⟨U,_,unique⟩ := LatticeCanonicalHarmonics.unique false
  have eq := (unique G nG).trans (unique H normal).symm
  subst G
  obtain ⟨_,D,dp,bd⟩ := normal
  let e (q : LatticeWalkGreen.Site) := weighted H k q-radial k q
  have err (q : LatticeWalkGreen.Site) : |e q| ≤ 12*D*(LatticeRadialDrift.size q)^(2*k+3) := by
    obtain ⟨i,j⟩ := q
    let Z := z (i,j)
    let s := LatticeRadialDrift.size (i,j)
    have b := (bd (i,j)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound false i j) dp)
    change |H (i,j)-u (i,j)| ≤ D*(12*s^3) at b
    have sm : ‖Z‖ ≤ s := by
      have v := point_margin (show (0:ℝ) ≤ i+1 by positivity) (show (0:ℝ) ≤ j+1 by positivity)
      change ‖Z‖ ≤ 2 * ((((i:ℝ)+1) + ((j:ℝ)+1)) / 2) at v
      dsimp [s,LatticeRadialDrift.size]; linarith only [v]
    have repr : radial k (i,j)=Complex.normSq Z^k*u (i,j) := by
      simp [radial,LatticeRadialArbitraryError.value,←Complex.ofReal_pow,Complex.mul_im,Z,u,profile]
    change |Complex.normSq Z^k*H (i,j)-radial k (i,j)| ≤ 12*D*s^(2*k+3)
    rw [repr,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),Complex.normSq_eq_norm_sq,←pow_mul,pow_add]
    have ub := mul_le_mul (pow_le_pow_left₀ (norm_nonneg Z) sm (2*k)) b (abs_nonneg _) (pow_nonneg ((norm_nonneg Z).trans sm) _)
    linarith only [ub]
  have l := (negligible k err x).add (continuum_weight lim x k)
  simp only [zero_add] at l
  have tot : Tendsto (fun n : ℕ => iter n (weighted H k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
    apply l.congr; intro n
    have a : weighted H k=fun y => e y+radial k y := by funext y; dsimp [e]; ring
    rw [a,iter_add,add_div]
  simpa only [mul_div_cancel_right₀ _ (pos x).ne'] using tot.div_const (H x)
end LatticeAllRadialMoments
end

section
namespace LatticeGammaRadialMoments
open Real Filter MeasureTheory ProbabilityTheory LatticeHarmonicProfile LatticeAllRadialMoments
open scoped Topology ENNReal

lemma density_formula (a : ℝ) (ap : 0 < a) (g : ℝ → ℝ) :
    (∫ x,g x ∂gammaMeasure a 2) = ∫ x,gammaPDFReal a 2 x*g x := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul (f_meas:=(measurable_gammaPDFReal a 2).ennreal_ofReal)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top)) g]
  have nn (x : ℝ) := gammaPDFReal_nonneg ap (show (0:ℝ) < 2 by norm_num) x
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]

lemma raise (a x : ℝ) (ap : 1 < a) :
    gammaPDFReal a 2 x*x = a/2*gammaPDFReal (a+1) 2 x := by
  have hp : 0 < a := zero_lt_one.trans ap
  by_cases xp : 0 < x
  · have pow : x^(a-1)*x=x^a := by rw [←Real.rpow_add_one xp.ne',sub_add_cancel]
    simp only [gammaPDFReal,if_pos xp.le,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_one,Real.Gamma_add_one hp.ne',add_sub_cancel_right]
    rw [←pow]
    field_simp [hp.ne',(Real.Gamma_pos_of_pos hp).ne']
  · rcases (le_of_not_gt xp).eq_or_lt with eq|neg
    · subst x; simp [gammaPDFReal,Real.zero_rpow hp.ne']
    · simp [gammaPDFReal,not_le.mpr neg]

theorem moments (k : ℕ) : (∫ s : ℝ, s^k ∂gammaMeasure (order+1) 2) = coefficient k := by
  let a := order+1
  have ap : 0 < a := by dsimp [a]; positivity [order_pos]
  have poly (k : ℕ) (x : ℝ) : gammaPDFReal a 2 x*x^k=coefficient k*gammaPDFReal (a+k) 2 x := by
    induction k with
    | zero => simp [coefficient]
    | succ k ih =>
      rw [pow_succ,←mul_assoc,ih,mul_assoc,raise (a+k) x (by dsimp [a]; linarith [order_pos,Nat.cast_nonneg k (α:=ℝ)]),coefficient]
      rw [show a+(k:ℝ)=order+(k+1:ℝ) by dsimp [a]; ring]
      push_cast; dsimp [a]; ring_nf
  have density_one (b : ℝ) (bp : 0 < b) : (∫ x : ℝ,gammaPDFReal b 2 x)=1 := by
    letI : IsProbabilityMeasure (gammaMeasure b 2) := isProbabilityMeasure_gammaMeasure bp (by norm_num)
    have e := density_formula b bp (fun _ => 1)
    simpa using e.symm
  change (∫ s : ℝ,s^k ∂gammaMeasure a 2) = _
  rw [density_formula a ap]; simp_rw [poly]
  rw [integral_const_mul,density_one _ (by positivity),mul_one]

theorem convergence {H : LatticeWalkGreen.Field} (pos : ∀ x,0 < H x)
    (normal : LatticeCanonicalHarmonics.normalized false H) (x : LatticeWalkGreen.Site) (k : ℕ) :
    Tendsto (fun n : ℕ => LatticeWalkGreen.iter n (weighted H k) x/(n:ℝ)^k/H x) atTop
      (𝓝 (∫ s : ℝ,s^k ∂gammaMeasure (order+1) 2)) := by
  rw [moments]; exact all_moments pos normal x k
end LatticeGammaRadialMoments
end

#print axioms LatticeMomentHierarchy.below

#print axioms LatticeMomentSummation.integrate

#print axioms LatticeRadialRecursion.drift

#print axioms LatticeAllRadialMoments.all_moments

#print axioms LatticeGammaRadialMoments.convergence
