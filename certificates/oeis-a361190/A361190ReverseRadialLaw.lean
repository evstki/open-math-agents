import A361190AngularLaw

section
namespace LatticeReverseOccupation
open Filter Finset LatticeDualBarrier LatticeDualGreen LatticeWalkGreen
open scoped Topology
lemma powmono (n : ℕ) : Monotone (op^n) := by
  induction n with
  | zero => intro f g h; simpa using h
  | succ n ih => rw [pow_succ']; exact monotone_op.comp ih
lemma finite (n : ℕ) (x : Site) :
    (∑ k ∈ range n, (op^k) Wdual x)+(op^n) Vdual x ≤ Vdual x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := powmono n (show Wdual+op Vdual ≤ Vdual from loss) x
    rw [map_add,Pi.add_apply] at b
    rw [sum_range_succ,pow_succ]
    change _ + (op^n) (op Vdual) x ≤ _
    linarith
theorem green (x : Site) : Summable (fun n : ℕ => (op^n) Wdual x) ∧
    ∀ n, (∑ k ∈ range n, (op^k) Wdual x) ≤ Vdual x := by
  have pos (n : ℕ) {f : LatticeWalkGreen.Field} (hn : 0 ≤ f) : 0 ≤ (op^n) f := by simpa using powmono n hn
  have bound (n : ℕ) := (le_add_of_nonneg_right (show 0 ≤ (op^n) Vdual x from pos n barrier_nn x)).trans (finite n x)
  exact ⟨summable_of_sum_range_le (fun n => pos n (fun y => zero_le_one.trans (cost_one y)) x) bound,bound⟩
end LatticeReverseOccupation
end

section
namespace LatticeReverseLift
open LatticeWalkGreen LatticeDualGreen LatticeHarmonicLift LatticeDualBarrier
theorem lift_power (f : LatticeWalkGreen.Field) (n : ℕ) :
    LatticeStripStop.power LatticeTiltBarrier.good true (lift f) n=lift ((op^n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x; rw [pow_succ']
    change (if LatticeTiltBarrier.good x then LatticeTiltBarrier.free true _ x else 0)=_
    rw [ih]
    change LatticeTiltBarrier.Q true (lift ((op^n) f)) x=lift (op ((op^n) f)) x
    by_cases hx : LatticeTiltBarrier.good x
    · obtain ⟨i,j⟩ := x; obtain ⟨a,b⟩ := hx
      lift i to ℕ using a; lift j to ℕ using b
      rw [LatticeCanonicalHarmonics.step]; simp [lift,LatticeTiltBarrier.good,LatticeCanonicalHarmonics.operator,op]
    · simp [LatticeTiltBarrier.Q,lift,hx]
lemma cost_bound (y : Site) : Wdual y ≤ 5*(LatticeRadialDrift.size y)^2 := by
  let a := (y.1:ℝ)+1
  let b := (y.2:ℝ)+2
  let s := LatticeRadialDrift.size y
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have sp : 1 ≤ s := by dsimp [s,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg (α:=ℝ) y.1,Nat.cast_nonneg (α:=ℝ) y.2]
  have a1 : a ≤ s := by dsimp [s,a,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg y.2 (α:=ℝ)]
  have b1 : b ≤ s := by dsimp [s,b,LatticeRadialDrift.size]; linarith [Nat.cast_nonneg y.1 (α:=ℝ)]
  have t := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=y.2+2)) (show 0 ≤ a^2/2+3*a/2+5/4 by positivity)
  change a+b/2-1+(1/2:ℝ)^(y.2+2)*(a^2/2+3*a/2+5/4) ≤ 5*s^2
  nlinarith [pow_le_pow_left₀ an a1 2,mul_le_mul_of_nonneg_left sp (zero_le_one.trans sp)]
end LatticeReverseLift
end

section
namespace LatticeOccupationSummation
open Filter Finset Real
open scoped Topology
/-- A summable occupation cost can absorb a factor below the target power of time. -/
theorem negligible {u v e : ℕ → ℝ} {A B α β : ℝ} (ap : 0 ≤ A) (an : 0 ≤ α) (gap : α < β)
    (b1 : 1 ≤ β) (vn : ∀ k,0 ≤ v k) (mass : ∀ n,(∑ k ∈ range n,v k) ≤ B)
    (small : Tendsto e atTop (𝓝 0))
    (bd : ∀ᶠ n : ℕ in atTop, |u n| ≤ A*(n:ℝ)^α*v n+e n) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,u k)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp bd
  let w (k : ℕ) := if N ≤ k then |e k| else |u k|
  have wl : Tendsto w atTop (𝓝 0) := by
    apply (show Tendsto (fun n => |e n|) atTop (𝓝 0) by simpa using small.abs).congr'
    filter_upwards [eventually_ge_atTop N] with k hk; simp [w,hk]
  have ub (n : ℕ) : |∑ k ∈ range n,u k| ≤ A*(n:ℝ)^α*B+∑ k ∈ range n,w k := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have step (k : ℕ) (hk : k ∈ range n) : |u k| ≤ (A*(n:ℝ)^α)*v k+w k := by
      have np : 0 ≤ A*(n:ℝ)^α*v k := mul_nonneg (by positivity) (vn _)
      by_cases nk : N ≤ k
      · have inc := Real.rpow_le_rpow (Nat.cast_nonneg k) (show (k:ℝ) ≤ n by exact_mod_cast (mem_range.mp hk).le) an
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inc ap) (vn k)
        dsimp only [w]; rw [if_pos nk]; linarith only [hN k nk,h,le_abs_self (e k)]
      · simp [w,nk,np]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass n) (by positivity : 0 ≤ A*(n:ℝ)^α)) le_rfl
  have l₁ : Tendsto (fun n : ℕ => A*B*(n:ℝ)^(-(β-α))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp tendsto_natCast_atTop_atTop).const_mul (A*B)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) _ (by simpa only [zero_add] using l₁.add wl.cesaro)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le n1
  have pp := Real.rpow_pos_of_pos np β
  have h : A*(n:ℝ)^α*B/(n:ℝ)^β=A*B*(n:ℝ)^(-(β-α)) := by
    rw [neg_sub,Real.rpow_sub np]; ring
  have cmp : (n:ℝ) ≤ (n:ℝ)^β := by simpa using Real.rpow_le_rpow_of_exponent_le n1 b1
  have wn (k : ℕ) : 0 ≤ w k := by dsimp [w]; split <;> exact abs_nonneg _
  have t := div_le_div_of_nonneg_right (ub n) pp.le
  rw [add_div,h] at t
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pp]
  apply t.trans; apply add_le_add le_rfl
  simpa only [div_eq_inv_mul] using div_le_div_of_nonneg_left (Finset.sum_nonneg (s:=range n) (fun k _ => wn k)) np cmp
end LatticeOccupationSummation
end

section
namespace LatticeReverseBoundarySum
open Real Filter Finset LatticeDualGreen LatticeDualBarrier LatticeHarmonicLift LatticeReverseLift
open LatticeTiltBarrier LatticeStripStop LatticeStripTail LatticeGaussian LatticeRadialTail
open LatticePolynomialTails LatticeFifthMoment
open scoped Topology
lemma positive (f : LatticeWalkGreen.Field) (h : 0 ≤ f) (n : ℕ) : 0 ≤ (op^n) f := by
  simpa using LatticeReverseOccupation.powmono n h
lemma abs_op {f g : LatticeWalkGreen.Field} (h : ∀ y, |f y| ≤ g y) (n : ℕ) (x : LatticeWalkGreen.Site) :
    |(op^n) f x| ≤ (op^n) g x := by
  have h₁ : -g ≤ f := fun y => (abs_le.mp (h y)).1
  have lo := LatticeReverseOccupation.powmono n h₁ x
  rw [map_neg,Pi.neg_apply] at lo
  exact abs_le.mpr ⟨lo,LatticeReverseOccupation.powmono n (fun y => (abs_le.mp (h y)).2) x⟩
theorem weighted {f : LatticeWalkGreen.Field} {q β C : ℝ} (qn : 0 ≤ q) (b1 : 1 ≤ β) (gap : q/2 < β) (cp : 0 ≤ C)
    (bd : ∀ y, |f y| ≤ C*Wdual y*LatticeRadialDrift.size y^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,(op^k) f x)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  have gx : good X := by simp [X,good]
  obtain ⟨m,hm⟩ := exists_nat_ge (2+q)
  let e := (β-q/2)/(2*(q+1))
  have ep : 0 < e := div_pos (sub_pos.mpr gap) (by linarith)
  let α := (1/2+e)*q
  have an : 0 ≤ α := by dsimp [α]; positivity
  have ag : α < β := by
    have eq : e*(2*(q+1))=β-q/2 := div_mul_cancel₀ _ (by linarith)
    dsimp [α]; nlinarith
  let A := (((m:ℝ)+2)*8)^q
  let J := 5*C*((1+level X)^m*Real.exp (level X))
  have ap : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨_,mass⟩ := LatticeReverseOccupation.green (i,j)
  apply LatticeOccupationSummation.negligible (A:=C*A) (α:=α) (e:=fun n : ℕ => J/n)
    (mul_nonneg cp ap) an ag b1 (fun k => positive Wdual (fun y => zero_le_one.trans (cost_one y)) k _) mass
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [LatticeSurvivalLower.log_ready,LatticeRadialTail.cutoff_le ep,eventually_ge_atTop 4] with n logn cn hn
  let R := LatticePolynomialTails.radius m n
  have rp : 0 ≤ R := by dsimp [R,LatticePolynomialTails.radius,cutoff]; positivity
  have np : 0 < (n:ℝ) := by positivity
  have npow : 0 ≤ (n:ℝ)^α := Real.rpow_nonneg np.le _
  have rad : R ≤ ((m:ℝ)+2)*8*(n:ℝ)^(1/2+e) := by
    dsimp only [R,LatticePolynomialTails.radius]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cn (by positivity)
  have scale : R^q ≤ A*(n:ℝ)^α := by
    apply (Real.rpow_le_rpow rp rad qn).trans_eq
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul np.le]
  let K := C*A*(n:ℝ)^α
  have kn : 0 ≤ K := by dsimp [K]; positivity
  let outer := beyond R (moment m)
  have pt (y : LatticeTiltBarrier.Site) :
      |lift f y| ≤ K*lift Wdual y+5*C*outer y := by
    by_cases gy : good y
    · obtain ⟨a,b⟩ := y; obtain ⟨ha,hb⟩ := gy; lift a to ℕ using ha; lift b to ℕ using hb
      let Y : LatticeTiltBarrier.Site := ((a:ℤ),(b:ℤ))
      let s := LatticeRadialDrift.size (a,b)
      have ge : good Y := by simp [Y,good]
      have leq : level Y=s := by dsimp [Y,s,level,LatticeRadialDrift.size]; push_cast; ring
      have s1 : (1:ℝ) ≤ s := leq ▸ LatticeHarmonicLift.size_pos ge
      have sn := zero_le_one.trans s1
      have wn := zero_le_one.trans (cost_one (a,b))
      have z := bd (a,b)
      change |lift f Y| ≤ K*lift Wdual Y + 5*C*beyond R (moment m) Y
      have lf (g : LatticeWalkGreen.Field) : lift g Y = g (a,b) := by simp [lift,Y,good]
      rw [lf,lf]; by_cases low : s ≤ R
      · have pow := (Real.rpow_le_rpow sn low qn).trans scale
        have u := mul_le_mul_of_nonneg_left pow (mul_nonneg cp wn)
        simp [beyond,ge,leq,not_lt.mpr low]
        dsimp only [K]; change |f (a,b)| ≤ C*Wdual (a,b)*s^q at z; linarith only [z,u]
      · have upper := (cost_bound (a,b))
        have eq : s^2*s^q=s^(2+q) := by rw [Real.rpow_add (zero_lt_one.trans_le s1),Real.rpow_ofNat]
        have dom := Real.rpow_le_rpow_of_exponent_le s1 hm
        rw [Real.rpow_natCast] at dom
        have u := mul_le_mul_of_nonneg_right upper (Real.rpow_nonneg sn q)
        change Wdual (a,b)*s^q ≤ 5*s^2*s^q at u
        rw [mul_assoc,eq] at u
        have cv := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left dom (by norm_num))) cp
        simp only [beyond,ge,leq,lt_of_not_ge low,and_self,if_true,moment]
        change |f (a,b)| ≤ C*Wdual (a,b)*s^q at z
        linarith only [cv,z,mul_nonneg kn wn]
    · simp [lift,gy,outer,beyond]
  let g : LatticeTiltBarrier.Site → ℝ := fun y => K*lift Wdual y+5*C*outer y
  have lo := power_mono good true (f:=fun y => (-1)*g y) (g:=lift f) (fun y => by simpa only [neg_one_mul] using (abs_le.mp (pt y)).1) n X
  have hi := power_mono good true (g:=g) (fun y => (abs_le.mp (pt y)).2) n X
  have f_eq (v : LatticeWalkGreen.Field) : power good true (lift v) n X = (op^n) v (i,j) := by
    rw [lift_power]; simp [lift,X,good]
  rw [power_scale,neg_one_mul,f_eq] at lo
  rw [f_eq] at hi
  have g_eq : power good true g n X=K*((op^n) Wdual (i,j))+5*C*power good true outer n X := by
    dsimp only [g]; rw [power_add,power_scale,power_scale,f_eq]
  rw [g_eq] at lo hi
  have t := mul_le_mul_of_nonneg_left (far true X gx m n (by omega) logn) (show 0 ≤ 5*C by positivity)
  apply (abs_le.mpr ⟨lo,hi⟩).trans; dsimp only [K,J,outer,R] at *; rw [← mul_div_assoc] at t; exact add_le_add_right t _
end LatticeReverseBoundarySum
end

section
namespace LatticeReverseJumps
open Real Complex LatticeDiscreteProfile LatticeDualCoordinates LatticeHarmonicProfile
open scoped ComplexConjugate
noncomputable def avg (s : ℝ) (f : ℂ → ℂ) : ℂ := f (-up)/4+f (revDown s)/4+f (revLeft s)/2
noncomputable def traceError (s : ℝ) : ℂ :=
  (s:ℂ)*((leftStep-down+conj (leftStep-down))/16+3*s/128)

theorem trace (s : ℝ) : avg s (fun v => v*conj v)=1/2+traceError s := by
  have h := LatticeRadialJetAverage.moments.2.2
  dsimp only [LatticeRadialJet.average] at h
  simp only [avg,revDown,revLeft,traceError,map_neg,map_add,map_sub,map_div₀,map_ofNat,conj_ofReal]
  linear_combination h

theorem trace_bound (j : ℕ) :
    ‖traceError (parityTerm j)‖ ≤ (1/2:ℝ)^j*(‖leftStep-down+conj (leftStep-down)‖/16+3/128) := by
  unfold traceError; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,parity_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le ..).trans
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  linarith only [parity_le j]

theorem units (j : ℕ) : ‖-up‖ ≤ 1 ∧ ‖revDown (parityTerm j)‖ ≤ 1 ∧ ‖revLeft (parityTerm j)‖ ≤ 1 := by
  let s := parityTerm j
  have hi : s ≤ 1 := (abs_le.mp (parity_le j)).2
  have lo : -(1/2:ℝ) ≤ s := by
    cases j with
    | zero => norm_num [s,parityTerm]
    | succ n =>
      have v := (abs_le.mp (parity_le n)).2
      change -(1/2:ℝ) ≤ (-1/2:ℝ)^(n+1)
      rw [pow_succ]; change -(1/2:ℝ) ≤ parityTerm n*(-1/2); linarith
  have sq (v : ℂ) (b : Complex.normSq v ≤ 1) : ‖v‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at b; nlinarith [norm_nonneg v]
  refine ⟨by simpa using LatticeRadialRecursion.units.1,sq _ ?_,sq _ ?_⟩
  · change Complex.normSq (revDown s) ≤ 1
    have h : (-1/2+s/4)^2 ≤ (5/8:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ 5/8+(-1/2+s/4) by linarith) (show 0 ≤ 5/8-(-1/2+s/4) by linarith)]
    simp [revDown,down,point,Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  · change Complex.normSq (revLeft s) ≤ 1
    simp [revLeft,leftStep,point,Complex.normSq_apply]
    nlinarith [mul_nonneg (show 0 ≤ 1-(1/2-s/8) by linarith) (show 0 ≤ 1+(1/2-s/8) by linarith)]
end LatticeReverseJumps
end

section
namespace LatticeReverseJetMean
open Real Complex LatticeReverseJumps LatticeDualCoordinates LatticeDiscreteProfile LatticeRadialJet
open scoped ComplexConjugate
noncomputable def ca (p : ℂ) (k : ℕ) := (p+k)*(p+k-1)/2
noncomputable def cb (p : ℂ) (k : ℕ) := (k:ℂ)*(p+k)
noncomputable def cc (k : ℕ) := (k:ℂ)*(k-1)/2
noncomputable def delta (s : ℝ) (p : ℂ) (k : ℕ) (z : ℂ) :=
  ca p k*(z⁻¹)^2*second s + cc k*((conj z)⁻¹)^2*conj (second s)+
    cb p k*z⁻¹*(conj z)⁻¹*traceError s

lemma mean (s : ℝ) (p : ℂ) (k : ℕ) (z : ℂ) :
    avg s (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z))) =
    average (fun v => LatticeRadialPolynomial.jet p k (v/z) (conj (v/z)))+delta s p k z := by
  rw [LatticeRadialJetAverage.mean]
  have u := (corrected_moments s).1
  have v := (corrected_moments s).2
  have w := trace s
  have cu := congrArg (conj : ℂ → ℂ) u
  have cv := congrArg (conj : ℂ → ℂ) v
  simp only [avg,id_eq,map_add,map_div₀,map_ofNat,map_pow,map_zero] at u v w cu cv
  simp only [delta,ca,cb,cc,avg,LatticeRadialPolynomial.jet,LatticeRadialPolynomial.linear,LatticeRadialPolynomial.second,
    map_mul,map_inv₀,div_eq_mul_inv,mul_inv_rev] at *
  linear_combination ((p+k)*z⁻¹)*u + ((k:ℂ)*(conj z)⁻¹)*cu +
    ((p+k)*(p+k-1)/2*(z⁻¹)^2)*v + ((k:ℂ)*(k-1)/2*((conj z)⁻¹)^2)*cv +
    ((k:ℂ)*(p+k)*z⁻¹*(conj z)⁻¹)*w

theorem bound (p : ℂ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j z,
    ‖delta (parityTerm j) p k z‖ ≤ C*((1/2:ℝ)^j)/‖z‖^2 := by
  let D := ‖leftStep-down‖/8+3/128
  let E := ‖leftStep-down+conj (leftStep-down)‖/16+3/128
  refine ⟨‖ca p k‖*D+‖cc k‖*D+‖cb p k‖*E,by dsimp [D,E]; positivity,?_⟩
  intro j z
  let s := parityTerm j
  have v : ‖second s‖ ≤ (1/2:ℝ)^j*D := second_bound j
  have w : ‖traceError s‖ ≤ (1/2:ℝ)^j*E := trace_bound j
  have a := mul_le_mul_of_nonneg_left v (show 0 ≤ ‖ca p k‖*(‖z‖⁻¹)^2 by positivity)
  have b := mul_le_mul_of_nonneg_left v (show 0 ≤ ‖cc k‖*(‖z‖⁻¹)^2 by positivity)
  have c := mul_le_mul_of_nonneg_left w (show 0 ≤ ‖cb p k‖*‖z‖⁻¹*‖z‖⁻¹ by positivity)
  have h := (norm_add_le (ca p k*z⁻¹^2*second s+cc k*(conj z)⁻¹^2*conj (second s)) (cb p k*z⁻¹*(conj z)⁻¹*traceError s)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_mul,norm_pow,norm_inv,RCLike.norm_conj] at h
  apply h.trans
  simp only [div_eq_mul_inv,←inv_pow]
  linarith only [a,b,c]
end LatticeReverseJetMean
end

section
namespace LatticeReverseGrowth
open Real Filter Finset LatticeWalkGreen LatticeHarmonicProfile LatticeHarmonicLift LatticeDualGreen
open scoped Topology
lemma field_negligible {q β : ℝ} (qn : 0 ≤ q) (bn : 0 ≤ β) (gap : q < 2*β+order) {f : LatticeWalkGreen.Field} {C : ℝ}
    (bd : ∀ y, |f y| ≤ C*(LatticeRadialDrift.size y)^q) (x : LatticeWalkGreen.Site) :
    Tendsto (fun n : ℕ => ((op^n) f) x/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨i,j⟩ := x
  let X : LatticeTiltBarrier.Site := ((i:ℤ),(j:ℤ))
  let P := LatticeStripStop.power LatticeTiltBarrier.good true
  have bound (y) : |lift f y| ≤ C*LatticeFractionalGrowth.weight q y := by
    by_cases gy : LatticeTiltBarrier.good y
    · obtain ⟨a,b⟩ := y; obtain ⟨u,v⟩ := gy; lift a to ℕ using u; lift b to ℕ using v
      simpa [lift,LatticeTiltBarrier.good,LatticeFractionalGrowth.weight,LatticeRadialDrift.size,LatticeGaussian.level] using bd (a,b)
    · simp [lift,gy,LatticeFractionalGrowth.weight]
  have ab (n : ℕ) : |((op^n) f) (i,j)| ≤ C*P (LatticeFractionalGrowth.weight q) n X := by
    have a (y) : (-C)*LatticeFractionalGrowth.weight q y ≤ lift f y := by linarith only [(abs_le.mp (bound y)).1]
    have lo := LatticeStripTail.power_mono LatticeTiltBarrier.good true a n X
    have hi := LatticeStripTail.power_mono LatticeTiltBarrier.good true (fun y => (abs_le.mp (bound y)).2) n X
    rw [LatticeStripTail.power_scale,LatticeReverseLift.lift_power] at lo hi
    have eq : lift (((op^n) f)) X=((op^n) f) (i,j) := by simp [X,lift,LatticeTiltBarrier.good]
    rw [eq] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_mul] using lo,hi⟩
  have l := (LatticeFractionalGrowth.negligible true X (by simp [X,LatticeTiltBarrier.good]) qn bn gap).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using l)
  intro n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n (α:=ℝ)) β),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ab n) (by positivity)


theorem sum_smooth {q β : ℝ} (qn : 0 ≤ q) (b1 : 1 ≤ β) (gap : q < 2*(β-1)+order)
    {f : LatticeWalkGreen.Field} {C : ℝ} (bd : ∀ y, |f y| ≤ C*LatticeRadialDrift.size y^q) (x : Site) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n,(op^k) f x)/(n:ℝ)^β) atTop (𝓝 0) := by
  have a := field_negligible qn (sub_nonneg.mpr b1) gap bd x
  let S (n : ℕ) := ∑ k ∈ range n,(op^k) f x
  have d (n : ℕ) : S (n+1)-S n=(op^n) f x := by simp [S,Finset.sum_range_succ]
  have h := LatticeAngularSummation.sum_small (f:=S) (β:=β-1) (sub_nonneg.mpr b1) (by simpa only [d] using a)
  simpa only [sub_add_cancel] using h
end LatticeReverseGrowth
end

section
namespace LatticeReverseMixedStep
open Real Complex LatticeWalkGreen LatticeHarmonicProfile LatticeDualCoordinates LatticeDualBarrier
open LatticeMixedJet LatticeReverseJumps LatticeAngularDrift LatticeRadialJet
open LatticeDiscreteProfile (up down leftStep)
open LatticeDualGeometry (z geom)
open LatticeReverseJetMean (delta)
open scoped ComplexConjugate
noncomputable def radial (j k : ℕ) (x : Site) := (value (exponent j) k (z x)).im
noncomputable def smooth (j k : ℕ) (x : Site) :=
  (avg (parityTerm x.2) (fun v => value (exponent j) k (z x+v)-approx (exponent j) k (z x) v)).im
noncomputable def boundary (j k : ℕ) (x : Site) :=
  (value (exponent j) k (z x)*delta (parityTerm x.2) (exponent j) k (z x)).im
noncomputable def ideal (j k : ℕ) (x : Site) := (average (approx (exponent j) k (z x))).im

private theorem steps (F : ℂ → ℝ) (left : ∀ b, 0 ≤ b → F (point 0 b)=0)
    (right : ∀ a, 0 ≤ a → F (point a 0)=0) (x : Site) :
    R (fun y => F (z y)) x=F (z x-up)/4+F (z x+revDown (parityTerm x.2))/4+
      F (z x+revLeft (parityTerm x.2))/2 := by
  rcases x with ⟨i,j⟩
  have west : z (i,j)-up=point (i:ℝ) (ordinate j) := by
    apply Complex.ext <;> simp [z,up,point] <;> ring
  have south : z (i,j)+revDown (parityTerm j)=point ((i:ℝ)+2) (reverseSouth j) := by
    have e := south_diff j
    apply Complex.ext <;> simp [z,revDown,down,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  have north : z (i,j)+revLeft (parityTerm j)=point ((i:ℝ)+1) (ordinate (j+1)) := by
    have e := north_diff j
    apply Complex.ext <;> simp [z,revLeft,leftStep,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> linarith
  dsimp only [R,Prod.fst,Prod.snd]
  rw [west,south,north]
  have posj : 0 ≤ ordinate j := by linarith [ordinate_pos j,Nat.cast_nonneg (α:=ℝ) j]
  have hw : (if i=0 then 0 else F (z (i-1,j)))=F (point (i:ℝ) (ordinate j)) := by
    cases i with
    | zero => simp [left _ posj]
    | succ i => simp [z]
  have hs : (if 2 ≤ j then F (z (i+1,j-2)) else 0)=F (point ((i:ℝ)+2) (reverseSouth j)) := by
    by_cases h : 2 ≤ j
    · norm_num [z,reverseSouth,h,Nat.cast_add,add_assoc]
    · simp [reverseSouth,h,right _ (by positivity : 0 ≤ (i:ℝ)+2)]
  rw [hw,hs]
  rfl


theorem drift (j k : ℕ) (x : Site) : R (radial j k) x = ideal j k x+smooth j k x+boundary j k x := by
  let F (w : ℂ) := (value (exponent j) k w).im
  have repr (w : ℂ) : F w=Complex.normSq w^k*profileAt j w := by
    simp [F,value,←Complex.ofReal_pow,Complex.mul_im,profileAt]
  have left (b : ℝ) (hb : 0 ≤ b) : F (point 0 b)=0 := by simp [repr,wall j (wall_values hb).2]
  have right (a : ℝ) (ha : 0 ≤ a) : F (point a 0)=0 := by simp [repr,wall j (wall_values ha).1]
  have eq := steps F left right x
  let s := parityTerm x.2
  let Z := z x
  let p := exponent j
  have lin (m : ℂ) (f : ℂ → ℂ) : avg s (fun v => m*f v)=m*avg s f := by unfold avg; ring
  have lin' (m : ℂ) (f : ℂ → ℂ) : average (fun v => m*f v)=m*average f := by unfold average; ring
  have iden : avg s (approx p k Z)=average (approx p k Z)+value p k Z*delta s p k Z := by
    unfold approx; rw [lin,lin',LatticeReverseJetMean.mean,mul_add]
  have μ := congrArg Complex.im iden
  dsimp only [avg,Complex.add_im,Complex.div_ofNat_im,Z,s,p] at μ
  change R (fun y => F (z y)) x = _
  rw [eq]
  simp only [ideal,smooth,boundary,avg,Complex.add_im,Complex.div_ofNat_im,Complex.sub_im,Complex.neg_im,F,sub_eq_add_neg] at *
  linarith only [μ]

theorem size_bound (x : Site) : ‖z x‖ ≤ LatticeRadialDrift.size x := by
  have h := (geom x).2.1
  change ‖z x‖ ≤ 2*((((x.1:ℝ)+1)+ordinate x.2)/2) at h
  unfold LatticeRadialDrift.size; linarith [LatticeDualGeometry.ordinate_upper x.2]

theorem smooth_bound (j k : ℕ) (hp : 3 ≤ exponent j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, |smooth j k x| ≤ C*LatticeRadialDrift.size x^(2*(k:ℝ)+exponent j-3) := by
  obtain ⟨C,cp,err⟩ := LatticeMixedJet.error (exponent j) hp k
  refine ⟨C,cp,?_⟩; intro x
  let s := parityTerm x.2
  let e (v : ℂ) := (value (exponent j) k (z x+v)-approx (exponent j) k (z x) v).im
  have b (v : ℂ) (hv : ‖v‖ ≤ 1) : |e v| ≤ C*‖z x‖^(2*(k:ℝ)+exponent j-3) :=
    (Complex.abs_im_le_norm _).trans (err _ _ (geom x).1 (geom x).2.1 hv)
  have a := abs_add_le (e (-up)/4+e (revDown s)/4) (e (revLeft s)/2)
  have d := abs_add_le (e (-up)/4) (e (revDown s)/4)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)] at a d
  simp only [smooth,avg,Complex.add_im,Complex.div_ofNat_im]
  change |e (-up)/4+e (revDown s)/4+e (revLeft s)/2| ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (size_bound x)
    (by linarith [Nat.cast_nonneg k (α:=ℝ)] : 0 ≤ 2*(k:ℝ)+exponent j-3)) cp)
  have u := units x.2
  linarith only [a,d,b _ u.1,b _ u.2.1,b _ u.2.2]

end LatticeReverseMixedStep
end

section
namespace LatticeReverseMixedError
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualBarrier LatticeDualGreen
open LatticeDualGeometry (z geom)
open LatticeWalkGreen (Site)
open LatticeMixedJet (value)
open LatticeAngularDrift (exponent)
open LatticeReverseJetMean (delta)
open LatticeDualCoordinates (parityTerm)
open LatticeReverseMixedStep
open scoped Topology

theorem wall_bound (j k : ℕ) (hq : 4 ≤ 2*(k:ℝ)+exponent j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, |boundary j k x| ≤ C*Wdual x*LatticeRadialDrift.size x^(2*(k:ℝ)+exponent j-4) := by
  obtain ⟨D,dp,err⟩ := LatticeReverseJetMean.bound (exponent j) k
  refine ⟨24*D,by positivity,?_⟩; intro x
  let r := ‖z x‖
  let q := 2*(k:ℝ)+exponent j
  let t := (1/2:ℝ)^x.2
  have rp : 0 < r := zero_lt_one.trans_le (geom x).1
  have tn : 0 ≤ t := by dsimp [t]; positivity
  have cost : t*r^2 ≤ 24*Wdual x := (geom x).2.2.2
  have wn : 0 ≤ Wdual x := by linarith [cost,mul_nonneg tn (sq_nonneg r)]
  have main : ‖value (exponent j) k (z x)‖=r^q := by
    dsimp only [q]; rw [Real.rpow_add rp,show r^(2*(k:ℝ))=r^(2*k) by rw [←Real.rpow_natCast r (2*k)]; push_cast; rfl]
    dsimp only [value,r]; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,←pow_mul,Complex.norm_cpow_real]
  have w := (Complex.abs_im_le_norm (value (exponent j) k (z x)*delta (parityTerm x.2) (exponent j) k (z x))).trans_eq (norm_mul ..)
  apply w.trans
  rw [main]
  apply (mul_le_mul_of_nonneg_left (err x.2 (z x)) (Real.rpow_nonneg rp.le q)).trans
  change r^q*(D*t/r^2) ≤ 24*D*Wdual x*LatticeRadialDrift.size x^(q-4)
  have split : r^q = r^(q-4)*r^4 := by
    conv_lhs => rw [show q=q-4+4 by ring,Real.rpow_add rp,Real.rpow_ofNat]
  calc
    r^q*(D*t/r^2) = (D*(t*r^2))*r^(q-4) := by rw [split]; field_simp <;> ring
    _ ≤ (D*(24*Wdual x))*LatticeRadialDrift.size x^(q-4) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left cost dp) (Real.rpow_le_rpow rp.le (size_bound x) (sub_nonneg.mpr hq)) (Real.rpow_nonneg rp.le _) (by positivity)
    _ = _ := by ring

theorem accumulated (j k : ℕ) (hp : 3 ≤ exponent j) (hq : 4 ≤ 2*(k:ℝ)+exponent j)
    (β : ℝ) (b1 : 1 ≤ β) (eq : 2*(k:ℝ)+exponent j=2*β+order) (x : Site) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n,(op^i) (fun y => smooth j k y+boundary j k y) x)/(n:ℝ)^β) atTop (𝓝 0) := by
  obtain ⟨_,_,e⟩ := smooth_bound j k hp
  obtain ⟨_,cp,f⟩ := wall_bound j k hq
  have bulk := LatticeReverseGrowth.sum_smooth (β:=β) (by linarith : 0 ≤ 2*(k:ℝ)+exponent j-3) b1 (by linarith) e x
  have wall := LatticeReverseBoundarySum.weighted (β:=β) (sub_nonneg.mpr hq) b1 (by linarith [order_bounds.2]) cp f x
  have a := bulk.add wall
  simp only [zero_add] at a
  apply a.congr; intro n
  change _ = (∑ i ∈ range n,(op^i) (smooth j k+boundary j k) x)/(n:ℝ)^β
  simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,add_div]
end LatticeReverseMixedError
end

section
namespace LatticeReverseMoments
open Real Complex Filter Finset LatticeHarmonicProfile LatticeDualGreen LatticeDualBarrier
open LatticeWalkGreen (Site)
open LatticeDualGeometry (z u)
open LatticeAngularDrift (exponent)
open LatticeReverseMixedStep
open LatticeMixedDrift (factor)
open LatticeAllRadialMoments (coefficient)
open scoped Topology
noncomputable def err (j k : ℕ) := fun y => smooth j k y+boundary j k y
noncomputable def prefixSum (x : Site) (f : LatticeWalkGreen.Field) (n : ℕ) := ∑ i ∈ range n, (op^i) f x
lemma pref_diff (x : Site) (f : LatticeWalkGreen.Field) (n : ℕ) : prefixSum x f (n+1)-prefixSum x f n=(op^n) f x := by
  simp [prefixSum,sum_range_succ]

lemma residual (j k : ℕ) (x : Site) :
    ideal j (k+1) x = radial j (k+1) x+factor j k*radial j k x := by
  have h := congrArg Complex.im (LatticeMixedDrift.mean j k (z x) (norm_pos_iff.mp (zero_lt_one.trans_le (LatticeDualGeometry.geom x).1)))
  simpa [ideal,radial,Complex.mul_im] using h

lemma telescope {f g : LatticeWalkGreen.Field} (h : op f=f+g) (x : Site) (n : ℕ) :
    (op^n) f x=f x+prefixSum x g n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,h,map_add,Pi.add_apply,ih]
    simp [prefixSum,sum_range_succ,add_assoc]

lemma expand (j k : ℕ) (x : Site) (n : ℕ) :
    (op^n) (radial j (k+1)) x = radial j (k+1) x+factor j k*prefixSum x (radial j k) n+prefixSum x (err j (k+1)) n := by
  have h : op (radial j (k+1))=radial j (k+1)+(factor j k • radial j k+err j (k+1)) := by
    funext y; change R (radial j (k+1)) y = _
    rw [drift,residual]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,err]; ring
  rw [telescope h]
  simp [prefixSum,map_smul,Finset.mul_sum,Finset.sum_add_distrib,add_assoc]

lemma base {H : LatticeWalkGreen.Field} (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) :
    Tendsto (fun n : ℕ => (op^n) u x) atTop (𝓝 (H x)) := by
  obtain ⟨D,hD,bd⟩ := LatticeDualDrift.drift_bound
  obtain ⟨G,lim,harm,est⟩ := green_limit op monotone_op continual Vdual Wdual u barrier_nn
    (fun y => (cost_one y).trans' zero_le_one) loss hD bd
  have normal : LatticeCanonicalHarmonics.normalized true G := ⟨fun y => congrFun harm y,D,hD,est⟩
  obtain ⟨_,_,unique⟩ := LatticeCanonicalHarmonics.unique true
  have eq := (unique G normal).trans (unique H hm).symm
  simpa only [eq] using lim x

theorem radial_moments {H : LatticeWalkGreen.Field} (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (radial 1 k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
  have e1 : exponent 1=order := by simp [exponent]
  induction k with
  | zero =>
    have eq : radial 1 0=u := by funext y; simp [radial,LatticeMixedJet.value,e1,u,profile]
    simpa [eq,coefficient] using base hm x
  | succ k ih =>
    let P := prefixSum x (radial 1 k)
    have d : Tendsto (fun n : ℕ => (P (n+1)-P n)/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
      simpa [P,pref_diff] using ih
    have integral := (LatticeMomentSummation.integrate d).const_mul (factor 1 k)
    have wall := LatticeReverseMixedError.accumulated 1 (k+1) (by rw [e1]; linarith [order_bounds.1])
      (by rw [e1,Nat.cast_succ]; linarith [order_bounds.1,Nat.cast_nonneg k (α:=ℝ)]) (k+1:ℕ)
      (by push_cast; linarith [Nat.cast_nonneg k (α:=ℝ)]) (by rw [e1]) x
    simp only [Real.rpow_natCast] at wall
    have offset : Tendsto (fun n : ℕ => radial 1 (k+1) x/(n:ℝ)^(k+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have a := (offset.add integral).add wall
    simp only [zero_add,add_zero] at a
    have c : factor 1 k*(coefficient k*H x/((k:ℝ)+1))=coefficient (k+1)*H x := by
      simp only [factor,e1,coefficient]; field_simp [show (k:ℝ)+1≠0 by positivity]
    rw [c] at a
    apply a.congr; intro n
    rw [expand]
    change radial 1 (k+1) x/_ + factor 1 k*(prefixSum x (radial 1 k) n/_) + prefixSum x (err 1 (k+1)) n/_ = _
    ring
end LatticeReverseMoments
end

section
namespace LatticeReverseDoobMoments
open Real Complex Filter LatticeWalkGreen LatticeHarmonicProfile LatticeDualGreen
open LatticeDualGeometry (z u)
open LatticeReverseMixedStep (radial size_bound)
open LatticeAllRadialMoments (coefficient)
open LatticeAngularDrift (exponent)
open scoped Topology
noncomputable def weighted (H : Field) (k : ℕ) (y : Site) := Complex.normSq (z y)^k*H y

theorem moments {H : LatticeWalkGreen.Field} (hp : ∀ y,0 < H y) (hm : LatticeCanonicalHarmonics.normalized true H) (x : Site) (k : ℕ) :
    Tendsto (fun n : ℕ => (op^n) (weighted H k) x/(n:ℝ)^k/H x) atTop (𝓝 (coefficient k)) := by
  obtain ⟨D,dp,bd⟩ := hm.2
  let e (y : Site) := weighted H k y-radial 1 k y
  have err (y : Site) : |e y| ≤ 12*D*(LatticeRadialDrift.size y)^(2*(k:ℝ)+3) := by
    obtain ⟨i,j⟩ := y
    let Z := z (i,j)
    let s := LatticeRadialDrift.size (i,j)
    have b := (bd (i,j)).trans (mul_le_mul_of_nonneg_left (LatticeCanonicalHarmonics.cubic_bound true i j) dp)
    change |H (i,j)-u (i,j)| ≤ D*(12*s^3) at b
    have sm : ‖Z‖ ≤ s := size_bound _
    have repr : radial 1 k (i,j)=Complex.normSq Z^k*u (i,j) := by
      simp [radial,LatticeMixedJet.value,←Complex.ofReal_pow,Complex.mul_im,Z,u,profile,exponent]
    change |Complex.normSq Z^k*H (i,j)-radial 1 k (i,j)| ≤ 12*D*s^(2*(k:ℝ)+3)
    have sp : 0 < s := by dsimp [s,LatticeRadialDrift.size]; positivity
    rw [repr,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _),
      Complex.normSq_eq_norm_sq,←pow_mul,Real.rpow_add sp,Real.rpow_ofNat,
      show s^(2*(k:ℝ))=s^(2*k) by rw [←Real.rpow_natCast s (2*k)]; push_cast; rfl]
    have ub := mul_le_mul (pow_le_pow_left₀ (norm_nonneg Z) sm (2*k)) b (abs_nonneg _) (pow_nonneg ((norm_nonneg Z).trans sm) _)
    linarith only [ub]
  have small := LatticeReverseGrowth.field_negligible (by positivity : 0 ≤ 2*(k:ℝ)+3) (Nat.cast_nonneg k (α:=ℝ)) (by linarith [order_bounds.1]) err x
  simp only [Real.rpow_natCast] at small
  have l := small.add (LatticeReverseMoments.radial_moments hm x k)
  simp only [zero_add] at l
  have tot : Tendsto (fun n : ℕ => (op^n) (weighted H k) x/(n:ℝ)^k) atTop (𝓝 (coefficient k*H x)) := by
    apply l.congr; intro n
    have a : weighted H k=e+radial 1 k := by funext y; simp [e]
    rw [a,map_add,Pi.add_apply,add_div]
  simpa only [mul_div_cancel_right₀ _ (hp x).ne'] using tot.div_const (H x)
end LatticeReverseDoobMoments
end

section
namespace LatticeReverseRadialLaw
open MeasureTheory ProbabilityTheory Real Filter LatticeWalkGreen LatticeDualGreen LatticeDualBarrier
open LatticeDualGeometry (z)
open LatticeReverseDoobMoments (weighted)
open LatticeDoobEndpointMeasure (mix)
open LatticeRadialSupport (target target_nn)
open LatticeRadialWeakLimit (gamma signedRoot map_square)
open LatticeCosineTransform LatticeSymmetricRoot
open scoped ENNReal Topology
noncomputable def raw (H : Field) (loc : Site → ℝ) : ℕ → Site → Measure ℝ
  | 0,x => ENNReal.ofReal (H x) • Measure.dirac (loc x)
  | n+1,x => mix (if x.1=0 then 0 else raw H loc n (x.1-1,x.2))
      (if 2 ≤ x.2 then raw H loc n (x.1+1,x.2-2) else 0)
      (raw H loc n (x.1,x.2+1))

lemma finite_support_integrable (H : Field) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    Integrable g (raw H loc n x) := by
  induction n generalizing x with
  | zero => exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  | succ n ih =>
    simp only [raw,mix]
    apply Integrable.add_measure
    · apply Integrable.add_measure <;> apply Integrable.smul_measure _ ENNReal.ofReal_ne_top <;> split <;> simp [ih]
    · exact (ih _).smul_measure ENNReal.ofReal_ne_top

lemma integral_raw (H : Field) (hp : ∀ x,0 ≤ H x) (loc : Site → ℝ) (n : ℕ) (x : Site) (g : ℝ → ℝ) :
    (∫ u,g u ∂raw H loc n x) = (op^n) (fun y => H y*g (loc y)) x := by
  induction n generalizing x with
  | zero => simp [raw,integral_smul_measure,ENNReal.toReal_ofReal (hp x),smul_eq_mul]
  | succ n ih =>
    let m (y : Site) := raw H loc n y
    have a (y : Site) : Integrable g (m y) := finite_support_integrable .. 
    have b (c : ℝ) (y : Site) : Integrable g (ENNReal.ofReal c • m y) := (a _).smul_measure ENNReal.ofReal_ne_top
    rw [pow_succ',Module.End.mul_apply]
    change _=R ((op^n) (fun y => H y*g (loc y))) x
    dsimp only [raw,mix,R]
    split_ifs <;>
      simp (disch := first | exact (b ..).add_measure (b ..) | exact b .. | exact a .. | assumption)
        [integral_add_measure,integral_smul_measure,smul_eq_mul,ih] <;> norm_num [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4), ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] <;> ring
noncomputable def law (H : Field) (x : Site) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/H x) • raw H (fun y => Complex.normSq (z y)/(n:ℝ)) n x

lemma integral_law (H : Field) (hp : ∀ x,0 < H x) (x : Site) (n : ℕ) (g : ℝ → ℝ) :
    (∫ u,g u ∂law H x n)=(op^n) (fun y => H y*g (Complex.normSq (z y)/(n:ℝ))) x/H x := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity [hp x]),smul_eq_mul,integral_raw _ (fun y => (hp y).le)]
  ring

theorem probability {H : Field} (hp : ∀ x,0 < H x) (har : ∀ x,R H x=H x) (x : Site) (n : ℕ) :
    IsProbabilityMeasure (law H x n) := by
  have fixed (n : ℕ) (x : Site) : (op^n) H x=H x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,funext ih]; exact har x
  have e := integral_law H hp x n (fun _ => 1)
  simp only [mul_one,fixed,div_self (hp x).ne',integral_const,smul_eq_mul,mul_one,Measure.real] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma moment_formula {H : Field} (hp : ∀ x,0 < H x) (x : Site) (n k : ℕ) :
    (∫ s,s^k ∂law H x n)=(op^n) (weighted H k) x/(n:ℝ)^k/H x := by
  rw [integral_law H hp]
  have eq : (fun y : Site => H y*(Complex.normSq (z y)/(n:ℝ))^k) =
      fun y => ((n:ℝ)^k)⁻¹*weighted H k y := by funext y; rw [div_pow]; dsimp [weighted]; ring
  rw [eq]
  change (op^n) (((n:ℝ)^k)⁻¹ • weighted H k) x / H x=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]; ring
lemma raw_nn (H : LatticeWalkGreen.Field) (loc : Site → ℝ) (hl : ∀ x,0 ≤ loc x) (n : ℕ) (x : Site) :
    ∀ᵐ s ∂raw H loc n x, 0 ≤ s := by
  induction n generalizing x with
  | zero => apply Measure.ae_smul_measure; simpa using hl x
  | succ n ih =>
    simp only [raw,mix,ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,Measure.ae_smul_measure (ih _) _⟩ <;>
      split <;> simp [ih]
lemma law_nn (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) : ∀ᵐ s ∂law H x n, 0 ≤ s :=
  Measure.ae_smul_measure (raw_nn H _ (fun x => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg n)) n x) _
lemma law_int (H : LatticeWalkGreen.Field) (x : Site) (n : ℕ) (g : ℝ → ℝ) : Integrable g (law H x n) :=
  (finite_support_integrable ..).smul_measure ENNReal.ofReal_ne_top
noncomputable def endpoint {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (n : ℕ) : ProbabilityMeasure ℝ := ⟨law H x n, probability hp hm.1 x n⟩
theorem weak {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) : Tendsto (endpoint hp hm x) atTop (𝓝 gamma) := by
  let m := endpoint hp hm x
  have c (t : ℝ) : Tendsto (fun n => transform (m n) t) atTop (𝓝 (transform gamma t)) := by
    letI : IsProbabilityMeasure target := gamma.prop
    apply LatticeCosineTransform.convergence (fun n => (m n : Measure ℝ)) (fun n j => law_int H x n _) (fun n => law_nn H x n)
    intro k
    change Tendsto (fun n => ∫ s,s^k ∂law H x n) atTop _
    simp_rw [moment_formula hp]
    exact LatticeReverseDoobMoments.moments hp hm x k
  have signed : Tendsto (fun n => signedRoot (m n)) atTop (𝓝 (signedRoot gamma)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro t
    change Tendsto (fun n => charFun (sym (m n)) t) atTop (𝓝 (charFun (sym gamma) t))
    simp_rw [char]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (c t)
  have lifted := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ signed (by fun_prop : Continuous (fun s : ℝ => s^2))
  have restore (n : ℕ) := map_square (m n) (law_nn H x n)
  simpa only [restore,map_square gamma target_nn] using lifted

theorem within_radius_squared {H : LatticeWalkGreen.Field} (hp : ∀ x,0 < H x) (hm : LatticeCanonicalHarmonics.normalized true H)
    (x : Site) (a : ℝ) : Tendsto (fun n => law H x n (Set.Iic a)) atTop (𝓝 (target (Set.Iic a))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (weak hp hm x)
  change target (frontier (Set.Iic a))=0
  rw [frontier_Iic]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton a)
end LatticeReverseRadialLaw
end

#print axioms LatticeReverseBoundarySum.weighted

#print axioms LatticeReverseMixedStep.drift

#print axioms LatticeReverseMixedError.accumulated

#print axioms LatticeReverseDoobMoments.moments

#print axioms LatticeReverseRadialLaw.weak

#print axioms LatticeReverseRadialLaw.within_radius_squared
