import A361190ExcursionExponent

namespace LatticeMarkedBlocks
open LatticeWordSlacks LatticeWordExpectation LatticeExcursionSplit
abbrev Blocks := List Word
def loopWord : Word := [0,1,2,2]
def hit (u : Word) : ℝ := if u=loopWord then 1 else 0
def hits (v : Blocks) : ℝ := (v.map hit).sum
noncomputable def bulk : ℕ → (Blocks → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => avg 4 (fun u => bulk n (fun v => f (u::v)))
noncomputable def P (n : ℕ) := (OMA.S_oeis_a361190.a n:ℝ)/64^n
private theorem aplus (n : ℕ) (f g : Word → ℝ) : avg n (fun w => f w+g w)=avg n f+avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem plus (n : ℕ) (f g : Blocks → ℝ) : bulk n (fun v => f v+g v)=bulk n f+bulk n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [bulk,ih,aplus]

theorem times (n : ℕ) (c : ℝ) (f : Blocks → ℝ) : bulk n (fun v => c*f v)=c*bulk n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [bulk,ih,scale]

theorem monotone (n : ℕ) {f g : Blocks → ℝ} (h : ∀ v,f v ≤ g v) : bulk n f ≤ bulk n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact mono 4 (fun _ _ => ih (fun _ => h _))

theorem flatten (n : ℕ) (f : Word → ℝ) : bulk n (fun v => f v.flatten)=avg (4*n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1)=4+4*n by omega,append]
    simp only [bulk,List.flatten_cons]
    congr 1; funext u; exact ih (fun w => f (u++w))

theorem one_hit (f : Word → ℝ) : avg 4 (fun u => hit u*f u) = (1/64)*f loopWord := by
  norm_num [avg,hit,loopWord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

theorem deletion_kept (x z : Point) (u v : Word) : LatticeBridgeSplit.kept x z (u++(loopWord++v))=LatticeBridgeSplit.kept x z (u++v) := by
  classical
  have z : shift loopWord=0 := by decide
  have valid (x : Point) (hx : good x) : legal x loopWord := by
    intro k hk
    change k ≤ 4 at hk
    obtain ⟨a,b⟩ := x
    obtain ⟨ha,hb⟩ := hx
    interval_cases k <;> norm_num [loopWord,shift,good,List.count_cons] <;> omega
  have pre : legal x u → good (x+shift u) := fun h => by simpa using h u.length le_rfl
  unfold LatticeBridgeSplit.kept
  simp only [legal_append,shift_append,z,zero_add,add_zero]
  by_cases p : legal x u
  · have ok : legal (x+shift u) loopWord := valid _ (by simpa using pre p)
    simp [p,ok]
  · simp [p]

theorem deletion (u v : Word) : event (u++(loopWord++v))=event (u++v) :=
  deletion_kept 0 0 u v

theorem mark (F : Word → ℝ) (stable : ∀ u v,F (u++(loopWord++v))=F (u++v)) (n : ℕ) (p : Word) :
    bulk (n+1) (fun v => hits v*F (p++v.flatten)) =
    ((n:ℝ)+1)/64 * bulk n (fun v => F (p++v.flatten)) := by
  induction n generalizing p with
  | zero =>
    change avg 4 (fun u => hits [u]*F (p++[u].flatten))=_
    simp only [hits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rw [one_hit]
    have e := stable p []
    simpa [bulk] using congrArg (fun x : ℝ => 1/64*x) e
  | succ n ih =>
    let f (u : Word) := bulk (n+1) (fun v => F ((p++u)++v.flatten))
    let g (u : Word) := bulk n (fun v => F ((p++u)++v.flatten))
    have split (u : Word) : bulk (n+1) (fun v => hits (u::v)*F (p++(u::v).flatten)) =
        hit u*f u+((n:ℝ)+1)/64*g u := by
      simp only [hits,List.map_cons,List.sum_cons,List.flatten_cons,add_mul,←List.append_assoc]
      change bulk (n+1) (fun v => hit u*F ((p++u)++v.flatten)+hits v*F ((p++u)++v.flatten))=_
      rw [plus,times,ih]
    change avg 4 (fun u => bulk (n+1) (fun v => hits (u::v)*F (p++(u::v).flatten)))=_
    simp_rw [split]; rw [aplus,one_hit,scale]
    have ef : f loopWord=bulk (n+1) (fun v => F (p++v.flatten)) := by
      dsimp [f]; simp only [List.append_assoc,stable]
    have eg : avg 4 g=bulk (n+1) (fun v => F (p++v.flatten)) := by
      simp only [bulk,List.flatten_cons,g,List.append_assoc]
    rw [ef,eg]; push_cast; ring

theorem marked (n : ℕ) : bulk (n+1) (fun v => hits v*event v.flatten) = ((n:ℝ)+1)/64*P n := by
  simpa [flatten,mass,P] using mark event deletion n []
end LatticeMarkedBlocks

namespace LatticeReturnEntropy
open Real LatticeWordSlacks LatticeWordExpectation LatticeExcursionSplit LatticeMarkedBlocks

private theorem moment_step (t : ℝ) :
    avg 4 (fun u => Real.exp (t*hit u))=1+(Real.exp t-1)/64 := by
  norm_num [avg,hit,loopWord,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

theorem moment (n : ℕ) (t : ℝ) :
    bulk n (fun v => Real.exp (t*hits v))=(1+(Real.exp t-1)/64)^n := by
  induction n with
  | zero => simp [bulk,hits]
  | succ n ih =>
    change avg 4 (fun u => bulk n (fun v => Real.exp (t*hits (u::v))))=_
    have h (u : Word) (v : Blocks) : Real.exp (t*hits (u::v))=Real.exp (t*hit u)*Real.exp (t*hits v) := by
      simp [hits,mul_add,Real.exp_add]
    simp_rw [h,times,ih]
    rw [show (fun u => Real.exp (t*hit u)*(1+(Real.exp t-1)/64)^n)=
      fun u => (1+(Real.exp t-1)/64)^n*Real.exp (t*hit u) by funext; ring,scale,moment_step,pow_succ]

private theorem moment_bound (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    bulk n (fun v => Real.exp (t*hits v)) ≤ Real.exp (n*(t/64+t^2)) := by
  have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  have f := Real.add_one_le_exp (t/64+t^2)
  have nn : 0 ≤ 1+(Real.exp t-1)/64 := by linarith [Real.exp_pos t]
  rw [moment,Real.exp_nat_mul]
  exact pow_le_pow_left₀ nn (by nlinarith [sq_nonneg t]) n

/-- A conditional exponential-moment bound for the frequency of the deletable four-step block. -/
theorem test_entropy (F : Word → ℝ) (stable : ∀ u v,F (u++(loopWord++v))=F (u++v))
    (binary : ∀ w,F w=1 ∨ F w=0) (P : ℕ → ℝ) (law : ∀ n,avg (4*n) F=P n) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) (hp : 0 < P (n+1)) :
    t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1)) := by
  let N := n+1
  let R := P N
  let M := (N:ℝ)/64*P n/R
  have hmark : bulk N (fun v => hits v*F v.flatten)=M*R := by
    have mark := LatticeMarkedBlocks.mark F stable n []
    simp only [List.nil_append,flatten,law] at mark
    rw [mark]; dsimp [M,R,N]; push_cast; field_simp [hp.ne']
  have prob : bulk N (fun v => F v.flatten)=R := by rw [flatten,law]
  have bound (v : Blocks) : (1-t*M)*F v.flatten+t*(hits v*F v.flatten) ≤
      Real.exp (-t*M)*Real.exp (t*hits v) := by
    rw [←Real.exp_add]; rcases binary v.flatten with yes|no
    · simp only [yes,mul_one]; linarith only [Real.add_one_le_exp (-t*M+t*hits v)]
    · simp [no,le_of_lt (Real.exp_pos _)]
  have j := monotone N bound
  rw [plus,times,times,times,hmark,prob] at j
  have jm : R ≤ Real.exp (-t*M)*Real.exp (N*(t/64+t^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (moment_bound N ht) (Real.exp_pos _).le)
    linarith only [j]
  rw [←Real.exp_add] at jm
  have l := Real.log_le_log hp jm
  rw [Real.log_exp] at l
  have id : M=(N:ℝ)*(P n/P N)/64 := by dsimp [M,R]; ring
  rw [id] at l
  change t*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*t^2-Real.log R
  change Real.log R ≤ _ at l
  linarith only [l]

theorem entropy (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) (hp : 0 < P (n+1)) :
    t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1)) :=
  test_entropy event deletion (fun w => by unfold event; split <;> simp) P mass n ht hp
end LatticeReturnEntropy

namespace LatticeTemporalRate
open Filter Real LatticeMarkedBlocks LatticeReturnEntropy LatticeHarmonicProfile
open OMA.S_oeis_a361190
open scoped Topology

noncomputable def width (N : ℕ) := Real.sqrt (6*Real.log N/(N:ℝ))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have lim : Tendsto (fun N : ℕ => Real.log N/(N:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (lim.const_mul 6).sqrt
  change Tendsto (fun n : ℕ => Real.sqrt (6*Real.log n/(n:ℝ))) atTop (𝓝 0)
  simpa only [mul_div_assoc,mul_zero,Real.sqrt_zero] using h

theorem size_of_growth (P : ℕ → ℝ) (lim : Tendsto (fun n : ℕ => (n:ℝ)^(6:ℝ)*P n) atTop atTop) : ∀ᶠ N : ℕ in atTop, 0 < P N ∧ -Real.log (P N) ≤ 6*Real.log N := by
  filter_upwards [lim.eventually_ge_atTop 1,eventually_ge_atTop 1] with N e n1
  change 1 ≤ (N:ℝ)^(6:ℝ)*P N at e
  have np : 0 < (N:ℝ) := by exact_mod_cast n1
  have pp : 0 < P N := by
    by_contra! h; linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg np.le (6:ℝ)) h,e]
  have b := Real.log_le_log zero_lt_one e
  rw [Real.log_one,Real.log_mul (Real.rpow_pos_of_pos np _).ne' pp.ne',Real.log_rpow np] at b
  exact ⟨pp,by linarith⟩

theorem size : ∀ᶠ N : ℕ in atTop, 0 < P N ∧ -Real.log (P N) ≤ 6*Real.log N :=
  size_of_growth P (LatticeExcursionLog.above_cone_exponent (β:=6) (by linarith [order_bounds.2]))

theorem bound_of_entropy (P : ℕ → ℝ) (size : ∀ᶠ N : ℕ in atTop,0 < P N ∧ -Real.log (P N) ≤ 6*Real.log N)
    (est : ∀ (n : ℕ) {t : ℝ}, |t| ≤ 1 → 0 < P (n+1) →
      t*((n+1:ℕ):ℝ)*((P n/P (n+1)-1)/64) ≤ ((n+1:ℕ):ℝ)*t^2-Real.log (P (n+1))) : ∀ᶠ n : ℕ in atTop, |P n/P (n+1)-1| ≤ 128*width (n+1) := by
  have ready := (tendsto_add_atTop_nat 1).eventually size
  have cut := (width_zero.comp (tendsto_add_atTop_nat 1)).eventually_lt_const zero_lt_one
  filter_upwards [ready,cut,eventually_ge_atTop 1] with n he cut n1
  let N := n+1
  let s := width N
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have lp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by dsimp [N]; omega))
  have sp : 0 < s := by dsimp [s,width]; positivity
  have ss : s^2 = 6*Real.log N/N := Real.sq_sqrt (by positivity)
  have eq := (eq_div_iff np.ne').mp ss
  have h1 := est n (t:=s) (by rw [abs_of_pos sp]; exact le_of_lt cut) he.1
  have h2 := est n (t:= -s) (by rw [abs_neg,abs_of_pos sp]; exact le_of_lt cut) he.1
  apply abs_le.mpr
  have h : -Real.log (P N) ≤ 6*Real.log N := he.2
  change s*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*s^2-Real.log (P N) at h1
  change (-s)*(N:ℝ)*((P n/P N-1)/64) ≤ (N:ℝ)*(-s)^2-Real.log (P N) at h2
  constructor <;> apply (mul_le_mul_iff_right₀ (mul_pos sp np)).mp <;>
    dsimp only [Function.comp_apply] at * <;> nlinarith only [h1,h2,h,eq]

theorem backward_bound : ∀ᶠ n : ℕ in atTop, |P n/P (n+1)-1| ≤ 128*width (n+1) :=
  bound_of_entropy P size entropy

theorem ratio_of_bound (P : ℕ → ℝ)
    (backward_bound : ∀ᶠ n : ℕ in atTop, |P n/P (n+1)-1| ≤ 128*width (n+1)) : Tendsto (fun n => P n/P (n+1)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have tiny : Tendsto (fun n => 128*width (n+1)) atTop (𝓝 0) := by
    simpa using (width_zero.comp (tendsto_add_atTop_nat 1)).const_mul 128
  filter_upwards [backward_bound,tiny.eventually_lt_const ep] with n h u
  exact h.trans_lt u

theorem backward_ratio : Tendsto (fun n => P n/P (n+1)) atTop (𝓝 1) :=
  ratio_of_bound P backward_bound

theorem ratio : Tendsto (fun n : ℕ => (a (n+1):ℝ)/a n) atTop (𝓝 64) := by
  have h := (backward_ratio.inv₀ one_ne_zero).const_mul 64
  have eq (n : ℕ) : (a (n+1):ℝ)/a n=64*(P n/P (n+1))⁻¹ := by
    unfold P
    rw [inv_div,div_div_div_comm,pow_succ]
    field_simp
  simpa only [←eq,inv_one,mul_one] using h
end LatticeTemporalRate

namespace LatticeReturnWindows
open Filter Real LatticeMarkedBlocks LatticeTemporalRate
open scoped Topology

private theorem log_lip {u : ℝ} (p : 1/2 ≤ u) : |Real.log u| ≤ 2*|u-1| := by
  have up : 0 < u := by linarith
  have hi := Real.log_le_sub_one_of_pos up
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr up)
  rw [Real.log_inv] at lo
  apply abs_le.mpr
  constructor
  · have b : u⁻¹-1 ≤ 2*|u-1| := by
      apply (mul_le_mul_iff_left₀ up).mp
      rw [sub_mul,inv_mul_cancel₀ up.ne',one_mul]
      have h := mul_le_mul_of_nonneg_left p (abs_nonneg (u-1))
      nlinarith only [h,neg_abs_le (u-1)]
    linarith
  · linarith [le_abs_self (u-1),abs_nonneg (u-1)]

theorem step : ∀ᶠ n : ℕ in atTop, |Real.log (P (n+1))-Real.log (P n)| ≤ 256*width (n+1) := by
  have half := backward_ratio.eventually_const_lt (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [backward_bound,size,(tendsto_add_atTop_nat 1).eventually size,half] with n h a b p
  have e := log_lip (le_of_lt p)
  rw [Real.log_div a.1.ne' b.1.ne',abs_sub_comm] at e
  linarith only [e,h]

private theorem nearby {n m : ℕ} (big : 2 ≤ n) (a : n ≤ m) (b : m ≤ 2*n) : width m ≤ 2*width n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have na : (n:ℝ) ≤ m := by exact_mod_cast a
  have mb : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show m ≤ n^2 by nlinarith)
  have l := Real.log_le_log mp mb
  rw [Real.log_pow] at l
  norm_num at l
  have logn := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have nm : 6*Real.log m/(m:ℝ) ≤ 4*(6*Real.log n/n) := by
    rw [←mul_div_assoc,div_le_div_iff₀ mp np]
    have h := mul_le_mul_of_nonneg_right l np.le
    nlinarith only [h,mul_le_mul_of_nonneg_left na logn,mul_nonneg np.le logn]
  have e := Real.sqrt_le_sqrt nm
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num] at e
  exact e

theorem window : ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
    |Real.log (P (n+k))-Real.log (P n)| ≤ 512*(k:ℝ)*width n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp step
  filter_upwards [eventually_ge_atTop (max B 2)] with n hn
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have pre := ih (by omega)
    have one := hB (n+k) (by omega)
    have w := nearby (by omega : 2 ≤ n) (by omega : n ≤ n+k+1) (by omega : n+k+1 ≤ 2*n)
    have tri := abs_sub_le (Real.log (P (n+k+1))) (Real.log (P (n+k))) (Real.log (P n))
    rw [Nat.cast_succ]; simp only [Nat.add_succ]
    linarith only [pre,one,w,tri]

theorem mesoscopic {k : ℕ → ℕ} (short : ∀ᶠ n in atTop,k n ≤ n)
    (scale : Tendsto (fun n => (k n:ℝ)*width n) atTop (𝓝 0)) :
    Tendsto (fun n => P (n+k n)/P n) atTop (𝓝 1) := by
  have l : Tendsto (fun n => Real.log (P (n+k n))-Real.log (P n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e ep
    have z : Tendsto (fun n => 512*(k n:ℝ)*width n) atTop (𝓝 0) := by simpa [mul_assoc] using scale.const_mul 512
    filter_upwards [window,short,z.eventually_lt_const ep] with n h sh small
    simpa [Real.dist_eq] using (h _ sh).trans_lt small
  have up : Tendsto (fun n => n+k n) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right ..) tendsto_id
  have e := Real.continuous_exp.continuousAt.tendsto.comp l
  apply (show Tendsto (fun n => Real.exp (Real.log (P (n+k n))-Real.log (P n))) atTop (𝓝 1) by simpa [Function.comp_def] using e).congr'
  filter_upwards [size,up.eventually size] with n a b
  rw [Real.exp_sub,Real.exp_log a.1,Real.exp_log b.1]
end LatticeReturnWindows

namespace LatticePowerWindows
open Filter Real LatticeMarkedBlocks LatticeTemporalRate LatticeReturnWindows
open scoped Topology

theorem short_scale {γ : ℝ} (g : γ < 1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^γ*width n) atTop (𝓝 0) := by
  have l := (isLittleO_log_rpow_atTop (by linarith : 0 < 1-2*γ)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have z : Tendsto (fun n : ℕ => Real.sqrt (6*(Real.log n/(n:ℝ)^(1-2*γ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (l.const_mul 6).sqrt
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n n1
  have p : 0 < (n:ℝ) := by exact_mod_cast n1
  have lg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n1)
  have d : (n:ℝ)^(1-2*γ)=(n:ℝ)/((n:ℝ)^γ)^2 := by
    rw [Real.rpow_sub p,Real.rpow_one,mul_comm (2:ℝ) γ,Real.rpow_mul p.le,Real.rpow_two]
  rw [d,width]
  have rn := Real.rpow_nonneg p.le γ
  have eq : 6*(Real.log n/((n:ℝ)/((n:ℝ)^γ)^2))=((n:ℝ)^γ)^2*(6*Real.log n/n) := by rw [div_div_eq_mul_div]; ring
  rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq rn]

theorem polynomial_window {γ : ℝ} (g : γ < 1/2) (k : ℕ → ℕ)
    (small : ∀ᶠ n in atTop, (k n:ℝ) ≤ (n:ℝ)^γ) :
    Tendsto (fun n => P (n+k n)/P n) atTop (𝓝 1) := by
  apply mesoscopic
  · filter_upwards [small,eventually_ge_atTop 1] with n h hn
    have b := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith : γ ≤ 1)
    rw [Real.rpow_one] at b
    exact_mod_cast h.trans b
  · apply squeeze_zero' _ _ (short_scale g)
    · exact Eventually.of_forall (fun n => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    · filter_upwards [small] with n h; exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
end LatticePowerWindows

namespace LatticeConnectingWords
open LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeKernelBox LatticeDualKernel
open LatticeWordKernel LatticeReturnJoin
private theorem rep0 (k : ℕ) : shift (List.replicate k 0)=((k:ℤ),0) := by simp [shift,List.count_replicate]
private theorem rep1 (k : ℕ) : shift (List.replicate k 1)=(-(k:ℤ),2*(k:ℤ)) := by simp [shift,List.count_replicate]
private theorem rep2 (k : ℕ) : shift (List.replicate k 2)=(0,-(k:ℤ)) := by simp [shift,List.count_replicate]

private theorem sorted (x : Point) (u d l : ℕ) (g : good x) (a : 0 ≤ x.1+(u:ℤ)-d) (b : 0 ≤ x.2+2*(d:ℤ)-l) :
    legal x (List.replicate u 0++(List.replicate d 1++List.replicate l 2)) := by
  obtain ⟨g1,g2⟩ := g
  rw [legal_append,legal_append,rep0,rep1]
  refine ⟨?_,?_,?_⟩
  · intro k hk; rw [List.take_replicate,rep0]; exact ⟨by dsimp; omega,by dsimp; omega⟩
  · intro k hk; rw [List.take_replicate,rep1]; exact ⟨by dsimp; omega,by dsimp; omega⟩
  · intro k hk; rw [List.take_replicate,rep2]; exact ⟨by dsimp; omega,by dsimp; omega⟩

def offset (x y : Point) : ℤ := (y.1-x.1)-(y.2-x.2)

theorem path {x y : Point} (gx : good x) (gy : good y) :
    ∃ w : Word, (4:ℤ) ∣ (w.length:ℤ)-offset x y ∧ legal x w ∧ x+shift w=y := by
  unfold offset
  let d := (x.1-y.1).natAbs+(y.2-x.2).natAbs
  have dd : x.1-y.1 ≤ (d:ℤ) ∧ y.2-x.2 ≤ (d:ℤ) := by
    dsimp [d]; push_cast
    constructor <;> linarith [le_abs_self (x.1-y.1),le_abs_self (y.2-x.2),abs_nonneg (x.1-y.1),abs_nonneg (y.2-x.2)]
  let u := ((d:ℤ)+y.1-x.1).toNat
  let l := (2*(d:ℤ)+x.2-y.2).toNat
  have hu : (u:ℤ)=(d:ℤ)+y.1-x.1 := Int.toNat_of_nonneg (by omega)
  have hl : (l:ℤ)=2*(d:ℤ)+x.2-y.2 := Int.toNat_of_nonneg (by omega)
  let w : Word := List.replicate u 0++(List.replicate d 1++List.replicate l 2)
  have size : w.length=u+d+l := by simp [w,Nat.add_assoc]
  refine ⟨w,⟨d,by omega⟩,?_,?_⟩
  · exact sorted x u d l gx (by have := gy.1; omega) (by have := gy.2; omega)
  · simp only [w,shift_append,rep0,rep1,rep2]; ext <;> dsimp <;> omega

theorem reachable {x y : Point} (gx : good x) (gy : good y) :
    ∃ t : ℕ, (4:ℤ) ∣ (t:ℤ)-offset x y ∧ 0 < transition false x y t := by
  obtain ⟨w,h,ok,ep⟩ := path gx gy
  refine ⟨w.length,h,?_⟩
  rw [forward,as_sum]
  let f : Fin w.length → Fin 3 := fun i => w.get i
  have fe : List.ofFn f=w := by apply List.ext_getElem <;> simp [f]
  have cond : shift w=y-x := by rw [←ep]; abel
  have lower := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun g : Fin w.length → Fin 3 => wt (List.ofFn g)*LatticeBridgeSplit.kept x (y-x) (List.ofFn g))
    (fun i _ => by unfold LatticeBridgeSplit.kept wt; split <;> positivity) (Finset.mem_univ f)
  apply lt_of_lt_of_le _ lower
  rw [fe]; simp [LatticeBridgeSplit.kept,ok,cond,wt]

theorem concatenate (x z y : Point) (n m : ℕ) :
    transition false x z n * transition false z y m ≤ transition false x y (n+m) := by
  have nn (a : Point) : 0 ≤ transition false a y m := by
    rw [←atom]; apply nonneg; intro b; unfold delta; split <;> norm_num
  have cut := restrict false n x {z} nn (c:=transition false z y m) (by intro b hb; simpa using (Finset.mem_singleton.mp hb ▸ le_refl (transition false b y m)))
  rw [mass_sum,Finset.sum_singleton] at cut
  rw [mul_comm,←atom false x y (n+m),add]
  have eq : evolve false m (delta y)=fun b => transition false b y m := by funext; rw [atom]
  rw [eq]; exact cut
end LatticeConnectingWords

namespace LatticeEndpointComparison
open LatticeWordSlacks (Point good)
open Filter LatticeDualKernel LatticeConnectingWords LatticeMarkedBlocks
open LatticeReturnWindows LatticeTemporalRate
open scoped Topology

noncomputable def T (x y : Point) (n : ℕ) := transition false x y (4*n)

theorem nn (x y : Point) (n : ℕ) : 0 ≤ transition false x y n := by
  rw [←LatticeReturnJoin.atom]; apply LatticeWordKernel.nonneg
  intro z; unfold LatticeReturnJoin.delta; split <;> norm_num

/-- Finite connecting paths compare any two transitions with the same displacement modulo four. -/
theorem sandwich {a b x y : Point} (ga : good a) (gb : good b) (gx : good x) (gy : good y)
    (compatible : 4 ∣ offset a b-offset x y) :
    ∃ (k : ℕ) (c : ℝ),0 < c ∧ ∀ n,c*T x y n ≤ T a b (n+k) := by
  obtain ⟨s,⟨i,hi⟩,p⟩ := reachable ga gx
  obtain ⟨t,⟨j,hj⟩,q⟩ := reachable gy gb
  obtain ⟨z,hz⟩ := compatible
  unfold offset at hi hj hz
  have mod4 : (s+t)/4*4=s+t := by omega
  refine ⟨(s+t)/4,_,mul_pos p q,?_⟩
  intro n
  have h1 := concatenate a x y s (4*n)
  have h2 := concatenate a y b (s+4*n) t
  have e : s+4*n+t=4*(n+(s+t)/4) := by omega
  rw [e] at h2
  unfold T
  linarith only [mul_le_mul_of_nonneg_right h1 q.le,h2]

theorem origin (n : ℕ) : T 0 0 n=P n := LatticeFiniteReturn.registered n

theorem shift_by (k : ℕ) : Tendsto (fun n => P (n+k)/P n) atTop (𝓝 1) :=
  mesoscopic (eventually_ge_atTop k) (by simpa using width_zero.const_mul (k:ℝ))

theorem comparable {x y : Point} (gx : good x) (gy : good y) (period : 4 ∣ offset x y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c*P n ≤ T x y n ∧ T x y n ≤ C*P n := by
  have g0 : good 0 := ⟨by decide,by decide⟩
  have h0 : offset 0 0=0 := by decide
  obtain ⟨i,u,up,upper⟩ := sandwich g0 g0 gx gy (by simpa [h0] using period)
  obtain ⟨j,v,vp,lower⟩ := sandwich gx gy g0 g0 (by simpa [h0] using period)
  refine ⟨v/2,2/u,by positivity,by positivity,?_⟩
  have upper' (k : ℕ) : ∀ᶠ n in atTop, P (n+k) ≤ 2*P n := by
    filter_upwards [(shift_by k).eventually_lt_const (by norm_num : (1:ℝ)<2),size] with n h pos
    exact ((div_lt_iff₀ pos.1).mp h).le
  have lo : ∀ᶠ n in atTop, v/2*P (n+j) ≤ T x y (n+j) := by
    filter_upwards [upper' j] with n h
    have q := lower n; rw [origin] at q
    linarith only [mul_le_mul_of_nonneg_left h vp.le,q]
  have back := (tendsto_sub_atTop_nat j).eventually lo
  filter_upwards [upper' i,back,eventually_ge_atTop j] with n h vlow nj
  refine ⟨by simpa [Nat.sub_add_cancel nj] using vlow,?_⟩
  have q := upper n; rw [origin] at q
  have e := q.trans h
  calc
    _ ≤ (2*P n)/u := (le_div_iff₀ up).2 (by linarith only [e])
    _ = _ := by ring
end LatticeEndpointComparison

namespace LatticeEndpointSmoothing
open Filter Real LatticeDualKernel LatticeConnectingWords LatticeMarkedBlocks LatticeTemporalRate LatticeReturnEntropy
open LatticeWordSlacks (Point good)
open LatticeEndpointComparison
open scoped Topology

def compatible (x y : Point) := good x ∧ good y ∧ 4 ∣ offset x y

theorem size_at {x y : Point} (valid : compatible x y) :
    ∀ᶠ n in atTop, 0 < T x y n ∧ -Real.log (T x y n) ≤ 6*Real.log n := by
  obtain ⟨lo,hi,positive,_,est⟩ := comparable valid.1 valid.2.1 valid.2.2
  have l := LatticeExcursionLog.above_cone_exponent (β:=6) (by linarith [LatticeHarmonicProfile.order_bounds.2])
  apply size_of_growth
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [est,l.eventually_ge_atTop (B/lo)] with n e b
  have h := mul_le_mul_of_nonneg_left e.1 (Real.rpow_nonneg (Nat.cast_nonneg n) (6:ℝ))
  have m := (div_le_iff₀ positive).mp b
  change B ≤ (n:ℝ)^(6:ℝ)*T x y n
  change B ≤ ((n:ℝ)^(6:ℝ)*P n)*lo at m
  linarith only [h,m]

theorem smooth {x y : Point} (valid : compatible x y) :
    ∀ᶠ n : ℕ in atTop, |T x y n/T x y (n+1)-1| ≤ 128*width (n+1) := by
  apply bound_of_entropy _ (size_at valid)
  apply test_entropy (LatticeBridgeSplit.kept x (y-x)) (deletion_kept x _)
  · intro w; unfold LatticeBridgeSplit.kept; split <;> simp
  · intro n; exact (forward x y (4*n)).symm

theorem ratio {x y : Point} (valid : compatible x y) :
    Tendsto (fun n => T x y (n+1)/T x y n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using (ratio_of_bound _ (smooth valid)).inv₀ one_ne_zero

end LatticeEndpointSmoothing

namespace LatticeKernelProfiles
open Filter Set LatticeEndpointComparison LatticeEndpointSmoothing LatticeMarkedBlocks LatticeConnectingWords
open LatticeWordSlacks LatticeDualKernel LatticeWordExpectation LatticeTemporalRate
open scoped Topology

theorem vanishes {x y : Point} (bad : ¬compatible x y) (n : ℕ) : T x y n=0 := by
  classical
  unfold T
  rw [forward,as_sum]
  apply Finset.sum_eq_zero
  intro f _
  let w := List.ofFn f
  have len : w.length=4*n := by simp [w]
  have fail : ¬(legal x w ∧ shift w=y-x) := by
    rintro ⟨h,e⟩
    have nil : shift []=0 := by decide
    have gx : good x := by simpa [nil] using h 0 (Nat.zero_le _)
    have gy : good y := by
      have b := h w.length le_rfl
      have l : x+(y-x)=y := by abel
      simpa [e,l] using b
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [shift,Prod.fst_sub,Prod.snd_sub] at a b
    have l := length_counts w
    exact bad ⟨gx,gy,⟨(n:ℤ)-(w.count 1:ℤ),by unfold offset; omega⟩⟩
  change wt w*LatticeBridgeSplit.kept x (y-x) w=0
  simp [LatticeBridgeSplit.kept,fail]

noncomputable def Z (n : ℕ) (s : Point × Point) := T s.1 s.2 n/P n

theorem uniform (s : Point × Point) : ∃ B : ℝ,∀ n, Z n s ∈ Icc 0 B := by
  have pos (n : ℕ) : 0 ≤ Z n s := div_nonneg (nn ..) (by unfold P; positivity)
  by_cases good : compatible s.1 s.2
  · obtain ⟨c,C,_,_,h⟩ := comparable good.1 good.2.1 good.2.2
    have bound : IsBoundedUnder (· ≤ ·) atTop (fun n => Z n s) := by
      refine ⟨C,?_⟩
      change ∀ᶠ n in atTop, Z n s ≤ C
      filter_upwards [h,size] with n h p
      exact (div_le_iff₀ p.1).mpr h.2
    obtain ⟨B,hB⟩ := bound.bddAbove_range
    exact ⟨B,fun n => ⟨pos n,hB ⟨n,rfl⟩⟩⟩
  · exact ⟨0,fun n => by simp [Z,vanishes good]⟩

/-- Every unbounded sequence of times has a subsequence with simultaneous limits at all pairs. -/
theorem extract (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    ∃ (H : Point × Point → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ s,Tendsto (fun n => Z (a (φ n)) s) atTop (𝓝 (H s))) ∧
      H (0,0)=1 ∧ (∀ x y, 0 < H (x,y) ↔ compatible x y) := by
  classical
  choose B bounds using uniform
  let box : Set (Point × Point → ℝ) := univ.pi (fun s => Icc 0 (B s))
  have compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨H,_,φ,incr,point⟩ := compact.tendsto_subseq (x:=fun n => Z (a n)) (fun n _ _ => bounds _ _)
  have lim (s) : Tendsto (fun n => Z (a (φ n)) s) atTop (𝓝 (H s)) := tendsto_pi_nhds.mp point s
  have esc := ha.comp incr.tendsto_atTop
  refine ⟨H,φ,incr,lim,?_,?_⟩
  · apply tendsto_nhds_unique (lim _)
    apply tendsto_const_nhds.congr'
    filter_upwards [esc.eventually size] with n h
    change 1=T 0 0 (a (φ n))/P (a (φ n))
    rw [origin]; exact (div_self h.1.ne').symm
  · intro x y
    by_cases valid : compatible x y
    · obtain ⟨c,C,cp,_,h⟩ := comparable valid.1 valid.2.1 valid.2.2
      have lower : c ≤ H (x,y) := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds (lim _)
        filter_upwards [esc.eventually h,esc.eventually size] with n b p
        exact (le_div_iff₀ p.1).mpr b.1
      exact iff_of_true (cp.trans_le lower) valid
    · have zero : H (x,y)=0 := by
        apply tendsto_nhds_unique (lim _)
        simpa [Z,vanishes valid] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
      simp [zero,valid]
end LatticeKernelProfiles

namespace LatticeRatioHarmonic
open Filter LatticeKernelProfiles LatticeEndpointSmoothing LatticeEndpointComparison LatticeDualKernel LatticeMarkedBlocks
open LatticeWordSlacks (Point)
open LatticeWordKernel LatticeWordSurvival LatticeReturnJoin LatticeWordExpectation
open scoped Topology

private theorem evolve_smul (r : Bool) (n : ℕ) (x : Point) (f : Point → ℝ) (c : ℝ) :
    evolve r n (fun z => c*f z) x = c*evolve r n f x := by
  classical
  unfold evolve; rw [←scale]
  congr 1; funext w; split <;> simp

private theorem continuous_sum (r : Bool) (k : ℕ) (x : Point) (f : ℕ → Point → ℝ) (H : Point → ℝ)
    (lim : ∀ z,Tendsto (fun n => f n z) atTop (𝓝 (H z))) :
    Tendsto (fun n => evolve r k (f n) x) atTop (𝓝 (evolve r k H x)) := by
  classical
  unfold evolve; simp_rw [as_sum]
  apply tendsto_finsetSum; intro w _
  by_cases a : admits r x (List.ofFn w)
  · simp only [if_pos a]; exact (lim _).const_mul _
  · simp [a]

private theorem first (x y : Point) (n : ℕ) :
    evolve false 4 (fun z => T z y n) x=T x y (n+1) := by
  unfold T
  rw [←atom false x y,show 4*(n+1)=4+4*n by omega,add]
  congr 1; funext z; rw [atom]

private theorem last (x y : Point) (n : ℕ) :
    evolve true 4 (fun z => T x z n) y=T x y (n+1) := by
  unfold T
  rw [←switch,←atom false x y,show 4*(n+1)=4*n+4 by omega,add]
  congr 1; funext z; rw [atom]

theorem harmonic {ψ : ℕ → ℕ} (esc : Tendsto ψ atTop atTop) {H : Point × Point → ℝ}
    (lim : ∀ s,Tendsto (fun n => Z (ψ n) s) atTop (𝓝 (H s))) (x y : Point) :
    evolve false 4 (fun z => H (z,y)) x=H (x,y) ∧ evolve true 4 (fun z => H (x,z)) y=H (x,y) := by
  have later : Tendsto (fun n => T x y (ψ n+1)/P (ψ n)) atTop (𝓝 (H (x,y))) := by
    by_cases v : compatible x y
    · have a := ((ratio v).comp esc).mul (lim (x,y))
      rw [one_mul] at a
      apply a.congr'
      filter_upwards [esc.eventually (size_at v)] with n hp
      change T x y (ψ n+1)/T x y (ψ n)*(T x y (ψ n)/P (ψ n))=_
      field_simp [hp.1.ne']
    · simpa [Z,vanishes v] using lim (x,y)
  have forward_lim := continuous_sum false 4 x (fun n z => Z (ψ n) (z,y)) (fun z => H (z,y)) (fun z => lim (z,y))
  have backward_lim := continuous_sum true 4 y (fun n z => Z (ψ n) (x,z)) (fun z => H (x,z)) (fun z => lim (x,z))
  constructor
  · apply tendsto_nhds_unique forward_lim
    convert later using 1
    funext n
    change evolve false 4 (fun z => T z y (ψ n)/P (ψ n)) x=_
    simp only [div_eq_inv_mul,evolve_smul,first]
  · apply tendsto_nhds_unique backward_lim
    convert later using 1
    funext n
    change evolve true 4 (fun z => T x z (ψ n)/P (ψ n)) y=_
    simp only [div_eq_inv_mul,evolve_smul,last]
end LatticeRatioHarmonic

#print axioms LatticeTemporalRate.ratio
#print axioms LatticePowerWindows.polynomial_window
#print axioms LatticeEndpointSmoothing.smooth
#print axioms LatticeKernelProfiles.extract
#print axioms LatticeRatioHarmonic.harmonic
