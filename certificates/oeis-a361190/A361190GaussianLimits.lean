import A361190InteriorBridge

namespace LatticeFreeCenterLimit
open Real Filter LatticeFreeLocalLower LatticeWordSlacks
open scoped Topology

noncomputable def bin (n : ℕ) := (n.centralBinom:ℝ)/4^n
private theorem wallis (n : ℕ) : (n:ℝ)*(bin n)^2=((n:ℝ)/(2*n+1))/Real.Wallis.W n := by
  have c := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose] at c
  have e : ((2*n).factorial:ℝ)=n.centralBinom*(n.factorial:ℝ)^2 := by exact_mod_cast (show (2*n).factorial=n.centralBinom*n.factorial^2 by rw [←c]; ring)
  have cb : 0 < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  rw [bin,Real.Wallis.W_eq_factorial_ratio,e,pow_mul]
  norm_num
  have h : (16:ℝ)^n=((4:ℝ)^n)^2 := by rw [pow_right_comm]; norm_num
  rw [h]; field_simp <;> ring

theorem half : Tendsto (fun n : ℕ => Real.sqrt n*bin n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have raw := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (by positivity : (Real.pi/2) ≠ 0)
  change Tendsto (fun n : ℕ => (n:ℝ)/(2*n+1)/Real.Wallis.W n) atTop (𝓝 ((1/2)/(Real.pi/2))) at raw
  have a : Tendsto (fun n : ℕ => (n:ℝ)*(bin n)^2) atTop (𝓝 (1/Real.pi)) := by
    simp_rw [wallis]; simpa only [Pi.div_apply,show (1/2:ℝ)/(Real.pi/2)=1/Real.pi by ring] using raw
  have b := a.sqrt
  have sq (n : ℕ) : Real.sqrt ((bin n)^2)=bin n := Real.sqrt_sq (by unfold bin; positivity)
  simpa [Real.sqrt_mul (Nat.cast_nonneg _),sq,Real.sqrt_div] using b

theorem exact (n : ℕ) : atom (4*n) 0=bin (2*n)*bin n := by
  have h := LatticeFreeExact.exact_mass (4*n) n n (2*n) (by omega)
  have z : (((n:ℤ)-n),2*(n:ℤ)-(2*n:ℕ))=(0:Point) := by push_cast; ext <;> simp
  change atom (4*n) _=_ at h
  rw [z,show n+n=2*n by omega] at h
  rw [h,bin,bin,Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*n)=4*n by omega]
  push_cast
  have scale : (4:ℝ)^(4*n)=(2:ℝ)^(2*n)*4^(2*n)*4^n := by
    rw [pow_mul 4 4 n,pow_mul 2 2 n,pow_mul 4 2 n,←mul_pow,←mul_pow]; norm_num
  rw [scale]; field_simp <;> ring

theorem center_limit : Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) 0) atTop (𝓝 (1/(Real.pi*Real.sqrt 2))) := by
  have double : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  have h := ((half.comp double).mul half).div_const (Real.sqrt 2)
  have id (n : ℕ) : (Real.sqrt (2*n:ℕ)*bin (2*n))*(Real.sqrt n*bin n)/Real.sqrt 2=(n:ℝ)*atom (4*n) 0 := by
    rw [exact]; push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    field_simp; nlinarith only [congrArg (fun t => bin (2*n)*bin n*t) e]
  have p := Real.sq_sqrt Real.pi_pos.le
  convert h using 1
  · funext n; exact (id n).symm
  · rw [one_div_mul_one_div,div_div,←sq,Real.sq_sqrt Real.pi_pos.le]
end LatticeFreeCenterLimit

namespace LatticePoissonGaussian
open Real Filter LatticePoissonLocal
open scoped Topology
noncomputable def dev (h : ℝ) := (1+h)*Real.log (1+h)-h

theorem cubic {h : ℝ} (hs : |h| ≤ 1/2) : |dev h-h^2/2| ≤ 4*|h|^3 := by
  have b := Real.abs_log_sub_add_sum_range_le (x:= -h) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ,sub_neg_eq_add] at b
  have pos : 0 < 1-|h| := by linarith
  have err : |(-h+h^2/2)+Real.log (1+h)| ≤ 2*|h|^3 := by
    apply le_trans _ (show |h|^3/(1-|h|) ≤ 2*|h|^3 by
      apply (div_le_iff₀ pos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg (abs_nonneg h) 3)])
    convert b using 2 <;> ring
  let e := (-h+h^2/2)+Real.log (1+h)
  have hp := abs_le.mp hs
  have abs1 : |1+h| ≤ 3/2 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1+h)]; linarith
  have id : dev h-h^2/2=(1+h)*e-h^3/2 := by dsimp [dev,e]; ring
  calc
    _ = _ := congrArg abs id
    _ ≤ |(1+h)*e|+|h^3/2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have m := mul_le_mul abs1 err (abs_nonneg e) (by norm_num)
      change |1+h| * |e| ≤ _ at m
      linarith [pow_nonneg (abs_nonneg h) 3]

private theorem stirling_pos {n : ℕ} (np : 0 < n) : 0 < Stirling.stirlingSeq n := by
  cases n with
  | zero => omega
  | succ => exact Stirling.stirlingSeq'_pos _

theorem log_ratio (r k : ℕ) (rp : 0 < r) (kp : 0 < k) :
    Real.log (weight r k/weight r r)=
    Real.log (Stirling.stirlingSeq r)-Real.log (Stirling.stirlingSeq k)-
      (1/2)*Real.log ((k:ℝ)/r)-(r:ℝ)*dev (((k:ℝ)-r)/r) := by
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have kk : (0:ℝ) < k := by exact_mod_cast kp
  have e : 1+((k:ℝ)-r)/r=(k:ℝ)/r := by field_simp; ring
  unfold weight dev
  rw [e,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (pow_pos rr r).ne' (by positivity),Real.log_pow,Real.log_pow,
    Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) rr.ne',Real.log_mul (by norm_num) kk.ne',
    Real.log_div rr.ne' (Real.exp_pos _).ne',Real.log_div kk.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_div kk.ne' rr.ne']
  field_simp; ring

/-- The local Poisson-factor ratio when the centered index has a diffusive limit. -/
theorem local_ratio {r k : ℕ → ℕ} (rlarge : Tendsto r atTop atTop) {D : ℝ}
    (center : Tendsto (fun n => ((k n:ℝ)-r n)/Real.sqrt (r n)) atTop (𝓝 D)) :
    Tendsto (fun n => weight (r n) (k n)/weight (r n) (r n)) atTop (𝓝 (Real.exp (-(D^2/2)))) := by
  let a (n : ℕ) : ℝ := ((k n:ℝ)-r n)/Real.sqrt (r n)
  let h (n : ℕ) : ℝ := ((k n:ℝ)-r n)/r n
  have rr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp rlarge
  have sr : Tendsto (fun n => Real.sqrt (r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp rr
  have ready : ∀ᶠ n in atTop, (0:ℝ) < r n := by filter_upwards [rlarge.eventually_ge_atTop 1] with n z; exact_mod_cast z
  have hlim : Tendsto h atTop (𝓝 0) := by
    apply (center.div_atTop sr).congr'
    filter_upwards [ready] with n rp
    dsimp [h]; rw [div_div,Real.mul_self_sqrt rp.le]
  have rel : Tendsto (fun n => (k n:ℝ)/r n) atTop (𝓝 1) := by
    have z := tendsto_const_nhds (x:=(1:ℝ)) |>.add hlim
    rw [add_zero] at z
    apply z.congr'; filter_upwards [ready] with n rp
    change 1+((k n:ℝ)-r n)/r n=(k n:ℝ)/r n; field_simp; ring
  have kl : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [rel.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),ready,rlarge.eventually_ge_atTop (2*B)] with n lo rp big
    have rat := (lt_div_iff₀ rp).mp lo
    exact_mod_cast (show (B:ℝ) ≤ k n by linarith [show (2:ℝ)*B ≤ r n by exact_mod_cast big])
  have quad (n : ℕ) (rp : 0 < (r n:ℝ)) : (r n:ℝ)*(h n)^2=(a n)^2 := by
    dsimp [h,a]; rw [div_pow,div_pow,Real.sq_sqrt rp.le]; field_simp
  have error : Tendsto (fun n => (r n:ℝ)*(dev (h n)-(h n)^2/2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => 4*(a n)^2*|h n|) atTop (𝓝 0) := by
      simpa [a] using ((center.pow 2).const_mul 4).mul hlim.abs
    apply Metric.tendsto_nhds.mpr
    intro e ep
    filter_upwards [ready,(hlim.abs).eventually_lt_const (by norm_num : |(0:ℝ)| < 1/2),hi.eventually_lt_const ep] with n rp hs he
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos rp]
    have b := mul_le_mul_of_nonneg_left (cubic hs.le) rp.le
    apply lt_of_le_of_lt b
    rw [←quad n rp] at he
    rw [pow_succ (|h n|) 2,sq_abs]; linarith only [he]
  have scaled : Tendsto (fun n => (r n:ℝ)*dev (h n)) atTop (𝓝 (D^2/2)) := by
    have q := error.add ((center.pow 2).div_const 2)
    rw [zero_add] at q
    apply q.congr'; filter_upwards [ready] with n rp
    change (r n:ℝ)*(dev (h n)-(h n)^2/2)+(a n)^2/2=_; rw [←quad n rp]; ring
  have slog := Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)
  have logs := slog.tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have rl := rel.log one_ne_zero
  have asym := (((logs.comp rlarge).sub (logs.comp kl)).sub (rl.const_mul (1/2))).sub scaled
  simp only [sub_self,Real.log_one,mul_zero,sub_zero,zero_sub] at asym
  have es := Real.continuous_exp.continuousAt.tendsto.comp asym
  apply es.congr'
  filter_upwards [rlarge.eventually_ge_atTop 1,kl.eventually_ge_atTop 1] with n rp kp
  dsimp only [Function.comp_apply,h]
  rw [←log_ratio (r n) (k n) rp kp,Real.exp_log (by unfold weight; positivity)]
end LatticePoissonGaussian

namespace LatticeFreeGaussian
open Filter Real LatticePoissonLocal LatticeFreeLocalLower LatticeFreeCenterLimit LatticeWordSlacks
open scoped Topology

private theorem factor (m u d l : ℕ) (len : u+d+l=4*m) :
    atom (4*m) ((u:ℤ)-d,2*(d:ℤ)-l)*(4*(m:ℝ))^(4*m) =
    ((4*m).factorial:ℝ)*(weight m u*weight m d*weight (2*m) l) := by
  rw [atom,LatticeFreeExact.exact_mass _ _ _ _ len.symm]
  have a := Nat.choose_mul_factorial_mul_factorial (show l≤4*m by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u≤u+d by omega)
  rw [show 4*m-l=u+d by omega] at a
  rw [show u+d-u=d by omega] at b
  have comb : ((4*m).choose l*(u+d).choose u)*(u.factorial*d.factorial*l.factorial)=(4*m).factorial := by rw [←a,←b]; ring
  rw [←comb]; unfold weight
  push_cast; rw [mul_pow (4:ℝ),mul_pow (2:ℝ),←len,pow_add (m:ℝ) (u+d) l,pow_add (m:ℝ) u d]
  field_simp <;> ring

theorem ratios (m u d l : ℕ) (hm : 0 < m) (len : u+d+l=4*m) :
    atom (4*m) ((u:ℤ)-d,2*(d:ℤ)-l)=atom (4*m) 0 *
      (weight m u/weight m m)*(weight m d/weight m m)*(weight (2*m) l/weight (2*m) (2*m)) := by
  have base := factor m m m (2*m) (by omega)
  have z : (((m:ℤ)-m),2*(m:ℤ)-(2*m:ℕ))=(0:Point) := by push_cast; ext <;> simp
  rw [z] at base
  have h := factor m u d l len
  have p : (4*(m:ℝ))^(4*m) ≠ 0 := by positivity
  have w1 : weight m m ≠ 0 := by unfold weight; positivity
  have w2 : weight (2*m) (2*m) ≠ 0 := by unfold weight; positivity
  apply (mul_left_inj' p).mp
  calc
    _ = _ := h
    _ = ((4*m).factorial:ℝ)*(weight m m*weight m m*weight (2*m) (2*m))*
        (weight m u/weight m m)*(weight m d/weight m m)*(weight (2*m) l/weight (2*m) (2*m)) := by field_simp
    _ = _ := by rw [←base]; ring

theorem counts {u d l : ℕ → ℕ} {U D L : ℝ} (len : ∀ᶠ n in atTop, u n+d n+l n=4*n)
    (hu : Tendsto (fun n => ((u n:ℝ)-n)/Real.sqrt n) atTop (𝓝 U))
    (hd : Tendsto (fun n => ((d n:ℝ)-n)/Real.sqrt n) atTop (𝓝 D))
    (hl : Tendsto (fun n => ((l n:ℝ)-(2*n:ℕ))/Real.sqrt (2*n:ℕ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) ((u n:ℤ)-d n,2*(d n:ℤ)-l n)) atTop
      (𝓝 (Real.exp (-(U^2+D^2+L^2)/2)/(Real.pi*Real.sqrt 2))) := by
  have double : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  have a := LatticePoissonGaussian.local_ratio (r:=id) tendsto_id hu
  have b := LatticePoissonGaussian.local_ratio (r:=id) tendsto_id hd
  have c := LatticePoissonGaussian.local_ratio double hl
  have h := ((center_limit.mul a).mul b).mul c
  have e : 1/(Real.pi*Real.sqrt 2)*Real.exp (-(U^2/2))*Real.exp (-(D^2/2))*Real.exp (-(L^2/2))=
      Real.exp (-(U^2+D^2+L^2)/2)/(Real.pi*Real.sqrt 2) := by
    rw [mul_assoc (1/_),←Real.exp_add,mul_assoc (1/_),←Real.exp_add]
    rw [show -(U^2/2)+-(D^2/2)+-(L^2/2)= -(U^2+D^2+L^2)/2 by ring]; ring
  rw [e] at h
  apply h.congr'
  filter_upwards [len,eventually_ge_atTop 1] with n hn large
  rw [ratios n _ _ _ large hn]; simp only [id_eq]; ring
end LatticeFreeGaussian

namespace LatticeFreeLocalLimit
open Filter Real LatticeFreeLocalLower LatticeFreeGaussian LatticeWordSlacks
open scoped Topology

noncomputable def density (i j : ℝ) := Real.exp (-(3*i^2+2*i*j+j^2)/8)/(Real.pi*Real.sqrt 2)

/-- Local limit on the full period-four displacement lattice, with independently moving coordinates. -/
theorem gaussian {i j : ℕ → ℤ} {ξ ζ : ℝ}
    (period : ∀ᶠ n in atTop, 4 ∣ j n-i n)
    (hi : Tendsto (fun n : ℕ => (i n:ℝ)/Real.sqrt n) atTop (𝓝 ξ))
    (hj : Tendsto (fun n : ℕ => (j n:ℝ)/Real.sqrt n) atTop (𝓝 ζ)) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) (i n,j n)) atTop (𝓝 (density ξ ζ)) := by
  let q (n : ℕ) := (j n-i n)/4
  let u (n : ℕ) := ((n:ℤ)+q n+i n).toNat
  let d (n : ℕ) := ((n:ℤ)+q n).toNat
  let l (n : ℕ) := (2*(n:ℤ)+2*q n-j n).toNat
  have sqr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have slow (f : ℕ → ℤ) {F : ℝ} (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 F)) :
      ∀ᶠ n : ℕ in atTop, -((n:ℤ)) ≤ 8*f n ∧ 8*f n ≤ (n:ℤ) := by
    have z := h.div_atTop sqr
    have s : Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 0) := by
      simpa only [div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)] using z
    filter_upwards [s.eventually_const_lt (by norm_num : -(1/8:ℝ) < 0),
        s.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),eventually_ge_atTop 1] with n a b np
    have p : 0 < (n:ℝ) := by exact_mod_cast np
    have s1 := (lt_div_iff₀ p).mp a
    have s2 := (div_lt_iff₀ p).mp b
    exact ⟨by exact_mod_cast (show -(n:ℝ) ≤ 8*f n by linarith),by exact_mod_cast (show 8*(f n:ℝ) ≤ n by linarith)⟩
  have data : ∀ᶠ n in atTop, u n+d n+l n=4*n ∧ (u n:ℤ)-d n=i n ∧ 2*(d n:ℤ)-l n=j n ∧
      4*((u n:ℤ)-n)=3*i n+j n ∧ 4*((d n:ℤ)-n)=j n-i n ∧ 2*((l n:ℤ)-2*n)= -(i n+j n) := by
    filter_upwards [slow i hi,slow j hj,period] with n a b h
    obtain ⟨w,hw⟩ := h
    have eq : q n=w := by dsimp [q]; omega
    have U : (u n:ℤ)=n+q n+i n := Int.toNat_of_nonneg (by omega)
    have D : (d n:ℤ)=n+q n := Int.toNat_of_nonneg (by omega)
    have L : (l n:ℤ)=2*n+2*q n-j n := Int.toNat_of_nonneg (by omega)
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have up : Tendsto (fun n : ℕ => ((u n:ℝ)-n)/Real.sqrt n) atTop (𝓝 ((3*ξ+ζ)/4)) := by
    apply (((hi.const_mul 3).add hj).div_const 4).congr'
    filter_upwards [data] with n h
    have eq : 4*((u n:ℝ)-n)=3*i n+j n := by exact_mod_cast h.2.2.2.1
    change (3*((i n:ℝ)/Real.sqrt n)+(j n:ℝ)/Real.sqrt n)/4=_
    rw [←mul_div_assoc,←add_div,←eq]; ring
  have dn : Tendsto (fun n : ℕ => ((d n:ℝ)-n)/Real.sqrt n) atTop (𝓝 ((ζ-ξ)/4)) := by
    apply ((hj.sub hi).div_const 4).congr'
    filter_upwards [data] with n h
    have eq : 4*((d n:ℝ)-n)=(j n:ℝ)-i n := by exact_mod_cast h.2.2.2.2.1
    change ((j n:ℝ)/Real.sqrt n-(i n:ℝ)/Real.sqrt n)/4=_
    rw [←sub_div,←eq]; ring
  have lt : Tendsto (fun n : ℕ => ((l n:ℝ)-(2*n:ℕ))/Real.sqrt (2*n:ℕ)) atTop (𝓝 (-(ξ+ζ)/(2*Real.sqrt 2))) := by
    apply ((hi.add hj).neg.div_const (2*Real.sqrt 2)).congr'
    filter_upwards [data] with n h
    have eq : 2*((l n:ℝ)-2*n)= -((i n:ℝ)+j n) := by exact_mod_cast h.2.2.2.2.2
    change -((i n:ℝ)/Real.sqrt n+(j n:ℝ)/Real.sqrt n)/(2*Real.sqrt 2)=_
    rw [←add_div,←neg_div,←eq]; push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring
  have lim := counts (data.mono (fun n h => h.1)) up dn lt
  have expo : -(((3*ξ+ζ)/4)^2+((ζ-ξ)/4)^2+(-(ξ+ζ)/(2*Real.sqrt 2))^2)/2= -(3*ξ^2+2*ξ*ζ+ζ^2)/8 := by
    rw [div_pow (-(ξ+ζ)),mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  rw [expo] at lim
  apply lim.congr'
  filter_upwards [data] with n h; rw [h.2.1,h.2.2.1]
end LatticeFreeLocalLimit

namespace LatticeGaussianInterior
open Real Filter LatticeFreeLocalLower LatticeFreeLocalLimit LatticeBridgeSplit LatticeWallExit
open LatticeWordSlacks LatticeDualKernel LatticeWordExpectation
open scoped Topology

theorem dominated (n : ℕ) (x y : Point) : transition false x y (4*n) ≤ atom (4*n) (y-x) := by
  classical
  rw [forward,atom]
  apply mono; intro w hw; unfold kept; split_ifs <;> aesop

theorem error_bound {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (ap : 0 < A) (x y : Point)
    (hx : A*Real.sqrt m ≤ (x.1:ℝ)) (hx' : A*Real.sqrt m ≤ (x.2:ℝ))
    (hy : A*Real.sqrt m ≤ (y.1:ℝ)) (hy' : A*Real.sqrt m ≤ (y.2:ℝ)) :
    (m:ℝ)*(atom (4*m) (y-x)-transition false x y (4*m)) ≤ 16/A^2 := by
  let a := m/2
  let b := m-a
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [a,b]; omega
  have sum : a+b=m := by dsimp [a,b]; omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have wall {k j : ℕ} (hk : k ≤ m) (hj : m ≤ 3*j+1) (r : Bool) (z : Point)
      (h1 : A*Real.sqrt m ≤ (z.1:ℝ)) (h2 : A*Real.sqrt m ≤ (z.2:ℝ)) :
      avg (4*k) (loss r z)/(3*j+1) ≤ 8/(A^2*m) := by
    have e := from_interior (by positivity : 0 ≤ A*Real.sqrt m) r z h1 h2 (4*k)
    rw [mul_pow,Real.sq_sqrt mp.le] at e
    push_cast at e
    have bound : (A^2*(m:ℝ))*avg (4*k) (loss r z) ≤ 8*m := by
      have kr : (k:ℝ) ≤ m := by exact_mod_cast hk
      linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have jr : (m:ℝ) ≤ 3*j+1 := by exact_mod_cast hj
    linarith only [bound,jr]
  have e := LatticeBridgeSplit.split a b ha hb x y
  rw [sum] at e
  have w1 := wall (k:=a) (j:=b) (by omega) (by dsimp [b,a]; omega) false x hx hx'
  have w2 := wall (k:=b) (j:=a) (by omega) (by dsimp [a]; omega) true y hy hy'
  rw [forward]
  have er : atom (4*m) (y-x)-avg (4*m) (kept x (y-x)) ≤ 16/(A^2*(m:ℝ)) := by
    rw [show (16:ℝ)/(A^2*m)=8/(A^2*m)+8/(A^2*m) by ring]
    linarith only [e,w1,w2]
  have eq : (m:ℝ)*(16/(A^2*(m:ℝ)))=16/A^2 := by field_simp
  rw [←eq]
  exact mul_le_mul_of_nonneg_left er mp.le

def escapes (x : ℕ → Point) : Prop := ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
  A*Real.sqrt n ≤ ((x n).1:ℝ) ∧ A*Real.sqrt n ≤ ((x n).2:ℝ)

theorem deep_limit (x y : ℕ → Point) (ex : escapes x) (ey : escapes y) {ξ ζ : ℝ}
    (period : ∀ᶠ n in atTop, 4 ∣ (y n-x n).2-(y n-x n).1)
    (hi : Tendsto (fun n : ℕ => ((y n-x n).1:ℝ)/Real.sqrt n) atTop (𝓝 ξ))
    (hj : Tendsto (fun n : ℕ => ((y n-x n).2:ℝ)/Real.sqrt n) atTop (𝓝 ζ)) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density ξ ζ)) := by
  have free := gaussian period hi hj
  have err : Tendsto (fun n : ℕ => (n:ℝ)*(atom (4*n) (y n-x n)-transition false (x n) (y n) (4*n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let A := Real.sqrt (32/ε)
    have ap : 0 < A := by dsimp [A]; positivity
    have eq : A^2=32/ε := Real.sq_sqrt (by positivity)
    have less : 16/A^2 < ε := by rw [eq]; field_simp; linarith
    filter_upwards [ex A ap,ey A ap,eventually_ge_atTop 2] with n h k hn
    have e := error_bound hn ap _ _ h.1 h.2 k.1 k.2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (dominated ..)))]
    exact e.trans_lt less
  have z := free.sub err
  rw [sub_zero] at z
  apply z.congr; intro n
  change (n:ℝ)*atom (4*n) ((y n-x n).1,(y n-x n).2)-_ = _
  rw [Prod.mk.eta]; ring
end LatticeGaussianInterior

namespace LatticeDomainKernel
open LatticeWordSlacks (Point Word shift shift_append)
open LatticeWordExpectation LatticeStripStop LatticeTiltBarrier LatticeWordSurvival

def safe (A : Point → Prop) (x : Point) (w : Word) := ∀ k ≤ w.length,A (x+shift (w.take k))
noncomputable def indicator (A : Point → Prop) (x y : Point) (w : Word) : ℝ := by
  classical exact if safe A x w ∧ x+shift w=y then 1 else 0

theorem safe_cons (A : Point → Prop) (x : Point) (i : Fin 3) (w : Word) :
    safe A x (i::w) ↔ A x ∧ safe A (x+shift [i]) w := by
  have nil : shift []=0 := by decide
  constructor
  · intro p; refine ⟨by simpa [nil] using p 0 (by simp),?_⟩
    intro k hk
    have s := p (k+1) (by simp [hk])
    change A (x+shift ([i]++w.take k)) at s
    rwa [shift_append,←add_assoc] at s
  · rintro ⟨p,q⟩ k h
    cases k with
    | zero => simpa [nil] using p
    | succ k =>
      change A (x+shift ([i]++w.take k))
      rw [shift_append,←add_assoc]
      exact q k (by simpa using h)

theorem as_power (A : Point → Prop) [DecidablePred A] (x y : Point) (n : ℕ) :
    avg n (indicator A x y)=power A false (fun z => if z=y ∧ A z then 1 else 0) n x := by
  classical
  have nil : shift []=0 := by decide
  induction n generalizing x with
  | zero =>
    simp [avg,indicator,safe,power,nil,and_comm]
  | succ n ih =>
    have cons (i : Fin 3) (w : Word) : indicator A x y (i::w)=
        if A x then indicator A (x+shift [i]) y w else 0 := by
      have e : shift (i::w)=shift [i]+shift w := shift_append [i] w
      by_cases h : A x <;> simp [indicator,safe_cons,h,e,add_assoc]
    rw [power]
    by_cases h : A x
    · simp only [avg,cons,h,if_true,ih]
      have u : shift [0]=(1,0) := by decide
      have d : shift [1]=(-1,2) := by decide
      have l : shift [2]=(0,-1) := by decide
      rcases x with ⟨i,j⟩
      simp [free,sign,u,d,l,Prod.mk_add_mk,sub_eq_add_neg]
    · simp [avg,cons,h,LatticeWallExit.constant]

theorem quadrant (n : ℕ) (x y : Point) : avg n (indicator good x y)=LatticeDualKernel.transition false x y n := by
  classical
  unfold LatticeDualKernel.transition
  congr 1
end LatticeDomainKernel

namespace LatticeHalfplaneImage
open LatticeWordSlacks LatticeWordExpectation LatticeFreeLocalLower LatticeTiltBarrier LatticeStripStop

def mirror (x : Point) : Point := (-x.1-2,x.2+2*(x.1+1))
def inside (x : Point) : Prop := 0 ≤ x.1
instance (x : Point) : Decidable (inside x) := inferInstanceAs (Decidable (0 ≤ x.1))
noncomputable def freeK (n : ℕ) (x y : Point) := atom n (y-x)
noncomputable def halfK (n : ℕ) (x y : Point) :=
  power inside false (fun z => if z=y ∧ inside z then 1 else 0) n x

private theorem free_step (n : ℕ) (x y : Point) :
    freeK (n+1) x y=free false (fun z => freeK n z y) x := by
  let u : Point := (1,0)
  let d : Point := (-1,2)
  let l : Point := (0,-1)
  have dec (k : Fin 3) (w : Word) : shift (k::w)=y-x ↔ shift w=y-(x+shift [k]) := by
    rw [show k::w=[k]++w by rfl,shift_append]
    constructor <;> intro h
    · rw [show y-(x+shift [k])=(y-x)-shift [k] by abel,←h]; abel
    · rw [h]; abel
  have e (k : Fin 3) : (fun w => if shift (k::w)=y-x then (1:ℝ) else 0)=
      (fun w => if shift w=y-(x+shift [k]) then (1:ℝ) else 0) := by funext w; simp only [dec]
  have u0 : shift [0]=u := by decide
  have d0 : shift [1]=d := by decide
  have l0 : shift [2]=l := by decide
  have eu : x+u=(x.1+1,x.2) := by ext <;> simp [u]
  have ed : x+d=(x.1-1,x.2+2) := by ext <;> simp [d]; ring
  have el : x+l=(x.1,x.2-1) := by ext <;> simp [l]; ring
  change avg n (fun w => if shift (0::w)=y-x then (1:ℝ) else 0)/4+
    avg n (fun w => if shift (1::w)=y-x then (1:ℝ) else 0)/4+
    avg n (fun w => if shift (2::w)=y-x then (1:ℝ) else 0)/2=_
  rw [e,e,e,u0,d0,l0,eu,ed,el]
  simp [free,sign,freeK,atom]

theorem image (n : ℕ) (x y : Point) (hx : -1 ≤ x.1) (hy : 0 ≤ y.1) :
    halfK n x y=freeK n x y-freeK n (mirror x) y := by
  induction n generalizing x with
  | zero =>
    have a : y-x=0 ↔ x=y := by rw [sub_eq_zero,eq_comm]
    have b : y-mirror x≠0 := by
      intro eq
      have e := congrArg Prod.fst (sub_eq_zero.mp eq)
      change y.1= -x.1-2 at e
      omega
    have nil : shift []=0 := by decide
    by_cases h : x=y
    · subst y; simp [halfK,power,freeK,atom,avg,nil,Ne.symm b,inside,hy]
    · simp [halfK,power,freeK,atom,avg,nil,Ne.symm b,Ne.symm (mt a.mp h),h]
  | succ n ih =>
    by_cases h : 0 ≤ x.1
    · change (if inside x then free false (fun z => halfK n z y) x else 0)=_
      rw [if_pos (show inside x from h),free_step,free_step]
      have u := ih (x.1+1,x.2) (by dsimp; omega)
      have d := ih (x.1-1,x.2+2) (by dsimp; omega)
      have l := ih (x.1,x.2-1) (by dsimp; omega)
      change free false (fun z => halfK n z y) x=_
      simp only [free,sign,Bool.false_eq_true,if_false,mul_one] at *
      rw [u,d,l]
      simp only [mirror]
      ring_nf
    · have eq : mirror x=x := by ext <;> simp [mirror] <;> omega
      rw [eq,sub_self]; change (if inside x then _ else 0)=0; rw [if_neg (show ¬inside x from h)]
end LatticeHalfplaneImage

namespace LatticeHalfplaneGaussian
open Real Filter LatticeHalfplaneImage LatticeFreeLocalLimit LatticeFreeLocalLower LatticeWordSlacks
open scoped Topology

theorem gaussian (x y : ℕ → Point) {ξ ζ A : ℝ}
    (inX : ∀ᶠ n in atTop,0 ≤ (x n).1) (inY : ∀ᶠ n in atTop,0 ≤ (y n).1)
    (period : ∀ᶠ n in atTop,4 ∣ (y n-x n).2-(y n-x n).1)
    (first : Tendsto (fun n : ℕ => ((y n-x n).1:ℝ)/Real.sqrt n) atTop (𝓝 ξ))
    (second : Tendsto (fun n : ℕ => ((y n-x n).2:ℝ)/Real.sqrt n) atTop (𝓝 ζ))
    (start : Tendsto (fun n : ℕ => ((x n).1:ℝ)/Real.sqrt n) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ)*halfK (4*n) (x n) (y n)) atTop
      (𝓝 (density ξ ζ-density (ξ+2*A) (ζ-2*A))) := by
  have base := LatticeFreeLocalLimit.gaussian period first second
  have sr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have unit : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop sr
  have a := (start.add unit).const_mul 2
  rw [add_zero] at a
  have im1 : Tendsto (fun n : ℕ => ((y n-mirror (x n)).1:ℝ)/Real.sqrt n) atTop (𝓝 (ξ+2*A)) := by
    apply (first.add a).congr; intro n
    simp [mirror]; ring
  have im2 : Tendsto (fun n : ℕ => ((y n-mirror (x n)).2:ℝ)/Real.sqrt n) atTop (𝓝 (ζ-2*A)) := by
    apply (second.sub a).congr; intro n
    simp [mirror]; ring
  have per : ∀ᶠ n in atTop,4 ∣ (y n-mirror (x n)).2-(y n-mirror (x n)).1 := by
    filter_upwards [period] with n h; obtain ⟨q,hq⟩ := h
    refine ⟨q-(x n).1-1,?_⟩
    simp only [Prod.snd_sub,Prod.fst_sub,mirror] at *; omega
  apply (base.sub (LatticeFreeLocalLimit.gaussian per im1 im2)).congr'
  filter_upwards [inX,inY] with n hx hy
  rw [image (4*n) _ _ (by omega) hy]; unfold freeK
  simp only [Prod.mk.eta]; ring
end LatticeHalfplaneGaussian

namespace LatticeWallLocalLimit
open Real Filter LatticeHalfplaneImage LatticeFreeLocalLower LatticeFreeLocalLimit LatticeWordSlacks
open scoped Topology

theorem ballot_ratio (t u d l : ℕ) (len : t=u+(d+1)+l) (b : ℤ) (y : Point)
    (hy : 0 ≤ y.1) (first : y.1=(u:ℤ)-(d+1)) (second : y.2-b=2*((d:ℤ)+1)-l) :
    halfK t (0,b) y=((y.1:ℝ)+1)/(u+1)*freeK t (0,b) y := by
  have actual : y-((0,b):Point)=((u:ℤ)-((d+1:ℕ):ℤ),2*((d+1:ℕ):ℤ)-l) := by ext <;> dsimp <;> push_cast <;> omega
  have mirrored : y-mirror (0,b)=((u+1:ℕ)-(d:ℤ),2*(d:ℤ)-l) := by ext <;> dsimp [mirror] <;> push_cast <;> omega
  have a := LatticeFreeExact.exact_mass t u (d+1) l len
  have c := LatticeFreeExact.exact_mass t (u+1) d l (by omega)
  have choose := Nat.choose_succ_right_eq (u+d+1) u
  rw [show u+d+1-u=d+1 by omega] at choose
  have cc : (((u+d+1).choose (u+1):ℕ):ℝ)*((u:ℝ)+1)=((u+d+1).choose u:ℝ)*((d:ℝ)+1) := by exact_mod_cast choose
  have fr : (y.1:ℝ)=(u:ℝ)-(d+1) := by exact_mod_cast first
  change atom t _=_ at a c
  rw [image t (0,b) y (by norm_num) hy]
  simp only [freeK,actual,mirrored,a,c,show u+(d+1)=u+d+1 by omega,show u+1+d=u+d+1 by omega]
  push_cast; rw [fr]; field_simp
  linear_combination (norm := ring) -(t.choose l:ℝ)*cc

/-- At a fixed legal endpoint the half-plane transition from a point on its wall is exactly of order n^-2. -/
theorem fixed (b : ℤ) (y : Point) (hy : 0 ≤ y.1) (period : 4 ∣ (y.2-b)-y.1) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*halfK (4*n) (0,b) y) atTop (𝓝 (((y.1:ℝ)+1)/(Real.pi*Real.sqrt 2))) := by
  obtain ⟨q,hq⟩ := period
  let u (n : ℕ) := ((n:ℤ)+q+y.1).toNat
  let d (n : ℕ) := ((n:ℤ)+q-1).toNat
  let l (n : ℕ) := (2*(n:ℤ)+2*q-(y.2-b)).toNat
  have data : ∀ᶠ n : ℕ in atTop, (u n:ℤ)=n+q+y.1 ∧ (d n:ℤ)=n+q-1 ∧ (l n:ℤ)=2*(n:ℤ)+2*q-(y.2-b) := by
    filter_upwards [eventually_ge_atTop (q.natAbs+(y.2-b).natAbs+2)] with n hn
    have ca : -q ≤ (q.natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    have cb : (y.2-b) ≤ ((y.2-b).natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    exact ⟨Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)⟩
  have rel : ∀ᶠ n in atTop, halfK (4*n) (0,b) y=((y.1:ℝ)+1)/(u n+1)*freeK (4*n) (0,b) y := by
    filter_upwards [data] with n h
    exact ballot_ratio _ _ (d n) (l n) (by omega) _ _ hy (by omega) (by omega)
  have sr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have cn (j : ℤ) : Tendsto (fun n : ℕ => (j:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sr
  have g := gaussian (Eventually.of_forall (fun _ => dvd_iff_exists_eq_mul_right.mpr ⟨q,hq⟩)) (cn y.1) (cn (y.2-b))
  have gz : Tendsto (fun n : ℕ => (n:ℝ)*freeK (4*n) (0,b) y) atTop (𝓝 (1/(Real.pi*Real.sqrt 2))) := by
    simpa [freeK,density,Prod.sub_def] using g
  have root : Tendsto (fun n : ℕ => (q+y.1+1:ℤ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have gt : Tendsto (fun n : ℕ => (n:ℝ)/((u n:ℝ)+1)) atTop (𝓝 1) := by
    have p := ((tendsto_const_nhds (x:=(1:ℝ))).add root).inv₀ (by norm_num : (1:ℝ)+0 ≠ 0)
    simp only [add_zero,inv_one] at p
    apply p.congr'
    filter_upwards [data,eventually_ge_atTop 1] with n h hn
    have r : (u n:ℝ)=n+(q:ℝ)+y.1 := by exact_mod_cast h.1
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [r]; push_cast; field_simp; ring
  have result := ((gz.mul gt).const_mul ((y.1:ℝ)+1))
  simp only [mul_one] at result
  convert result.congr' (f₂:=fun n : ℕ => (n:ℝ)^2*halfK (4*n) (0,b) y) (by
    filter_upwards [rel] with n eq; rw [eq]; ring) using 2 <;> ring
end LatticeWallLocalLimit

namespace LatticeOneWallApprox
open Real Filter
open LatticeWordSlacks (Word Point shift)
open LatticeWordExpectation LatticeDomainKernel LatticeHalfplaneImage LatticeDualKernel LatticeFreeLocalLower
open LatticeTiltBarrier (good)
open scoped Topology

private theorem sub_avg (n : ℕ) (f g : Word → ℝ) :
    avg n (fun w => f w-g w)=avg n f-avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem half_dominates (n : ℕ) (x y : Point) : transition false x y n ≤ halfK n x y := by
  classical
  rw [←quadrant,halfK,←as_power]
  apply mono; intro w _
  have m (h : safe good x w) : safe inside x w := fun k hk => (h k hk).1
  unfold indicator
  split_ifs <;> norm_num <;> tauto

theorem shift_loss (n : ℕ) (x y : Point) (k : ℤ) :
    halfK n x y-transition false x y n ≤ atom n (y-x)-transition false (x+(k,0)) (y+(k,0)) n := by
  classical
  rw [←quadrant,←quadrant,halfK,←as_power,atom,←sub_avg,←sub_avg]
  apply mono; intro w _
  have endp : x+shift w=y ↔ shift w=y-x := by constructor <;> intro e
                                              · rw [←e]; abel
                                              · rw [e]; abel
  have trans : x+(k,0)+shift w=y+(k,0) ↔ x+shift w=y := by
    rw [show x+(k,0)+shift w=(x+shift w)+(k,0) by abel,add_left_inj]
  have both (a : safe inside x w) (b : safe good (x+(k,0)) w) : safe good x w := by
    intro j hj
    exact ⟨a j hj,by simpa using (b j hj).2⟩
  unfold indicator
  simp only [trans,endp]
  split_ifs <;> norm_num <;> tauto

theorem approximate {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (ap : 0 < A) (x y : Point)
    (hx : A*Real.sqrt m ≤ (x.2:ℝ)) (hy : A*Real.sqrt m ≤ (y.2:ℝ)) :
    (m:ℝ)*(halfK (4*m) x y-transition false x y (4*m)) ≤ 16/A^2 := by
  obtain ⟨k,hk⟩ := exists_int_ge (A*Real.sqrt m - min (x.1:ℝ) (y.1:ℝ))
  have e := LatticeGaussianInterior.error_bound hm ap (x+(k,0)) (y+(k,0))
    (by simp; linarith [min_le_left (x.1:ℝ) (y.1:ℝ)]) (by simpa using hx)
    (by simp; linarith [min_le_right (x.1:ℝ) (y.1:ℝ)]) (by simpa using hy)
  rw [show y+(k,0)-(x+(k,0))=y-x by abel] at e
  exact (mul_le_mul_of_nonneg_left (shift_loss _ _ _ k) (Nat.cast_nonneg m)).trans e

theorem one_wall (x y : ℕ → Point) {ξ ζ A : ℝ}
    (inX : ∀ᶠ n in atTop,0 ≤ (x n).1) (inY : ∀ᶠ n in atTop,0 ≤ (y n).1)
    (far : ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop,B*Real.sqrt n ≤ ((x n).2:ℝ) ∧ B*Real.sqrt n ≤ ((y n).2:ℝ))
    (period : ∀ᶠ n in atTop,4 ∣ (y n-x n).2-(y n-x n).1)
    (first : Tendsto (fun n : ℕ => ((y n-x n).1:ℝ)/Real.sqrt n) atTop (𝓝 ξ))
    (second : Tendsto (fun n : ℕ => ((y n-x n).2:ℝ)/Real.sqrt n) atTop (𝓝 ζ))
    (start : Tendsto (fun n : ℕ => ((x n).1:ℝ)/Real.sqrt n) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop
      (𝓝 (LatticeFreeLocalLimit.density ξ ζ-LatticeFreeLocalLimit.density (ξ+2*A) (ζ-2*A))) := by
  have main := LatticeHalfplaneGaussian.gaussian x y inX inY period first second start
  have loss : Tendsto (fun n : ℕ => (n:ℝ)*(halfK (4*n) (x n) (y n)-transition false (x n) (y n) (4*n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let B := Real.sqrt (32/ε)
    have bp : 0 < B := by dsimp [B]; positivity
    have eq : B^2=32/ε := Real.sq_sqrt (by positivity)
    have small : 16/B^2 < ε := by rw [eq]; field_simp; linarith
    filter_upwards [far B bp,eventually_ge_atTop 2] with n h hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (half_dominates ..)))]
    exact (approximate hn bp _ _ h.1 h.2).trans_lt small
  have r := main.sub loss
  rw [sub_zero] at r
  apply r.congr; intro n; ring
end LatticeOneWallApprox

#print axioms LatticeFreeLocalLimit.gaussian
#print axioms LatticeGaussianInterior.deep_limit
#print axioms LatticeHalfplaneImage.image
#print axioms LatticeWallLocalLimit.fixed
#print axioms LatticeOneWallApprox.one_wall
