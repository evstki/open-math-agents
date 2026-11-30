import A361190PositiveHarmonic

namespace LatticeDualBarrier
open LatticeWalkGreen

noncomputable def R (f : LatticeWalkGreen.Field) (x : Site) : ℝ :=
  (if x.1=0 then 0 else f (x.1-1,x.2))/4 +
  (if 2≤x.2 then f (x.1+1,x.2-2) else 0)/4 + f (x.1,x.2+1)/2

def B (a b s : ℝ) := barrier a b + a^2*(1-s)
noncomputable def Vdual (x : Site) := B ((x.1:ℝ)+1) ((x.2:ℝ)+2) ((1/2:ℝ)^(x.2+2))
noncomputable def Wdual (x : Site) := (x.1:ℝ)+1+((x.2:ℝ)+2)/2-1+
    (1/2:ℝ)^(x.2+2)*(((x.1:ℝ)+1)^2/2+3*((x.1:ℝ)+1)/2+5/4)

theorem unrestricted (a b s : ℝ) :
    B a b s - (B (a-1) b s/4+B (a+1) (b-2) (4*s)/4+B a (b+1) (s/2)/2) =
      a+b/2-1+s*(a^2/2+3*a/2+5/4) := by unfold B barrier; ring

theorem B_nonneg {a b s : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : s≤1) : 0≤B a b s := by
  unfold B barrier
  positivity [sub_nonneg.mpr hs]

theorem loss (x : Site) : Wdual x+R Vdual x ≤ Vdual x := by
  rcases x with ⟨i,j⟩
  let a := (i:ℝ)+1
  let b := (j:ℝ)+2
  let s := (1/2:ℝ)^(j+2)
  have a0 : 0 ≤ a+1 := by dsimp [a]; positivity
  have u := unrestricted a b s
  have west : (if i=0 then 0 else Vdual (i-1,j)) ≤ B (a-1) b s := by
    cases i with
    | zero => simp [a,B,barrier]
    | succ i => simp [Vdual,a,b,s]
  have down : (if 2≤j then Vdual (i+1,j-2) else 0) ≤ B (a+1) (b-2) (4*s) := by
    cases j with
    | zero => simp [b,s]; apply B_nonneg <;> first | exact a0 | norm_num
    | succ j =>
      cases j with
      | zero => norm_num [b,s]; apply B_nonneg <;> first | exact a0 | norm_num
      | succ j =>
        simp [Vdual,a,b,s,pow_succ]
        apply le_of_eq
        congr 1 <;> ring
  have north : Vdual (i,j+1)=B a (b+1) (s/2) := by
    unfold Vdual; dsimp [a,b,s]; push_cast
    rw [show j+1+2=j+2+1 by omega,pow_succ]
    congr 1 <;> ring
  change _ + ((if i=0 then 0 else Vdual (i-1,j))/4+
    (if 2≤j then Vdual (i+1,j-2) else 0)/4+Vdual (i,j+1)/2)≤B a b s
  change (a+b/2-1+s*(a^2/2+3*a/2+5/4)) + _ ≤ _
  rw [north]
  linarith only [u,west,down]
end LatticeDualBarrier

namespace LatticeDualCoordinates
open LatticeHarmonicProfile LatticeDiscreteProfile

noncomputable def parityTerm (j : ℕ) : ℝ := (-1/2:ℝ)^j
noncomputable def ordinate (j : ℕ) : ℝ := j+4/3+parityTerm j/6
noncomputable def reverseSouth (j : ℕ) := if 2≤j then ordinate (j-2) else 0

theorem parity_abs (j : ℕ) : |parityTerm j| = (1/2:ℝ)^j := by unfold parityTerm; rw [abs_pow]; congr 1; norm_num
theorem parity_le (j : ℕ) : |parityTerm j| ≤ 1 := by rw [parity_abs]; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem ordinate_pos (j : ℕ) : (j:ℝ)+1 ≤ ordinate j := by
  have h := (abs_le.mp (parity_le j)).1
  unfold ordinate; linarith

theorem north_diff (j : ℕ) : ordinate (j+1)-ordinate j=1-parityTerm j/4 := by
  unfold ordinate parityTerm; rw [pow_succ]; push_cast; ring

theorem south_diff (j : ℕ) : reverseSouth j-ordinate j= -2+parityTerm j/2 := by
  cases j with
  | zero => norm_num [reverseSouth,ordinate,parityTerm]
  | succ j =>
    cases j with
    | zero => norm_num [reverseSouth,ordinate,parityTerm]
    | succ j => simp [reverseSouth,ordinate,parityTerm,pow_succ]; ring

theorem mean_ordinate (j : ℕ) : (reverseSouth j-ordinate j)/4+(ordinate (j+1)-ordinate j)/2=0 := by
  rw [north_diff,south_diff]; ring

noncomputable def revDown (s : ℝ) : ℂ := -down+s/4
noncomputable def revLeft (s : ℝ) : ℂ := -leftStep-s/8
noncomputable def second (s : ℝ) : ℂ := (s:ℂ)*((leftStep-down)/8+3*s/128)

private theorem ideal : up+down+2*leftStep=0 ∧ up^2+down^2+2*leftStep^2=0 := by
  constructor <;> apply Complex.ext <;>
    simp [up,down,leftStep,point,sq,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem corrected_moments (s : ℝ) :
    (-up)/4+revDown s/4+revLeft s/2=0 ∧
    (-up)^2/4+(revDown s)^2/4+(revLeft s)^2/2=second s := by
  unfold revDown revLeft second
  constructor
  · linear_combination (-1/4:ℂ)*ideal.1
  · linear_combination (1/4:ℂ)*ideal.2

theorem second_bound (j : ℕ) :
    ‖second (parityTerm j)‖ ≤ (1/2:ℝ)^j*(‖leftStep-down‖/8+3/128) := by
  unfold second
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,parity_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  linarith only [parity_le j]
end LatticeDualCoordinates

namespace LatticeDualGreen
open Filter Finset LatticeWalkGreen LatticeDualBarrier
open scoped Topology
abbrev F := LatticeWalkGreen.Field

/-- A summable Green correction from a nonnegative barrier and a bound on one-step drift. -/
theorem green_limit {ι : Type*} (Q : Module.End ℝ (ι → ℝ)) (mono : Monotone Q)
    (cont : ∀ (f : ℕ → ι → ℝ) (v : ι → ℝ), (∀ x,Tendsto (fun n => f n x) atTop (𝓝 (v x))) →
      ∀ x,Tendsto (fun n => Q (f n) x) atTop (𝓝 (Q v x)))
    (V W u : ι → ℝ) (hV : 0 ≤ V) (hW : 0 ≤ W) (loss : W+Q V ≤ V)
    {D : ℝ} (hD : 0 ≤ D) (drift : ∀ x, |Q u x-u x| ≤ D*W x) :
    ∃ H : ι → ℝ, (∀ x,Tendsto (fun n : ℕ => (Q^n) u x) atTop (𝓝 (H x))) ∧
      Q H=H ∧ (∀ x, |H x-u x| ≤ D*V x) := by
  have powmono (n : ℕ) : Monotone ((Q^n) : Module.End ℝ (ι → ℝ)) := by
    induction n with
    | zero => intro f g h; simpa using h
    | succ n ih => rw [pow_succ']; exact mono.comp ih
  have positive (n : ℕ) {f : ι → ℝ} (hf : 0 ≤ f) : 0 ≤ (Q^n) f := by
    simpa using (powmono n hf)
  have finite (n x) : (∑ k ∈ range n, (Q^k) W x) + (Q^n) V x ≤ V x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := powmono n loss x
      rw [map_add,Pi.add_apply] at step
      rw [sum_range_succ,pow_succ]
      change _ + (Q^n) (Q V) x ≤ _
      linarith
  have green (x) : Summable (fun n : ℕ => (Q^n) W x) ∧ (∑' n : ℕ,(Q^n) W x) ≤ V x := by
    have up (n) : ∑ k ∈ range n,(Q^k) W x ≤ V x := (le_add_of_nonneg_right (show 0 ≤ (Q^n) V x from positive n hV x)).trans (finite n x)
    have sum := summable_of_sum_range_le (fun n => positive n hW x) up
    exact ⟨sum,le_of_tendsto' sum.hasSum.tendsto_sum_nat up⟩
  let d := Q u-u
  have bounds (n : ℕ) (x : ι) : ‖(Q^n) d x‖ ≤ D*((Q^n) W x) := by
    have hi := powmono n (a:=d) (b:=D • W) (fun y => (abs_le.mp (drift y)).2) x
    have lo := powmono n (a:=(-D) • W) (b:=d) (fun y => by
      change -D*W y ≤ Q u y-u y
      linarith only [(abs_le.mp (drift y)).1]) x
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hi lo
    exact abs_le.mpr ⟨by linarith,hi⟩
  have sm (x) := ((green x).1.mul_left D).of_norm_bounded (fun n => bounds n x)
  have telesc (n : ℕ) (x) : (Q^n) u x = u x+∑ k ∈ range n,(Q^k) d x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : (Q^n) d x=(Q^n) (Q u) x-(Q^n) u x := by simp [d]
      rw [pow_succ,sum_range_succ]
      change (Q^n) (Q u) x = _
      linarith
  let H := fun x => u x+∑' n : ℕ,(Q^n) d x
  have lim (x) : Tendsto (fun n : ℕ => (Q^n) u x) atTop (𝓝 (H x)) := by
    simp_rw [telesc]; exact tendsto_const_nhds.add (sm x).hasSum.tendsto_sum_nat
  refine ⟨H,lim,?_,?_⟩
  · funext x
    apply tendsto_nhds_unique (cont (fun n => (Q^n) u) H lim x)
    simpa only [Function.comp_def,pow_succ',Module.End.mul_apply] using (lim x).comp (tendsto_add_atTop_nat 1)
  · intro x
    dsimp only [H]; rw [add_sub_cancel_left]
    have S := (green x).1.mul_left D
    have N : Summable (fun n : ℕ => ‖(Q^n) d x‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bounds n x) S
    calc
      _ ≤ _ := (norm_tsum_le_tsum_norm N).trans (N.tsum_le_tsum (fun n => bounds n x) S)
      _ = D*∑' n : ℕ,(Q^n) W x := ((green x).1.hasSum.mul_left D).tsum_eq
      _ ≤ _ := mul_le_mul_of_nonneg_left (green x).2 hD

noncomputable def op : Module.End ℝ F where
  toFun := R
  map_add' _ _ := by funext x; dsimp [R]; split_ifs <;> ring
  map_smul' _ _ := by funext x; dsimp [R]; split_ifs <;> ring

theorem monotone_op : Monotone op := by
  intro f g h x
  change R f x ≤ R g x
  unfold R; split_ifs <;> gcongr <;> apply h

theorem continual (f : ℕ → F) (v : F) (lim : ∀ x,Tendsto (fun n => f n x) atTop (𝓝 (v x))) (x) :
    Tendsto (fun n => op (f n) x) atTop (𝓝 (op v x)) := by
  dsimp [op,R]; split_ifs <;> apply_rules [Filter.Tendsto.add,Filter.Tendsto.div_const,lim,tendsto_const_nhds]

theorem barrier_nn (x : Site) : 0 ≤ Vdual x := B_nonneg (by positivity) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
theorem cost_one (x : Site) : 1 ≤ Wdual x := by
  unfold Wdual
  have a : 0 ≤ (x.1:ℝ) := Nat.cast_nonneg _
  have b : 0 ≤ (x.2:ℝ) := Nat.cast_nonneg _
  have v : 0 ≤ (1/2:ℝ)^(x.2+2)*(((x.1:ℝ)+1)^2/2+3*((x.1:ℝ)+1)/2+5/4) := by positivity
  linarith
end LatticeDualGreen

namespace LatticeDualGeometry
open Real Complex LatticeDualBarrier LatticeDualCoordinates LatticeWalkGreen LatticeHarmonicProfile LatticeDiscreteProfile
noncomputable def z (x : Site) := point (x.1+1) (ordinate x.2)
noncomputable def u (x : Site) := profile (z x)

private theorem pa (a b c d : ℝ) : point a b+point c d=point (a+c) (b+d) := by
  apply Complex.ext <;> simp [point] <;> ring

theorem steps (x : Site) :
    R u x=profile (z x-up)/4+profile (z x+revDown (parityTerm x.2))/4+
      profile (z x+revLeft (parityTerm x.2))/2 := by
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
  have hw : (if i=0 then 0 else u (i-1,j))=profile (point (i:ℝ) (ordinate j)) := by
    cases i with
    | zero => simp [(wall_values posj).2]
    | succ i => simp [u,z]
  have hs : (if 2 ≤ j then u (i+1,j-2) else 0)=profile (point ((i:ℝ)+2) (reverseSouth j)) := by
    by_cases h : 2 ≤ j
    · norm_num [u,z,reverseSouth,h,Nat.cast_add,add_assoc]
    · simp [reverseSouth,h,(wall_values (t:=(i:ℝ)+2) (by positivity)).1]
  rw [hw,hs]
  rfl

theorem ordinate_upper (j : ℕ) : ordinate j ≤ (j:ℝ)+2 := by
  have h := (abs_le.mp (parity_le j)).2
  unfold ordinate; linarith

theorem geom (x : Site) : 1 ≤ ‖z x‖ ∧ ‖z x‖ ≤ 2*(z x).re ∧
    ‖z x‖ ≤ 4*Wdual x ∧ (1/2:ℝ)^x.2*‖z x‖^2 ≤ 24*Wdual x := by
  let a := (x.1:ℝ)+1
  let b := (x.2:ℝ)+2
  let q := (1/2:ℝ)^x.2
  have a1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have b2 : 2 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have q0 : 0 ≤ q := by positivity
  have y0 : 1 ≤ ordinate x.2 := by linarith [ordinate_pos x.2,Nat.cast_nonneg (α:=ℝ) x.2]
  have margin := point_margin (h:=a) (j:=ordinate x.2) (by linarith) (by linarith)
  have leRe := Complex.re_le_norm (z x)
  change (a+ordinate x.2)/2 ≤ ‖z x‖ at leRe
  refine ⟨by linarith,margin,?_⟩
  change ‖z x‖ ≤ 2*((a+ordinate x.2)/2) at margin
  have sum : ‖z x‖ ≤ a+b := by linarith only [margin,ordinate_upper x.2,show b=(x.2:ℝ)+2 by rfl]
  have cost_eq : Wdual x=a+b/2-1+q/4*(a^2/2+3*a/2+5/4) := by
    unfold Wdual; dsimp [a,b,q]; rw [pow_add]; ring
  have extra : 0 ≤ q/4*(a^2/2+3*a/2+5/4) := by positivity
  have small (n : ℕ) : (1/2:ℝ)^n*((n:ℝ)+2) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]; push_cast
      have h := pow_le_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (n:=n)
      linarith
  have qb : q*b ≤ 2 := small _
  have sqs : ‖z x‖^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_le_sq₀ (norm_nonneg _) (by linarith) |>.2 sum,sq_nonneg (a-b)]
  have qbb := mul_le_mul_of_nonneg_right qb (by linarith : 0≤b)
  have qaa : q*a^2 ≤ 8*Wdual x := by
    rw [cost_eq]; nlinarith [mul_nonneg q0 (by linarith : 0≤a)]
  constructor
  · rw [cost_eq]; linarith
  · nlinarith only [mul_le_mul_of_nonneg_left sqs q0,qbb,qaa,
      show b≤2*Wdual x by rw [cost_eq]; linarith]
end LatticeDualGeometry

namespace LatticeDualDrift
open Real Complex LatticeWalkGreen LatticeDualCoordinates LatticeDualBarrier LatticeDualGreen
open LatticeHarmonicProfile LatticeDiscreteProfile
local notation "Z" => LatticeDualGeometry.z
local notation "U0" => LatticeDualGeometry.u

private noncomputable def M := ‖up‖+‖down‖+‖leftStep‖+2
private theorem bounded_jumps (j : ℕ) :
    ‖-up‖ ≤ M ∧ ‖revDown (parityTerm j)‖ ≤ M ∧ ‖revLeft (parityTerm j)‖ ≤ M := by
  have a := norm_nonneg up
  have b := norm_nonneg down
  have c := norm_nonneg leftStep
  have h := parity_le j
  unfold M revDown revLeft
  refine ⟨by rw [norm_neg]; linarith, (norm_add_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
  all_goals simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]; linarith

private noncomputable def E := 4*smallConstant*M^3+largeConstant*M^order
private noncomputable def J := ‖leftStep-down‖/8+3/128
private noncomputable def C2 := 12*|falling order 2| * J
private noncomputable def remn (x : Site) (v : ℂ) := profile (Z x+v)-(quadratic (Z x) v).im

private theorem remainder_bd (x : Site) (v : ℂ) (hv : ‖v‖≤M) : |remn x v| ≤ E * Wdual x := by
  obtain ⟨hr,margin,wr,_⟩ := LatticeDualGeometry.geom x
  have wc := cost_one x
  have nonSM : 0 ≤ smallConstant := by unfold smallConstant; positivity
  have nonLG : 0 ≤ largeConstant := by unfold largeConstant; positivity
  have w0 : 0 ≤ Wdual x := by linarith
  have r1 : ‖Z x‖^(order-3) ≤ 4*Wdual x := by
    apply le_trans _ wr
    calc
      _ ≤ ‖Z x‖^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
      _ = _ := Real.rpow_one _
  have h := (Complex.abs_im_le_norm ((Z x+v)^(order:ℂ)-quadratic (Z x) v)).trans
    (all_jumps (Z x) v margin (by linarith))
  change |remn x v| ≤ _ at h
  calc
    _ ≤ _ := h
    _ ≤ smallConstant*(4*Wdual x)*M^3+largeConstant*M^order*Wdual x := by
      apply add_le_add
      · gcongr
      · calc
          _ ≤ largeConstant*M^order := by gcongr; exact order_pos.le
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg nonLG (Real.rpow_nonneg ((norm_nonneg v).trans hv) _)) wc
    _ = _ := by unfold E; ring

private theorem quadratic_avg (w : ℂ) (s : ℝ) :
    quadratic w (-up)/4+quadratic w (revDown s)/4+quadratic w (revLeft s)/2 =
      w^(order:ℂ)+jet 2 w/2*second s := by
  unfold quadratic; rw [show jet 0 w=w^(order:ℂ) by simp [jet,falling]]
  linear_combination (jet 1 w)*(corrected_moments s).1+(jet 2 w/2)*(corrected_moments s).2

private theorem curvature_bd (x : Site) : |(jet 2 (Z x)/2*second (parityTerm x.2)).im| ≤ C2*Wdual x := by
  obtain ⟨hr,_,_,bound⟩ := LatticeDualGeometry.geom x
  have size : ‖jet 2 (Z x)‖=|falling order 2| * ‖Z x‖^(order-(2:ℝ)) := by
    have e (k : ℕ) (z : ℂ) : ‖jet k z‖=|falling order k| * ‖z‖^(order-k) := by
      simp only [jet,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs]
    simpa using e 2 (Z x)
  have rn : ‖Z x‖^(order-(2:ℝ)) ≤ ‖Z x‖^2 := by
    calc
      _ ≤ ‖Z x‖^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith [order_bounds.2])
      _ = _ := by norm_num
  have s := second_bound x.2
  change ‖second (parityTerm x.2)‖ ≤ (1/2:ℝ)^x.2*J at s
  have j0 : 0 ≤ J := by unfold J; positivity
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,norm_div,size,Complex.norm_ofNat]
  calc
    _ ≤ (|falling order 2| * ‖Z x‖^2/2)*((1/2:ℝ)^x.2*J) := by gcongr
    _ = (|falling order 2| * J/2)*((1/2:ℝ)^x.2*‖Z x‖^2) := by ring
    _ ≤ (|falling order 2| * J/2)*(24*Wdual x) := by gcongr
    _ = _ := by unfold C2; ring

theorem drift_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |R U0 x-U0 x| ≤ D*Wdual x := by
  refine ⟨E+C2,?_,?_⟩
  · unfold E C2 J M smallConstant largeConstant; positivity
  intro x
  let s := parityTerm x.2
  have q := congrArg Complex.im (quadratic_avg (Z x) s)
  simp only [Complex.add_im,Complex.div_ofNat_im] at q
  let e1 := remn x (-up)
  let e2 := remn x (revDown s)
  let e3 := remn x (revLeft s)
  let cur := (jet 2 (Z x)/2*second s).im
  have eq : R U0 x-U0 x=e1/4+e2/4+e3/2+cur := by
    rw [LatticeDualGeometry.steps,sub_eq_add_neg (Z x) up]
    dsimp only [e1,e2,e3,cur,s,remn,LatticeDualGeometry.u,profile] at *
    linarith only [q]
  obtain ⟨b1,b2,b3⟩ := bounded_jumps x.2
  have h1 : |e1| ≤ _ := remainder_bd x _ b1
  have h2 : |e2| ≤ _ := remainder_bd x _ b2
  have h3 : |e3| ≤ _ := remainder_bd x _ b3
  have h4 : |cur| ≤ _ := curvature_bd x
  rw [eq]; apply abs_le.mpr
  have l1 := abs_le.mp h1; have l2 := abs_le.mp h2
  have l3 := abs_le.mp h3; have l4 := abs_le.mp h4
  constructor <;> linarith only [l1.1,l1.2,l2.1,l2.2,l3.1,l3.2,l4.1,l4.2]
end LatticeDualDrift

namespace LatticeDualPositive
open Real Complex Filter LatticeDualCoordinates LatticeDualBarrier LatticeDualGreen LatticeHarmonicProfile LatticeWalkGreen
open scoped Topology
local notation "Z" => LatticeDualGeometry.z
local notation "U0" => LatticeDualGeometry.u

private theorem diagonal_u : Tendsto (fun n : ℕ => U0 (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  let b (n : ℕ) : ℝ := n+1
  have hp (n) : 0<b n := by dsimp [b]; positivity
  have htop : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have inv := tendsto_inv_atTop_zero.comp htop
  have upper : Tendsto (fun n => 1+(b n)⁻¹) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add inv
  have ratio : Tendsto (fun n => ordinate n / b n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    · intro n; exact (one_le_div (hp n)).2 (ordinate_pos n)
    · intro n; apply (div_le_iff₀ (hp n)).2
      rw [add_mul,one_mul,inv_mul_cancel₀ (hp n).ne']; dsimp [b]; linarith [LatticeDualGeometry.ordinate_upper n]
  have pc : Continuous (fun t : ℝ => point 1 t) := by
    have eq (t : ℝ) : point 1 t = (((1+t)/2:ℝ):ℂ)+((Real.sqrt 2/2:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [point]
    simp_rw [eq]
    fun_prop
  have cc : ContinuousAt profile (point 1 1) := by
    exact (harmonic_extension (z:=point 1 1) (by norm_num [point])).1.continuousAt
  have limit := cc.tendsto.comp ((pc.continuousAt.tendsto).comp ratio)
  apply limit.congr
  intro n
  have eq : Z (n,n) = ((b n:ℝ):ℂ)*point 1 (ordinate n/b n) := by
    apply Complex.ext <;> simp [LatticeDualGeometry.z,point,Complex.mul_re,Complex.mul_im]
    all_goals change _ = _; dsimp [b]; field_simp <;> ring
  change _ = profile (Z (n,n))/(b n)^order
  rw [eq,homogeneity _ (hp n),mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hp n) _).ne']
  rfl

private theorem V_diag (n : ℕ) : Vdual (n,n) ≤ 40*((n:ℝ)+1)^3 := by
  let a := (n:ℝ)+1
  have ap : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 ≤ (1/2:ℝ)^(n+2) := by positivity
  change a*((n:ℝ)+2)*(7*a+4*((n:ℝ)+2)) + a^2*(1-(1/2:ℝ)^(n+2)) ≤ 40*a^3
  have b : (n:ℝ)+2 ≤ 2*a := by dsimp [a]; linarith
  have v : a*((n:ℝ)+2)*(7*a+4*((n:ℝ)+2)) ≤ a*(2*a)*(7*a+4*(2*a)) := by gcongr
  have w : a^2*(1-(1/2:ℝ)^(n+2)) ≤ a^2 := by nlinarith [mul_nonneg (sq_nonneg a) hp]
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ap)]

private theorem diag {H : F} {D : ℝ} (hD : 0 ≤ D) (bd : ∀ x, |H x-U0 x| ≤ D*Vdual x) :
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have decay := (tendsto_rpow_neg_atTop (by linarith [order_bounds.1] : 0<order-3)).comp htop
  have ub : Tendsto (fun n : ℕ => (D*40)*((n:ℝ)+1)^(-(order-3))) atTop (𝓝 0) := by
    simpa using decay.const_mul (D*40)
  apply diagonal_u.congr_dist
  apply squeeze_zero (fun n => dist_nonneg) _ ub
  intro n
  let a := (n:ℝ)+1
  have hp : 0<a := by dsimp [a]; positivity
  rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp order)).2
  change _ ≤ (D*40)*a^(-(order-3))*a^order
  rw [mul_assoc,←Real.rpow_add hp,show -(order-3)+order=3 by ring]
  norm_num
  have h := (bd (n,n)).trans (mul_le_mul_of_nonneg_left (V_diag n) hD)
  first | simpa [a,mul_assoc,mul_left_comm,mul_comm] using h |
    simpa [abs_sub_comm,a,mul_assoc,mul_left_comm,mul_comm] using h

private theorem propagate {H : F} (nn : ∀ x,0 ≤ H x) (harm : ∀ x,R H x=H x) {i j : ℕ} (h : H (i,j)=0) :
    (0 < i → H (i-1,j)=0) ∧ (2 ≤ j → H (i+1,j-2)=0) ∧ H (i,j+1)=0 := by
  have e := (harm (i,j)).trans h
  dsimp [R] at e
  split_ifs at e <;> refine ⟨?_,?_,?_⟩
  all_goals try intro h'
  all_goals first | omega | linarith [nn (i-1,j),nn (i+1,j-2),nn (i,j+1)]

private theorem reach_diag {H : F} (nn : ∀ x,0 ≤ H x) (harm : ∀ x,R H x=H x) {i j : ℕ} (h : H (i,j)=0) :
    ∀ n, j ≤ n → H (n,n)=0 := by
  have west : H (0,j)=0 := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih ((propagate nn harm h).1 (by omega))
  have north (k) : H (0,j+k)=0 := by
    induction k with
    | zero => simpa using west
    | succ k ih => exact (propagate nn harm ih).2.2
  have south (k a b : ℕ) (hz : H (a,b+2*k)=0) : H (a+k,b)=0 := by
    induction k generalizing a with
    | zero => simpa using hz
    | succ k ih =>
      have s := (propagate nn harm hz).2.1 (by omega)
      have v := ih (a+1) (by simpa [show b+2*(k+1)-2=b+2*k by omega] using s)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v
  intro n hn
  have start := north (3*n-j)
  rw [show j+(3*n-j)=n+2*n by omega] at start
  simpa using south n 0 n start

theorem positive_reverse : ∃ H : F, (∀ x,0<H x) ∧ (∀ x,R H x=H x) ∧
    (∃ D : ℝ,0 ≤ D ∧ ∀ x,|H x-U0 x| ≤ D*Vdual x) ∧
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨D,hD,bd⟩ := LatticeDualDrift.drift_bound
  obtain ⟨H,lim,harm,est⟩ := green_limit op monotone_op continual Vdual Wdual U0 barrier_nn
    (fun x => (cost_one x).trans' zero_le_one) loss hD bd
  have hp (n : ℕ) : 0 ≤ (op^n) U0 := by
    induction n with
    | zero =>
      intro x
      apply (positive_inside _ _).le
      · positivity
      · linarith [ordinate_pos x.2,Nat.cast_nonneg (α:=ℝ) x.2]
    | succ n ih =>
      rw [pow_succ']
      intro x
      have h := monotone_op ih x
      rw [map_zero] at h
      exact h
  have nn (x) : 0 ≤ H x := ge_of_tendsto' (lim x) (fun n => hp n x)
  have har (x) : R H x=H x := congrFun harm x
  have d := diag hD est
  refine ⟨H,?_,har,⟨D,hD,est⟩,d⟩
  intro x; by_contra! hi
  rcases x with ⟨i,j⟩
  have zero := reach_diag nn har (le_antisymm hi (nn _))
  have same : (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop j] with n hn; rw [zero n hn,zero_div]
  have eq := tendsto_nhds_unique (d.congr' same) (tendsto_const_nhds (x:=(0:ℝ)))
  exact (positive_inside (h:=1) (j:=1) (by norm_num) (by norm_num)).ne' eq
end LatticeDualPositive

namespace LatticeDualStopping
open LatticeWalkGreen LatticeBlockDistribution LatticeDualBarrier Finset Module Filter
open scoped Topology
abbrev F := LatticeWalkGreen.Field

noncomputable def West : Module.End ℝ F where
  toFun f x := if x.1=0 then 0 else (1/4:ℝ)*f (x.1-1,x.2)
  map_add' _ _ := by funext x; dsimp; split <;> ring
  map_smul' _ _ := by funext x; dsimp; split <;> ring

noncomputable def North : Module.End ℝ F where
  toFun f x := (1/2:ℝ)*f (x.1,x.2+1)
  map_add' _ _ := by funext x; simp [mul_add]
  map_smul' _ _ := by funext x; simp; ring

noncomputable def terminal (f : F) (x : Site) : ℝ :=
  if 2 ≤ x.2 then f (x.1+1,x.2-2) else 0

private theorem comm : Commute West North := by
  apply LinearMap.ext; intro f; funext x
  change (if x.1=0 then 0 else 1/4*((1/2:ℝ)*f (x.1-1,x.2+1)))=
    (1/2:ℝ)*(if x.1=0 then 0 else (1/4:ℝ)*f (x.1-1,x.2+1))
  split_ifs <;> ring

private theorem north_pow (n : ℕ) (f : F) (x : Site) :
    (North^n) f x=(1/2:ℝ)^n*f (x.1,x.2+n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change 1/2*((North^n) f (x.1,x.2+1))=_
    rw [ih,pow_succ]; simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]; ring

private theorem west_pow (n : ℕ) (f : F) (x : Site) :
    (West^n) f x=(if n≤x.1 then (1/4:ℝ)^n*f (x.1-n,x.2) else 0) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (if x.1=0 then 0 else 1/4*((West^n) f (x.1-1,x.2)))=_
    rw [ih]
    simp only [Prod.snd,Prod.fst]
    split_ifs <;> try omega
    all_goals first | rfl | (rw [show x.1-1-n=x.1-(n+1) by omega,pow_succ]; ring) | ring

noncomputable def term (f : F) (x : Site) (p : ℕ × ℕ) : ℝ :=
  if p.1 ≤ x.1 then mass p*terminal f (x.1-p.1,x.2+p.2) else 0

theorem shell (f : F) (x : Site) (n : ℕ) :
  ((West+North)^n) (fun y => terminal f y/4) x = ∑ p ∈ antidiagonal n, term f x p := by
  rw [comm.add_pow']
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,Module.End.mul_apply]
  apply sum_congr rfl
  intro p hp
  simp only [nsmul_eq_mul]
  rw [west_pow]
  split_ifs with h
  · rw [north_pow]
    simp only [term,h,if_true,mass,pow_succ,Prod.fst,Prod.snd]
    rw [←mem_antidiagonal.mp hp]; ring
  · simp [term,h]

theorem finite_stop {H : F} (harm : ∀ x,R H x=H x) (n : ℕ) (x : Site) :
    H x = ((West+North)^n) H x + ∑ i ∈ range n, ∑ p ∈ antidiagonal i, term H x p := by
  have one : H=(West+North) H+(fun y => terminal H y/4) := by
    funext x; rw [←harm x]
    simp only [R,LinearMap.add_apply,Pi.add_apply,West,North,LinearMap.coe_mk,AddHom.coe_mk,terminal]
    split_ifs <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,←shell,pow_succ]
    have e := congrArg (fun g : F => ((West+North)^n) g x) one
    simp only [map_add,Pi.add_apply] at e
    change H x=((West+North)^n) ((West+North) H) x+(_+_)
    linarith

private theorem trunc_bounds {H : F} (pos : ∀ x, 0 ≤ H x) {C : ℝ} (hc : 0 ≤ C)
    (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4) (n : ℕ) (x : Site) :
    0 ≤ ((West+North)^n) H x ∧ ((West+North)^n) H x ≤ C*((x.1+x.2+2+n:ℕ):ℝ)^4*(3/4:ℝ)^n := by
  induction n generalizing x with
  | zero => simpa using And.intro (pos x) (growth x)
  | succ n ih =>
    rw [pow_succ']
    let A := ((West+North)^n) H (x.1-1,x.2)
    let B := ((West+North)^n) H (x.1,x.2+1)
    change 0 ≤ (if x.1=0 then 0 else 1/4*A)+1/2*B ∧ _
    change _ ∧ (if x.1=0 then 0 else 1/4*A)+1/2*B ≤ _
    have a := ih (x.1-1,x.2)
    have b := ih (x.1,x.2+1)
    have aa : A ≤ C*((x.1+x.2+2+(n+1):ℕ):ℝ)^4*(3/4:ℝ)^n := by apply a.2.trans; gcongr <;> omega
    have bb : B ≤ C*((x.1+x.2+2+(n+1):ℕ):ℝ)^4*(3/4:ℝ)^n := by
      simpa [B,show x.1+(x.2+1)+2+n=x.1+x.2+2+(n+1) by omega] using b.2
    have ap : 0 ≤ A := a.1
    have bp : 0 ≤ B := b.1
    rw [pow_succ (3/4:ℝ) n]
    split_ifs <;> constructor <;> linarith only [aa,bb,ap,bp]

private theorem tail_vanish {H : F} (pos : ∀ x,0 ≤ H x) {C : ℝ} (hc : 0 ≤ C)
    (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4) (x : Site) :
    Tendsto (fun n : ℕ => ((West+North)^n) H x) atTop (𝓝 0) := by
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

theorem stopped_identity {H : F} (pos : ∀ x, 0 ≤ H x) (harm : ∀ x,R H x=H x)
    {C : ℝ} (hc : 0 ≤ C) (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4)
    (x : Site) : HasSum (term H x) (H x) := by
  have nn (p) : 0 ≤ term H x p := by
    unfold term terminal; split_ifs <;> first | exact le_rfl | exact mul_nonneg (nonneg _) (pos _) | simp
  apply join_shells nn
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sum_nonneg (fun p _ => nn p)) _).2
  have lim := tendsto_const_nhds (x:=H x) |>.sub (tail_vanish pos hc growth x)
  rw [sub_zero] at lim
  apply lim.congr
  intro n
  linarith only [finite_stop harm n x]
end LatticeDualStopping

namespace LatticeDualEmbedMap
open LatticeWalkGreen LatticeBlockDistribution LatticeDualStopping LatticeDualBarrier LatticeEmbeddedHarmonic

private def P (x : Site) : Set Site := {p | p.1≤x.1+1 ∧ 2≤x.2+p.2}
private def Y (x : Site) : Set Site := {y | y.1≤x.1+1 ∧ x.2≤y.2+2}
private def reindex (x : Site) : P x ≃ Y x where
  toFun p := ⟨(x.1+1-p.val.1,x.2+p.val.2-2),by obtain ⟨a,b⟩ := p.property; constructor <;> dsimp <;> omega⟩
  invFun y := ⟨(x.1+1-y.val.1,y.val.2+2-x.2),by obtain ⟨a,b⟩ := y.property; constructor <;> dsimp <;> omega⟩
  left_inv p := by obtain ⟨a,b⟩ := p.property; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv y := by obtain ⟨a,b⟩ := y.property; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega

private theorem rewrite_block (H : LatticeWalkGreen.Field) (x : Site) (p : P x) :
    term H (x.1+1,x.2) p.val = stepW ((reindex x p).val) x*
    H ((reindex x p).val.1+1,(reindex x p).val.2) := by
  obtain ⟨hu,hl⟩ := p.property
  have ok : x.1+1-p.val.1 ≤ x.1+1 ∧ x.2 ≤ x.2+p.val.2-2+2 := by omega
  simp only [term,terminal,reindex,Equiv.coe_fn_mk,Prod.fst,Prod.snd,stepW,ok,hu,hl,if_true]
  rw [show x.1+1-(x.1+1-p.val.1)=p.val.1 by omega,show x.2+p.val.2-2+2-x.2=p.val.2 by omega]
  simp [mass,div_eq_mul_inv,mul_assoc,inv_pow]

theorem embedded_equation {H : LatticeWalkGreen.Field} (pos : ∀ x, 0 ≤ H x) (harm : ∀ x,R H x=H x)
    {C : ℝ} (hc : 0 ≤ C) (growth : ∀ x : Site, H x ≤ C*((x.1+x.2+2:ℕ):ℝ)^4)
    (x : Site) : HasSum (fun y : Site => stepW y x*H (y.1+1,y.2)) (H (x.1+1,x.2)) := by
  let f := term H (x.1+1,x.2)
  let g (y : Site) := stepW y x*H (y.1+1,y.2)
  have sf : Function.support f ⊆ P x := by
    intro p h
    change term H (x.1+1,x.2) p ≠ 0 at h
    by_contra hc
    change ¬(p.1≤x.1+1 ∧ 2≤x.2+p.2) at hc
    by_cases a : p.1≤x.1+1
    · have b : ¬2≤x.2+p.2 := by omega
      simp [term,terminal,a,b] at h
    · simp [term,a] at h
  have sg : Function.support g ⊆ Y x := by
    intro y h
    change stepW y x*H (y.1+1,y.2)≠0 at h
    by_contra hc
    change ¬(y.1≤x.1+1 ∧ x.2≤y.2+2) at hc
    simp [stepW,hc] at h
  apply (hasSum_subtype_iff_of_support_subset sg).mp
  apply (reindex x).hasSum_iff.mp
  have hf := (hasSum_subtype_iff_of_support_subset sf).mpr (stopped_identity pos harm hc growth (x.1+1,x.2))
  convert! hf using 1
  funext p
  exact (rewrite_block H x p).symm
end LatticeDualEmbedMap

namespace LatticeDualEmbedded
open LatticeHarmonicProfile LatticeWalkGreen LatticeDualGeometry LatticeDualBarrier LatticeEmbeddedHarmonic
open Filter Finset
open scoped Topology

private theorem quartic {H : LatticeWalkGreen.Field} {D : ℝ} (hD : 0 ≤ D)
    (est : ∀ x, |H x-u x| ≤ D*Vdual x) (x : Site) :
    H x ≤ (16+12*D)*((x.1+x.2+2:ℕ):ℝ)^4 := by
  let t : ℝ := ((x.1+x.2+2:ℕ):ℝ)
  have i : (x.1:ℝ)+1 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.2]
  have j : (x.2:ℝ)+2 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.1]
  have one : 1 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x.1,Nat.cast_nonneg (α:=ℝ) x.2]
  have zn : ‖z x‖ ≤ 2*t := by
    have h := (LatticeDualGeometry.geom x).2.1
    change _ ≤ 2*(((x.1:ℝ)+1+LatticeDualCoordinates.ordinate x.2)/2) at h
    linarith only [h,i,j,ordinate_upper x.2]
  have ub : u x ≤ 16*t^4 := by
    apply le_trans ((le_abs_self _).trans (Complex.abs_im_le_norm ((z x)^(order:ℂ))))
    rw [Complex.norm_cpow_real]
    have e := (Real.rpow_le_rpow (norm_nonneg _) zn order_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le (show 1≤2*t by linarith) order_bounds.2.le)
    norm_num [mul_pow] at e
    exact e
  have vb : Vdual x ≤ 12*t^4 := by
    unfold Vdual B barrier
    have s : 1-(1/2:ℝ)^(x.2+2) ≤ 1 := by linarith [show 0≤(1/2:ℝ)^(x.2+2) by positivity]
    have sp : 0≤1-(1/2:ℝ)^(x.2+2) := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    calc
      _ ≤ t*t*(7*t+4*t)+t^2*1 := by gcongr
      _ = 11*t^3+t^2 := by ring
      _ ≤ 11*t^4+t^4 := by gcongr <;> decide
      _ = _ := by ring
  have h := (abs_le.mp (est x)).2
  change _ ≤ (16+12*D)*t^4
  nlinarith only [h,ub,mul_le_mul_of_nonneg_left vb hD]

theorem positive_dual_harmonic : ∃ H : LatticeWalkGreen.Field, (∀ x,0<H x) ∧ (∀ x,R H x=H x) ∧
    (∀ x : Site, HasSum (fun y : Site => stepW y x * H (y.1+1,y.2)) (H (x.1+1,x.2))) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |H x-u x| ≤ D*Vdual x) ∧
    Tendsto (fun n : ℕ => H (n,n)/((n:ℝ)+1)^order) atTop (𝓝 (profile (point 1 1))) := by
  obtain ⟨H,pos,harm,⟨D,hD,est⟩,diag⟩ := LatticeDualPositive.positive_reverse
  exact ⟨H,pos,harm,LatticeDualEmbedMap.embedded_equation (fun x => (pos x).le) harm (C:=16+12*D)
    (by positivity) (quartic hD est),⟨D,hD,est⟩,diag⟩

/-- The two positive harmonic functions give a stochastic Doob transform and invariant weights. -/
theorem harmonic_transform :
    ∃ G J : Site → ℝ, (∀ x, 0<G x ∧ 0<J x) ∧
    (∀ x, HasSum (fun y => stepW x y*G y) (G x)) ∧
    (∀ y, HasSum (fun x => stepW x y*J x) (J y)) ∧
    (let P (x y : Site) := stepW x y*G y/G x
     let π (x : Site) := G x*J x
     (∀ x y, 0≤P x y) ∧ (∀ x, HasSum (P x) 1) ∧
     (∀ y, HasSum (fun x => π x*P x y) (π y))) := by
  obtain ⟨H,hp,_,fwd,_,_⟩ := positive_embedded_harmonic
  obtain ⟨V,vp,_,rev,_,_⟩ := positive_dual_harmonic
  let G (x : Site) := H (x.1,x.2+2)
  let J (x : Site) := V (x.1+1,x.2)
  refine ⟨G,J,fun x => ⟨hp _,vp _⟩,fwd,rev,?_,?_,?_⟩
  · intro x y
    have sw : 0 ≤ stepW x y := by unfold stepW; split <;> positivity
    exact div_nonneg (mul_nonneg sw (hp _).le) (hp _).le
  · intro x
    have e := (fwd x).mul_right ((G x)⁻¹)
    simpa [G,div_eq_mul_inv,(hp _).ne'] using e
  · intro y
    have e := (rev y).mul_left (G y)
    convert! e using 1
    funext x
    change (G x*J x)*(stepW x y*G y/G x)=G y*(stepW x y*J x)
    field_simp [show G x≠0 from (hp _).ne']
/-- Both harmonic equations hold for the literal one-step transition in the registered reduction. -/
theorem registered_harmonic_pair :
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
      let u := y.1+1-x.1
      let l := x.2+2-y.2
      ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepW x (i,j)*tail (i,j) y) n
  ∃ G J : Site → ℝ, (∀ x,0<G x ∧ 0<J x) ∧
    (∀ x, HasSum (fun y => K 1 x y*G y) (G x)) ∧
    (∀ y, HasSum (fun x => K 1 x y*J x) (J y)) := by
  intro w K
  have one (x y : Site) : K 1 x y = stepW x y := by
    rcases y with ⟨a,b⟩
    change (∑ i ∈ Finset.range (a+0+1), ∑ j ∈ Finset.range (x.2+3),
      stepW x (i,j)*(if (i,j)=(a,b) then 1 else 0))=stepW x (a,b)
    by_cases h : b<x.2+3
    · simp [Prod.mk.injEq,ite_and,mul_ite,h,Finset.sum_ite_eq']
    · have fail : ¬ (x.1 ≤ a+1 ∧ b ≤ x.2+2) := by omega
      simp [Prod.mk.injEq,ite_and,mul_ite,h,Finset.sum_ite_eq',stepW,fail]
  obtain ⟨G,J,pos,fwd,rev,_⟩ := harmonic_transform
  exact ⟨G,J,pos,fun x => by simpa only [one] using fwd x,
    fun y => by simpa only [one] using rev y⟩

end LatticeDualEmbedded

#print axioms LatticeDualEmbedded.positive_dual_harmonic
#print axioms LatticeDualEmbedded.registered_harmonic_pair
#print axioms LatticeDualEmbedded.harmonic_transform
