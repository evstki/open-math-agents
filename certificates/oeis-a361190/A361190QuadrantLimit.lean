import A361190GaussianBridges

section
namespace LatticeFreeGradient
open Real LatticeWordSlacks LatticeWordExpectation
def U : Point := (1,0)
def D : Point := (-1,2)
def L : Point := (0,-1)
def score (z : Point) : ℝ := 4*z.1+2*z.2
lemma additive (i j : Point) : score (i+j)=score i+score j := by simp [score]; ring
lemma first : shift [(0:Fin 3)]=U := by decide
lemma second : shift [(1:Fin 3)]=D := by decide
lemma third : shift [(2:Fin 3)]=L := by decide
lemma cons_shift (i : Fin 3) (w : Word) : shift (i::w)=shift [i]+shift w := shift_append [i] w

lemma consU (w : Word) : shift (0::w)=U+shift w := by rw [cons_shift,first]
lemma consD (w : Word) : shift (1::w)=D+shift w := by rw [cons_shift,second]
lemma consL (w : Word) : shift (2::w)=L+shift w := by rw [cons_shift,third]
noncomputable def smooth (n : ℕ) (f : Point → ℝ) (x : Point) := avg n (fun w => f (x+shift w))
noncomputable def weighted (n : ℕ) (f : Point → ℝ) (x : Point) :=
  avg n (fun w => score (shift w)*f (x+shift w))
noncomputable def step (f : Point → ℝ) (x : Point) := f (x+U)/4+f (x+D)/4+f (x+L)/2
lemma propagate (n : ℕ) (f : Point → ℝ) (x : Point) :
    smooth (n+1) f x=step (smooth n f) x := by
  simp only [smooth,step,avg,consU,consD,consL,←add_assoc]
lemma weighted_step (n : ℕ) (f : Point → ℝ) (x : Point) :
    weighted (n+1) f x=smooth n f (x+U)-smooth n f (x+L)+step (weighted n f) x := by
  have add_avg (k : ℕ) (g h : Word → ℝ) : avg k (fun w => g w+h w)=avg k g+avg k h := by
    induction k generalizing g h with
    | zero => rfl
    | succ k ih => simp only [avg,ih]; ring
  simp only [weighted,step,smooth,avg,consU,consD,consL,additive,←add_assoc,add_mul,add_avg,scale]
  norm_num [score,U,D,L]; ring

theorem score_formula (n : ℕ) (f : Point → ℝ) (x : Point) :
    weighted (n+1) f x=((n:ℝ)+1)*(smooth n f (x+U)-smooth n f (x+L)) := by
  induction n generalizing x with
  | zero =>
    rw [weighted_step]; simp [weighted,step,avg,score,shift]
  | succ n ih =>
    rw [weighted_step]
    simp only [step,ih,propagate,Nat.cast_add,Nat.cast_one]
    have commute (a b : Point) : x+a+b=x+b+a := by abel
    rw [commute D U,commute L U,commute L D]
    ring

theorem second_moment (n : ℕ) : avg n (fun w => score (shift w)^2) = 6*n := by
  induction n with
  | zero => simp [avg,score,shift]
  | succ n ih =>
    rw [avg,←linear]
    simp only [consU,consD,consL,additive]
    have p (z : Point) : (score U+score z)^2/4+(score D+score z)^2/4+(score L+score z)^2/2=score z^2+6 := by
      norm_num [U,D,L,score]; ring
    simp_rw [p]
    have c (k : ℕ) (f : Word → ℝ) : avg k (fun w => f w+6)=avg k f+6 := by
      induction k generalizing f with
      | zero => rfl
      | succ k ih => simp only [avg,ih]; ring
    rw [c,ih]; push_cast; ring
end LatticeFreeGradient
end

section
namespace LatticeDiagonalTranslation
open Real LatticeWordSlacks LatticeWordExpectation LatticeFreeGradient
theorem derivative (n : ℕ) (f : Point → ℝ) (x : Point) {B : ℝ} (bp : 0 ≤ B) (bd : ∀ z, |f z| ≤ B) :
    |smooth n f (x+U)-smooth n f (x+L)| ≤ B*(Real.sqrt (6*((n:ℝ)+1))/((n:ℝ)+1)) := by
  let t := Real.sqrt (6*((n:ℝ)+1))
  have tp : 0 < t := by dsimp [t]; positivity
  have sq : t^2=6*((n:ℝ)+1) := Real.sq_sqrt (by positivity)
  have N : 0 < (n:ℝ)+1 := by positivity
  let A (w : Word) := score (shift w)
  let F (w : Word) := f (x+shift w)
  have wt (sign : ℝ) (sgn : |sign| ≤ 1) : sign*weighted (n+1) f x ≤ B*t := by
    let G (w : Word) := sign*(A w*F w)
    have point (w : Word) : (2*t)*G w ≤ B*(A w^2+t^2) := by
      have h : G w ≤ |A w| * B := calc
        _ ≤ |G w| := le_abs_self _
        _ = |sign| * (|A w| * |F w|) := by simp [G,abs_mul]
        _ ≤ 1*(|A w| * B) := mul_le_mul sgn (mul_le_mul_of_nonneg_left (bd _) (abs_nonneg _)) (by positivity) zero_le_one
        _ = _ := one_mul _
      have y : 2*t*|A w| ≤ A w^2+t^2 := by nlinarith only [sq_nonneg (|A w|-t),sq_abs (A w)]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t),mul_le_mul_of_nonneg_left y bp]
    have calc_avg := mono (n+1) (fun w _ => point w)
    have c (k : ℕ) (g : Word → ℝ) : avg k (fun w => g w+t^2)=avg k g+t^2 := by
      induction k generalizing g with
      | zero => rfl
      | succ k ih => simp only [avg,ih]; ring
    simp only [G,F,A,scale,c,second_moment,Nat.cast_add,Nat.cast_one] at calc_avg
    change sign*(avg (n+1) (fun w => score (shift w)*f (x+shift w))) ≤ B*t
    apply (le_of_mul_le_mul_left (a:=2*t) _ (by positivity))
    calc
      _ ≤ B*(6*((n:ℝ)+1)+t^2) := calc_avg
      _ = _ := by rw [←sq]; ring
  have abs_bound : |weighted (n+1) f x| ≤ B*t := by
    rw [abs_le]; constructor
    · linarith only [wt (-1) (by norm_num)]
    · simpa using wt 1 (by norm_num)
  rw [score_formula,abs_mul,abs_of_pos N] at abs_bound
  change _ ≤ B*(t/((n:ℝ)+1))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ N).2
  linarith only [abs_bound]

theorem diagonal (n k : ℕ) (f : Point → ℝ) (x : Point) {B : ℝ} (bp : 0 ≤ B) (bd : ∀ z, |f z| ≤ B) :
    |smooth n f (x+((k:ℤ),(k:ℤ)))-smooth n f x| ≤ (k:ℝ)*B*(Real.sqrt (6*((n:ℝ)+1))/((n:ℝ)+1)) := by
  induction k with
  | zero => simp [show ((0:ℤ),(0:ℤ))=(0:Point) by rfl]
  | succ k ih =>
    let y := x+((k:ℤ),(k:ℤ))
    have g := derivative n f (y-L) bp bd
    have e : y-L+U=x+(((k+1:ℕ):ℤ),((k+1:ℕ):ℤ)) := by ext <;> simp [y,U,L] <;> ring
    rw [e,sub_add_cancel] at g
    calc
      _ ≤ |smooth n f (x+(((k+1:ℕ):ℤ),((k+1:ℕ):ℤ)))-smooth n f y|+
          |smooth n f y-smooth n f x| := abs_sub_le .. 
      _ ≤ _ := by push_cast at g ⊢; dsimp only [y] at *; linarith only [g,ih]
end LatticeDiagonalTranslation
end

section
namespace LatticeKernelEndpointGradient
open scoped Classical
open Real LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel
open LatticeFreeGradient LatticeDiagonalTranslation LatticeFreeLocalLower

lemma admits_split (r : Bool) (x : Point) (u v : Word) :
    admits r x (u++v) ↔ admits r x u ∧ admits r (walkEnd r x u) v := by
  induction u generalizing x with
  | nil =>
    have nil : shift []=0 := by decide
    have e : walkEnd r x []=x := by simp [walkEnd,nil]
    have start (a : Word) (h : admits r x a) : admits r x [] := by
      intro k hk; have p := h 0 (Nat.zero_le _); simpa [e] using p
    simp only [List.nil_append,e]
    exact ⟨fun h => ⟨start _ h,h⟩,And.right⟩
  | cons i u ih =>
    have eq : walkEnd r x (i::u)=walkEnd r (walkEnd r x [i]) u := walk_append r x [i] u
    simp only [List.cons_append,cons,ih,eq,and_assoc]

lemma split (r : Bool) (x y : Point) (a b : ℕ) : transition r x y (a+b) =
    avg a (fun u => if admits r x u then transition r (walkEnd r x u) y b else 0) := by
  classical
  unfold transition
  rw [append]
  congr 1; funext u
  by_cases h : admits r x u <;> simp [h,admits_split,walk_append,LatticeWallExit.constant]

lemma bounds (r : Bool) (n : ℕ) (x y : Point) : 0 ≤ transition r x y (4*n) ∧ (n:ℝ)*transition r x y (4*n) ≤ 1 := by
  have forward (a b : Point) : 0 ≤ transition false a b (4*n) ∧ (n:ℝ)*transition false a b (4*n) ≤ 1 :=
    ⟨LatticeSkeletonWallError.step_nn ..,(mul_le_mul_of_nonneg_left (LatticeGaussianInterior.dominated ..)
      (Nat.cast_nonneg n (α:=ℝ))).trans (LatticeMidpointBox.mass_bounds ..).2⟩
  cases r with
  | false => exact forward ..
  | true => rw [dual]; exact forward ..

noncomputable def released (r : Bool) (k n : ℕ) (x y : Point) :=
  avg k (fun u => (n:ℝ)*transition r (walkEnd r x u) y (4*n))
theorem release_error (r : Bool) (k n : ℕ) (x y : Point) :
    0 ≤ released r k n x y-(n:ℝ)*transition r x y (k+4*n) ∧
      released r k n x y-(n:ℝ)*transition r x y (k+4*n) ≤ avg k (LatticeWallExit.loss r x) := by
  classical
  rw [split,←scale]
  have sub_avg (t : ℕ) (f g : Word → ℝ) : avg t (fun w => f w-g w)=avg t f-avg t g := by
    induction t generalizing f g with
    | zero => rfl
    | succ t ih => simp only [avg,ih]; ring
  unfold released
  rw [←sub_avg]
  constructor
  · conv_lhs => rw [←LatticeWallExit.constant k 0]
    apply mono
    intro u _
    by_cases h : admits r x u <;> simp [h,mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (bounds r n (walkEnd r x u) y).1]
  · apply mono
    intro u _
    by_cases h : admits r x u <;> simp [h,LatticeWallExit.loss,(bounds r n (walkEnd r x u) y).2]

theorem released_gradient (r : Bool) (k n h : ℕ) (x y : Point) :
    |released r k n (x+((h:ℤ),(h:ℤ))) y-released r k n x y| ≤
      (h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1)) := by
  let f (a : Point) := (n:ℝ)*transition r a y (4*n)
  have cap (a : Point) : |f a| ≤ 1 := by
    dsimp [f]; rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (bounds r n a y).1)]
    exact (bounds r n a y).2
  cases r with
  | false =>
    simpa [f,smooth,released,walkEnd] using diagonal k h f x zero_le_one cap
  | true =>
    let H : Point := ((h:ℤ),(h:ℤ))
    have g := diagonal k h (fun z => f (-z)) (-(x+H)) zero_le_one (fun z => cap (-z))
    rw [show -(x+H)+((h:ℤ),(h:ℤ))= -x by change -(x+H)+H= -x; abel,abs_sub_comm,mul_one] at g
    have eq (a : Point) : smooth k (fun z => f (-z)) (-a)=released true k n a y := by
      unfold smooth released; congr 1; funext u
      change f (-(-a+shift u))=f (a-shift u)
      congr 1; abel
    rwa [eq,eq] at g

theorem diagonal (r : Bool) {k n : ℕ} (kp : 0 < k) (x y : Point) (h : ℕ) {s : ℝ}
    (sp : 0 ≤ s) (small : s ≤ 4*k) (x1 : s ≤ (x.1:ℝ)) (x2 : s ≤ (x.2:ℝ)) :
    |(n:ℝ)*transition r (x+((h:ℤ),(h:ℤ))) y (k+4*n)-
      (n:ℝ)*transition r x y (k+4*n)| ≤
        (h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+2*Real.exp (-s^2/(16*k)) := by
  let x' := x+((h:ℤ),(h:ℤ))
  have e := release_error r k n x y
  have e' := release_error r k n x' y
  have b := LatticeBridgeExitTail.exit r k x sp small kp x1 x2
  have b' := LatticeBridgeExitTail.exit r k x' sp small kp (by dsimp [x']; push_cast; linarith) (by dsimp [x']; push_cast; linarith)
  have g := abs_le.mp (released_gradient r k n h x y)
  change |(n:ℝ)*transition r x' y _ - _| ≤ _
  change _ ≤ released r k n x' y-released r k n x y ∧ _ at g
  rw [abs_le]; constructor <;> linarith only [e.1,e'.1,e.2,e'.2,g.1,g.2,b,b']
end LatticeKernelEndpointGradient
end

section
namespace LatticeLiftContinuity
open Real LatticeWordSlacks LatticeDualKernel LatticeKernelEndpointGradient LatticeSkeletonWallError
open LatticeRectangleIntegral
open scoped Topology
def lift (h : ℕ) : Point := ((h:ℤ),(h:ℤ))

theorem monotone (t : ℕ) (x y : Point) (h : ℕ) :
    transition false x y t ≤ transition false (x+lift h) (y+lift h) t := by
  classical
  rw [forward,forward,show y+lift h-(x+lift h)=y-x by abel]
  apply LatticeWordExpectation.mono
  intro w _
  have up (p : legal x w) : legal (x+lift h) w := by
    intro k hk
    obtain ⟨a,b⟩ := p k hk
    dsimp [good,lift] at *; exact ⟨by omega,by omega⟩
  unfold LatticeBridgeSplit.kept
  split_ifs <;> norm_num <;> tauto

theorem modulus {k n : ℕ} (kp : 0 < k) (x y : Point) (h : ℕ) {s : ℝ}
    (sp : 0 ≤ s) (small : s ≤ 4*k) (hx : margin s x) (hy : margin s y) :
    (n:ℝ)*(transition false (x+lift h) (y+lift h) (k+4*n)-transition false x y (k+4*n)) ≤
      2*(h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+4*Real.exp (-s^2/(16*k)) := by
  have left := (abs_le.mp (diagonal false (n:=n) kp x (y+lift h) h sp small hx.1 hx.2)).2
  have right := (abs_le.mp (diagonal true (n:=n) kp y x h sp small hy.1 hy.2)).2
  rw [dual,dual] at right
  dsimp only [lift] at *
  linarith only [left,right]

noncomputable def shifted (n h : ℕ) (B : Box) : Box :=
  ⟨B.a+(h:ℝ)/Real.sqrt n,B.b+(h:ℝ)/Real.sqrt n,
    B.c+(h:ℝ)/Real.sqrt n,B.d+(h:ℝ)/Real.sqrt n,by linarith [B.ab],by linarith [B.cd]⟩
theorem shift_kernel (n h : ℕ) (B : Box) (z : Point) :
    z ∈ B.grid n ↔ z+lift h ∈ (shifted n h B).grid n := by
  unfold shifted
  by_cases pos : 0 < n
  · rw [Box.grid,Box.grid,LatticeMidpointSites.mem_iff B.ab.le B.cd.le pos,
      LatticeMidpointSites.mem_iff (by dsimp; linarith [B.ab]) (by dsimp; linarith [B.cd]) pos]
    dsimp [lift]
    push_cast
    simp only [add_div,Set.mem_Ico,add_le_add_iff_right,add_lt_add_iff_right]
    have e : z.2+h-(z.1+h)=z.2-z.1 := by ring
    rw [e]
  · have eq : n=0 := by omega
    subst n
    have empty (C : Box) : C.grid 0=∅ := by
      unfold Box.grid LatticeMidpointSites.sites
      ext z; simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false,not_exists]
      rintro ⟨r,i,j⟩ _
      have im := i.isLt
      simp [LatticeRectangleAxis.count,LatticeRectangleAxis.cut] at im
    simp [empty]
end LatticeLiftContinuity
end

section
namespace LatticeLiftedMesh
open Real LatticeWordSlacks LatticeLiftContinuity LatticeRectangleIntegral LatticeGaussianSkeleton
open LatticeSkeletonWallError LatticeDualKernel

theorem shifted_grid (n h : ℕ) (B : Box) :
    (shifted n h B).grid n = (B.grid n).image (fun z => z+lift h) := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z-lift h,(shift_kernel n h B _).mpr (by simpa using hz),sub_add_cancel ..⟩
  · rintro ⟨w,hw,rfl⟩; exact (shift_kernel n h B w).mp hw

theorem translate (n h : ℕ) (bs : List Box) (x y : Point) :
    kernel n (bs.map (shifted n h)) (x+lift h) (y+lift h) = kernel n bs x y := by
  induction bs generalizing x with
  | nil => simp [kernel,show y+lift h-(x+lift h)=y-x by abel]
  | cons B bs ih =>
    simp only [List.map_cons,kernel,shifted_grid,Finset.sum_image (fun _ _ _ _ e => add_right_cancel e)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ih,show z+lift h-(x+lift h)=z-x by abel]

theorem lower_lifted {n : ℕ} (hn : 2 ≤ n) (bs : List Box) (x y : Point) (h : ℕ)
    (small : (h:ℝ) ≤ 4*n) (hx : margin 0 x) (hy : margin 0 y)
    (good : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin 0 z) :
    (n:ℝ)*kernel n bs x y-((bs.length:ℝ)+1)*(4*Real.exp (-(h:ℝ)^2/(64*n))) ≤
      (n:ℝ)*transition false (x+lift h) (y+lift h) ((bs.length+1)*(4*n)) := by
  have lift_margin (z : Point) (hz : margin 0 z) : margin h (z+lift h) := by
    obtain ⟨a,b⟩ := hz; simp only [margin,lift,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_natCast]; constructor <;> linarith
  have inside : ∀ B ∈ bs.map (shifted n h),∀ z ∈ B.grid n, margin h z := by
    intro B hb z hz
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hb
    rw [shifted_grid] at hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact lift_margin w (good C hC w hw)
  simpa only [List.length_map,translate] using LatticeMeshLower.lower hn (Nat.cast_nonneg h) small
    (bs.map (shifted n h)) (x+lift h) (y+lift h) (lift_margin _ hx) (lift_margin _ hy) inside

/-- Compare the checkpoint law with the unshifted killed kernel at the same endpoints. -/
theorem lower {n m k : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hk : 0 < k) (bs : List Box) (x y : Point)
    (h : ℕ) (small : (h:ℝ) ≤ 4*n) {s : ℝ} (sp : 0 ≤ s) (sk : s ≤ 4*k) (hx : margin s x) (hy : margin s y)
    (good : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin 0 z) (time : k+4*m=(bs.length+1)*(4*n)) :
    (n:ℝ)*(kernel n bs x y-transition false x y ((bs.length+1)*(4*n))) ≤
      ((bs.length:ℝ)+1)*(4*Real.exp (-(h:ℝ)^2/(64*n)))+
      (n:ℝ)/m*(2*(h:ℝ)*(Real.sqrt (6*((k:ℝ)+1))/((k:ℝ)+1))+4*Real.exp (-s^2/(16*k))) := by
  have lo := lower_lifted hn bs x y h small ⟨sp.trans hx.1,sp.trans hx.2⟩ ⟨sp.trans hy.1,sp.trans hy.2⟩ good
  have gr := modulus (n:=m) hk x y h sp sk hx hy
  rw [time] at gr
  have ratio : 0 ≤ (n:ℝ)/m := by positivity
  have scaled := mul_le_mul_of_nonneg_left gr ratio
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at scaled
  linarith only [lo,scaled]
end LatticeLiftedMesh
end

section
namespace LatticeMeshScales
open Real Filter
open scoped Topology

noncomputable def error (p d : ℝ) := 4*p^16*Real.exp (-p^4/64) + 4*Real.sqrt 6/p +
  8*Real.exp (-(d^2*p^2)/64) + 4*Real.exp (-p^2/256)
theorem error_nonneg {p : ℝ} (hp : 0 ≤ p) (d : ℝ) : 0 ≤ error p d := by unfold error; positivity

theorem error_vanishes {d : ℝ} (hd : 0 < d) :
    Tendsto (fun p : ℕ => error p d) atTop (𝓝 0) := by
  have grows (k : ℕ) (h : k ≠ 0) : Tendsto (fun p : ℕ => (p:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop h).comp tendsto_natCast_atTop_atTop
  have four : Tendsto (fun p : ℕ => (p:ℝ)^4/64) atTop atTop := (grows 4 (by decide)).atTop_div_const (by norm_num)
  have term := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp four
  have first : Tendsto (fun p : ℕ => 4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)) atTop (𝓝 0) := by
    have h := term.const_mul (4*64^4:ℝ)
    simpa only [mul_zero] using h.congr (fun p => by dsimp; rw [neg_div]; ring)
  have second : Tendsto (fun p : ℕ => 4*Real.sqrt 6/(p:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have z := Real.tendsto_exp_neg_atTop_nhds_zero.comp (((grows 2 (by decide)).const_mul_atTop (show 0 < d^2 by positivity)).atTop_div_const (show (0:ℝ) < 64 by norm_num))
  have w := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((grows 2 (by decide)).atTop_div_const (show (0:ℝ) < 256 by norm_num))
  simpa [error,Function.comp_def,neg_div] using ((first.add second).add (z.const_mul 8)).add (w.const_mul 4)

theorem gradient {p n : ℝ} (hp : 0 < p) (np : 0 < n) {h : ℝ} (hn : h ≤ 2*p^2*Real.sqrt n) (h0 : 0 ≤ h) :
    h*(Real.sqrt (6*(4*p^6*n+1))/(4*p^6*n+1)) ≤ Real.sqrt 6/p := by
  let k := 4*p^6*n+1
  have kp : 0 < k := by dsimp [k]; positivity
  have sq : (2*p^3*Real.sqrt n)^2=4*p^6*n := by rw [mul_pow,Real.sq_sqrt np.le]; ring
  have sr : 2*p^3*Real.sqrt n ≤ Real.sqrt k := (Real.le_sqrt (by positivity) kp.le).mpr (by dsimp [k]; linarith only [sq])
  have rt : 0 < Real.sqrt k := Real.sqrt_pos.mpr kp
  change h*(Real.sqrt (6*k)/k) ≤ _
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
  have id : h*(Real.sqrt 6*Real.sqrt k/k)=h*Real.sqrt 6/Real.sqrt k := by
    field_simp; rw [Real.sq_sqrt kp.le]
  rw [id]
  apply (div_le_div_iff₀ rt hp).2
  have le : h*p ≤ Real.sqrt k := (mul_le_mul_of_nonneg_right hn hp.le).trans (by rw [show 2*p^2*Real.sqrt n*p=2*p^3*Real.sqrt n by ring]; exact sr)
  nlinarith only [mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg 6)]

noncomputable def squares (p : ℕ) (hp : 0 < p) :=
  List.replicate (p^8-1) (LatticeMeshUpper.box ((p:ℝ)^5) (by positivity))
theorem segments {p : ℕ} (hp : 0 < p) :
    (squares p hp).length+1=p^8 := by
  simp only [squares,List.length_replicate]
  have h : 0 < p^8 := by positivity
  omega

theorem good {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∀ B ∈ squares p hp, ∀ z ∈ B.grid n, LatticeSkeletonWallError.margin 0 z := by
  intro B hb z hz
  have eq := (List.mem_replicate.mp hb).2
  subst B
  have pos : (0:ℝ) ≤ (p:ℝ)^5 := by positivity
  have mem := (LatticeMidpointSites.mem_iff pos pos hn z).mp hz
  have rp : 0 < Real.sqrt n := by positivity
  constructor
  · simpa using (le_div_iff₀ rp).mp mem.1.1.1
  · simpa using (le_div_iff₀ rp).mp mem.1.2.1

theorem eventual_room (p d : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, (⌈p^2*Real.sqrt n⌉₊:ℝ) ≤ 4*n ∧ d*p^4*Real.sqrt n ≤ 4*(4*p^6*n) := by
  have grows := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop (p^2+1),grows.eventually_ge_atTop (d*p^4/(16*p^6)),eventually_ge_atTop 1] with n huge h hn
  have sr : 1 ≤ Real.sqrt n := by exact (Real.one_le_sqrt).2 (by exact_mod_cast hn)
  have a := Nat.ceil_lt_add_one (show 0 ≤ p^2*Real.sqrt n by positivity)
  have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
  dsimp only [Function.comp_apply] at huge h
  have dh := (div_le_iff₀ (by positivity : (0:ℝ)<16*p^6)).mp h
  constructor
  · nlinarith only [a,sq,sr,mul_le_mul_of_nonneg_right huge (Real.sqrt_nonneg n)]
  · have e : Real.sqrt n*(16*p^6)*Real.sqrt n=16*p^6*n := by rw [show Real.sqrt n*(16*p^6)*Real.sqrt n=16*p^6*(Real.sqrt n)^2 by ring,sq]
    linarith only [mul_le_mul_of_nonneg_right dh (Real.sqrt_nonneg n),e]
end LatticeMeshScales
end

section
namespace LatticeMeshComparison
open Real Filter LatticeMeshScales LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeSkeletonWallError LatticeWordSlacks
open scoped Topology

theorem lower_side {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) {d : ℝ} (dp : 0 < d) (x y : Point)
    (start : margin (d*(p:ℝ)^4*Real.sqrt n) x) (stop : margin (d*(p:ℝ)^4*Real.sqrt n) y)
    (space : (⌈(p:ℝ)^2*Real.sqrt n⌉₊:ℝ) ≤ 4*n)
    (width : d*(p:ℝ)^4*Real.sqrt n ≤ 4*(4*(p:ℝ)^6*n)) :
    ((p:ℝ)^8*n)*(kernel n (squares p (by omega)) x y - transition false x y (4*(p^8*n))) ≤
      4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)+4*Real.sqrt 6/p+8*Real.exp (-(d^2*(p:ℝ)^2)/64) := by
  let l := p^8
  let j := p^6
  let m := (l-j)*n
  let k := 4*j*n
  let h := ⌈(p:ℝ)^2*Real.sqrt n⌉₊
  let bs := squares p (by omega)
  have jp : 0 < j := by dsimp [j]; positivity
  have le : 2*j ≤ l := by
    dsimp [j,l]; rw [show p^8=p^6*p^2 by ring]; rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have mp : 0 < m := Nat.mul_pos (by omega) (by omega)
  have kp : 0 < k := by dsimp [k]; positivity
  have bits : bs.length+1=l := segments (by omega)
  have eq : k+4*m=(bs.length+1)*(4*n) := by
    rw [bits]; dsimp [k,m]; rw [show 4*j*n+4*((l-j)*n)=(j+(l-j))*(4*n) by ring,show j+(l-j)=l by omega]
  have castk : (k:ℝ)=4*(p:ℝ)^6*n := by dsimp [k,j]; push_cast; rfl
  have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
  have np : 0 < (n:ℝ) := by positivity
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have rpos : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hlow : (p:ℝ)^2*Real.sqrt n ≤ (h:ℝ) := Nat.le_ceil _
  have hhigh : (h:ℝ) ≤ 2*(p:ℝ)^2*Real.sqrt n := by
    have lo : 1 ≤ (p:ℝ)^2*Real.sqrt n := one_le_mul_of_one_le_of_one_le (by nlinarith) rpos
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (p:ℝ)^2*Real.sqrt n by positivity)]
  have c := LatticeLiftedMesh.lower hn mp kp bs x y h space (s:=d*(p:ℝ)^4*Real.sqrt n)
    (by positivity) (by rwa [castk]) start stop (good (by omega) (by omega)) eq
  have t : (bs.length+1)*(4*n)=4*(p^8*n) := by rw [bits]; dsimp [l]; ring
  rw [t,castk] at c
  have cl : (bs.length:ℝ)+1=(p:ℝ)^8 := by exact_mod_cast bits
  rw [cl] at c
  have u : Real.exp (-(h:ℝ)^2/(64*n)) ≤ Real.exp (-(p:ℝ)^4/64) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).2
    have v := sq_le_sq' (by linarith [Nat.cast_nonneg h (α:=ℝ),show 0 ≤ (p:ℝ)^2*Real.sqrt n by positivity] : -((h:ℝ)) ≤ (p:ℝ)^2*Real.sqrt n) hlow
    rw [mul_pow,sq] at v; nlinarith only [v]
  have e : -(d*(p:ℝ)^4*Real.sqrt n)^2/(16*(4*(p:ℝ)^6*n)) = -(d^2*(p:ℝ)^2)/64 := by
    rw [mul_pow,sq]; field_simp; ring
  rw [e] at c
  have g := gradient (by positivity : 0 < (p:ℝ)) np hhigh (Nat.cast_nonneg h)
  have frac : (p:ℝ)^8*((n:ℝ)/m) ≤ 2 := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    have z : p^8*n ≤ 2*m := by
      change l*n ≤ 2*((l-j)*n)
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega)
    exact_mod_cast z
  let E := Real.exp (-(d^2*(p:ℝ)^2)/64)
  have cost : 2*(h:ℝ)*(Real.sqrt (6*(4*(p:ℝ)^6*n+1))/(4*(p:ℝ)^6*n+1))+4*E ≤
      2*Real.sqrt 6/p+4*E := by simp only [div_eq_mul_inv] at g ⊢; linarith only [g]
  have v := mul_le_mul frac cost (by dsimp [E]; positivity) (by norm_num : (0:ℝ) ≤ 2)
  have w := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (p:ℝ)^8)
  dsimp only [E] at v
  have z := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*(p:ℝ)^16)
  dsimp only [bs] at w
  simp only [div_eq_mul_inv] at v w z ⊢
  linarith only [v,w,z]

end LatticeMeshComparison
end

section
namespace LatticeMeshTruncation
open Real Filter LatticeMeshScales LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeSkeletonWallError LatticeWordSlacks
open scoped Topology
def under (a : ℝ) (x : Point) := (x.1:ℝ) ≤ a ∧ (x.2:ℝ) ≤ a

theorem upper_side {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) (x y : Point) (per : compatible x)
    (start : under ((p:ℝ)^5*Real.sqrt n/4) x) (stop : under ((p:ℝ)^5*Real.sqrt n/4) y) :
    ((p:ℝ)^8*n)*(transition false x y (4*(p^8*n)) - kernel n (squares p (by omega)) x y) ≤
      4*Real.exp (-(p:ℝ)^2/256) := by
  let M := (p:ℝ)^5
  let H := ⌈M*Real.sqrt n⌉-1
  have q : p^8-1+1=p^8 := by simpa [squares] using segments (p:=p) (by omega)
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have rp := Real.sqrt_nonneg (n:ℝ)
  have rt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have mpos : 4 ≤ M := by dsimp [M]; nlinarith only [show (2:ℝ)^5 ≤ (p:ℝ)^5 by gcongr]
  have big : 4 ≤ M*Real.sqrt n := by nlinarith [mul_le_mul_of_nonneg_left rt (by linarith : 0 ≤ M)]
  have top : (H:ℝ) < M*Real.sqrt n := by dsimp [H]; push_cast; linarith [Int.ceil_lt_add_one (M*Real.sqrt n)]
  have low : M*Real.sqrt n-1 ≤ (H:ℝ) := by dsimp [H]; push_cast; linarith [Int.le_ceil (M*Real.sqrt n)]
  have room (z : Point) (ok : under (M*Real.sqrt n/4) z) : margin (M*Real.sqrt n/2) ((H,H)-z) := by
    obtain ⟨a,b⟩ := ok
    simp only [margin,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    constructor <;> linarith
  have width : M*Real.sqrt n/2 ≤ 4*((p^8-1+1)*n:ℕ) := by
    rw [q]; push_cast
    have sq := Real.sq_sqrt (Nat.cast_nonneg n (α:=ℝ))
    have sr : Real.sqrt n ≤ (n:ℝ) := by nlinarith only [rt,sq,mul_le_mul_of_nonneg_right rt rp]
    have le : M ≤ (p:ℝ)^8 := by dsimp [M]; exact pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith only [mul_le_mul le sr rp (by positivity : (0:ℝ) ≤ (p:ℝ)^8),show 0 ≤ (p:ℝ)^8*n by positivity]
  have e := LatticeMeshUpper.upper hn (by dsimp [M]; positivity : 0 < M) top (p^8-1) x y per
    (by positivity : 0 ≤ M*Real.sqrt n/2) width (room _ start) (room _ stop)
  rw [q,show p^8*(4*n)=4*(p^8*n) by ring] at e
  push_cast at e
  have expEq : -(M*Real.sqrt n/2)^2/(64*((p:ℝ)^8*n)) = -(p:ℝ)^2/256 := by
    dsimp [M]; rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp; ring
  rwa [expEq] at e
end LatticeMeshTruncation
end

section
namespace LatticeInteriorSequences
open Real Filter LatticeRectangleIntegral LatticeWordSlacks
open scoped Topology
def dilate (t : ℝ) (X : ℝ × ℝ) := (t*X.1,t*X.2)
def positive (X : ℝ × ℝ) := 0 < X.1 ∧ 0 < X.2

lemma progression {l : ℕ} (hl : 0 < l) (r : ℕ) :
    Tendsto (fun n : ℕ => l*n+r) atTop atTop := by
  apply tendsto_atTop.mpr; intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  have le : n ≤ l*n := by simpa using Nat.mul_le_mul_right n hl
  omega

theorem progression_limit {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) {l : ℕ} (hl : 0 < l) (r : ℕ) :
    converges (fun n => x (l*n+r)) (dilate (Real.sqrt l) X) := by
  have grow := progression hl r
  have tail : Tendsto (fun n : ℕ => (r:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ratios : Tendsto (fun n : ℕ => Real.sqrt (l*n+r:ℕ)/Real.sqrt n) atTop (𝓝 (Real.sqrt l)) := by
    have lim := (tail.const_add (l:ℝ)).sqrt
    rw [add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←Real.sqrt_div (by positivity)]
    push_cast; congr 1; field_simp
  have coord (f : Point → ℤ) (a : ℝ)
      (h : Tendsto (fun n : ℕ => (f (x n):ℝ)/Real.sqrt n) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => (f (x (l*n+r)):ℝ)/Real.sqrt n) atTop (𝓝 (Real.sqrt l*a)) := by
    apply (ratios.mul (h.comp grow)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p : 0 < l*n+r := by positivity
    dsimp; field_simp
  exact ⟨grow.eventually hx.1,coord Prod.fst _ hx.2.1,coord Prod.snd _ hx.2.2⟩
theorem translated {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) {z : Point} (hz : compatible z) :
    converges (fun n => x n+z) X := by
  have root := LatticeRectangleAxis.root_grows
  have coord (f : ℕ → ℤ) (a : ℝ) (c : ℤ) (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => ((f n+c:ℤ):ℝ)/Real.sqrt n) atTop (𝓝 a) := by
    have zero : Tendsto (fun n : ℕ => (c:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root
    simpa only [Int.cast_add,add_div,add_zero] using h.add zero
  exact ⟨hx.1.mono (fun _ h => LatticeSkeletonEvents.compatible_add h hz),coord _ _ _ hx.2.1,coord _ _ _ hx.2.2⟩

theorem eventually_admits {x : ℕ → Point} {X : ℝ × ℝ} (hx : converges x X) (pos : positive X) (w : Word) :
    ∀ᶠ n in atTop, LatticeWordSurvival.admits false (x n) w := by
  have each (k : Fin (w.length+1)) : ∀ᶠ n : ℕ in atTop, good (x n+shift (w.take k.val)) := by
    let z := shift (w.take k.val)
    have coord (f : ℕ → ℤ) {a : ℝ} (c : ℤ) (pa : 0 < a) (h : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 a)) :
        ∀ᶠ n : ℕ in atTop, 0 ≤ f n+c := by
      have zero : Tendsto (fun n : ℕ => (c:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
      have lim := h.add zero
      rw [add_zero] at lim
      filter_upwards [lim.eventually_const_lt pa,eventually_ge_atTop 1] with n hn np
      rw [←add_div] at hn
      have g := (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hn
      exact_mod_cast (show (0:ℝ) ≤ f n+c by linarith)
    filter_upwards [coord _ z.1 pos.1 hx.2.1,coord _ z.2 pos.2 hx.2.2] with n a b
    exact ⟨a,b⟩
  filter_upwards [eventually_all.mpr each] with n h
  intro k hk
  exact h ⟨k,by omega⟩
theorem residues {l : ℕ} (hl : 0 < l) (Q : ℕ → Prop) (h : ∀ r : Fin l, ∀ᶠ n : ℕ in atTop, Q (l*n+r)) :
    ∀ᶠ n : ℕ in atTop, Q n := by
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_all.mpr h)
  filter_upwards [eventually_ge_atTop (l*N)] with n hn
  have le : N ≤ n/l := (Nat.le_div_iff_mul_le hl).mpr (by rwa [Nat.mul_comm])
  simpa [Nat.mul_div_cancel_left',Nat.div_add_mod] using bound (n/l) le ⟨n%l,Nat.mod_lt _ hl⟩
end LatticeInteriorSequences
end

section
namespace LatticeInteriorApprox
open Real Filter LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel LatticeSkeletonWallError
open LatticeWordSlacks LatticeInteriorSequences LatticeMeshScales LatticeMeshTruncation
open scoped Topology
noncomputable def approx (p : ℕ) (X Y : ℝ × ℝ) : ℝ :=
  if hp : 0 < p then (p:ℝ)^8*gaussianKernel (squares p hp) (dilate ((p:ℝ)^4) X) (dilate ((p:ℝ)^4) Y) else 0
def near (d : ℝ) (p : ℕ) (X : ℝ × ℝ) := d < X.1 ∧ d < X.2 ∧ X.1 < (p:ℝ)/4 ∧ X.2 < (p:ℝ)/4
theorem bounds {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) {X : ℝ × ℝ} (nearX : near d p X)
    (x : ℕ → Point) (conv : converges x (dilate ((p:ℝ)^4) X)) :
    ∀ᶠ n : ℕ in atTop, margin (d*(p:ℝ)^4*Real.sqrt n) (x n) ∧ under ((p:ℝ)^5*Real.sqrt n/4) (x n) := by
  have coord (f : ℕ → ℤ) (u : ℝ) (lo : d < u) (hi : u < (p:ℝ)/4)
      (c : Tendsto (fun n : ℕ => (f n:ℝ)/Real.sqrt n) atTop (𝓝 ((p:ℝ)^4*u))) :
      ∀ᶠ n : ℕ in atTop, d*(p:ℝ)^4*Real.sqrt n ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ (p:ℝ)^5*Real.sqrt n/4 := by
    have pos : 0 < (p:ℝ)^4 := by positivity
    have low := c.eventually_const_lt (mul_lt_mul_of_pos_left lo pos)
    have high := c.eventually_lt_const (mul_lt_mul_of_pos_left hi pos)
    filter_upwards [low,high,eventually_ge_atTop 1] with n a b hn
    have rp : 0 < Real.sqrt n := by positivity
    have a' := (lt_div_iff₀ rp).mp a
    have b' := (div_lt_iff₀ rp).mp b
    constructor <;> linarith only [a',b']
  filter_upwards [coord _ _ nearX.1 nearX.2.2.1 conv.2.1,coord _ _ nearX.2.1 nearX.2.2.2 conv.2.2] with n a b
  exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩
theorem blocks {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) (X Y : ℝ × ℝ)
    (nx : near d p X) (ny : near d p Y) (x y : ℕ → Point)
    (cx : converges x (dilate ((p:ℝ)^4) X)) (cy : converges y (dilate ((p:ℝ)^4) Y))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |((p:ℝ)^8*n)*transition false (x n) (y n) (4*(p^8*n))-approx p X Y| < error p d+ε := by
  let bs := squares p (by omega)
  have lim := (finite_mesh bs x y _ _ cx cy).const_mul ((p:ℝ)^8)
  have l := Metric.tendsto_nhds.mp lim ε ep
  filter_upwards [l,bounds hp dp nx x cx,bounds hp dp ny y cy,cx.1,eventual_room (p:ℝ) d (by positivity),eventually_ge_atTop 2]
    with n close h1 h2 per room hn
  have lo := LatticeMeshComparison.lower_side hp hn dp (x n) (y n) h1.1 h2.1 room.1 room.2
  have hi := upper_side hp hn (x n) (y n) per h1.2 h2.2
  dsimp only [bs] at close
  rw [Real.dist_eq,abs_lt] at close
  rw [approx,dif_pos (show 0 < p by omega),abs_lt]
  unfold error
  have nonneg : 0 ≤ 4*(p:ℝ)^16*Real.exp (-(p:ℝ)^4/64)+4*Real.sqrt 6/p+8*Real.exp (-(d^2*(p:ℝ)^2)/64) := by positivity
  constructor <;> linarith only [lo,hi,close.1,close.2,nonneg,Real.exp_pos (-(p:ℝ)^2/256)]
end LatticeInteriorApprox
end

section
namespace LatticeInteriorAllTimes
open Filter Real LatticeInteriorApprox LatticeInteriorSequences LatticeRectangleIntegral LatticeMeshScales
open LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeDualKernel
open scoped Topology Classical

theorem average_bound (k : ℕ) (F : Word → ℝ) {A b : ℝ} (h : ∀ w, w.length=k → |F w-A| ≤ b) :
    |avg k F-A| ≤ b := by
  have lo := mono k (f:=fun _ => A-b) (g:=F) (fun w hw => by linarith only [(abs_le.mp (h w hw)).1])
  have hi := mono k (f:=F) (g:=fun _ => A+b) (fun w hw => by linarith only [(abs_le.mp (h w hw)).2])
  rw [LatticeWallExit.constant] at lo hi
  rw [abs_le]; constructor <;> linarith

theorem all_times {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (dp : 0 < d) (X Y : ℝ × ℝ)
    (nx : near d p X) (ny : near d p Y) (x y : ℕ → Point) (cx : converges x X) (cy : converges y Y)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)*transition false (x n) (y n) (4*n)-approx p X Y| < error p d+ε := by
  let l := p^8
  have lp : 0 < l := by dsimp [l]; positivity
  apply residues lp
  intro r
  let N (n : ℕ) := l*n+r.val
  let a (n : ℕ) := x (N n)
  let b (n : ℕ) := y (N n)
  have factor : Real.sqrt l=(p:ℝ)^4 := by
    dsimp [l]; push_cast; rw [show (p:ℝ)^8=((p:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have ax := progression_limit cx lp r.val
  have by' := progression_limit cy lp r.val
  rw [factor] at ax by'
  have pos : positive (dilate ((p:ℝ)^4) X) :=
    ⟨mul_pos (by positivity) (dp.trans nx.1),mul_pos (by positivity) (dp.trans nx.2.1)⟩
  let k := 4*r.val
  have h (u : Fin k → Fin 3) :
      ∀ᶠ n in atTop, admits false (a n) (List.ofFn u) ∧
      |((p:ℝ)^8*n)*transition false (a n+shift (List.ofFn u)) (b n) (4*(l*n))-approx p X Y| < error p d+ε/2 := by
    have cp := LatticeSkeletonEvents.period (n:=r.val) (List.ofFn u) (by simp [k])
    exact (eventually_admits ax pos (List.ofFn u)).and (blocks hp dp X Y nx ny _ _ (translated ax cp) by' (by linarith))
  have tiny : Tendsto (fun n : ℕ => (r.val:ℝ)/(N n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (progression lp r.val))
  filter_upwards [eventually_all.mpr h,tiny.eventually_lt_const (show 0 < ε/2 by linarith),eventually_ge_atTop 1]
    with n all small hn
  let F (w : Word) := if admits false (a n) w then transition false (walkEnd false (a n) w) (b n) (4*(l*n)) else 0
  have law : transition false (a n) (b n) (4*N n)=avg k F := by
    rw [show 4*N n=k+4*(l*n) by dsimp [N,k]; ring,LatticeKernelEndpointGradient.split]
  have points (w : Word) (hw : w.length=k) : |((p:ℝ)^8*n)*F w-approx p X Y| ≤ error p d+ε/2 := by
    let u (i : Fin k) := w[i.val]'(by omega)
    have eq : List.ofFn u=w := by subst k; apply List.ext_getElem <;> simp [u,hw]
    have data := all u
    rw [eq] at data
    simpa only [F,if_pos data.1,walkEnd,Bool.false_eq_true,if_false] using data.2.le
  have mid := average_bound k _ points
  rw [scale,←law] at mid
  have np : 0 < (N n:ℝ) := by
    have hN : 0 < N n := by dsimp [N]; positivity
    exact_mod_cast hN
  have cap := LatticeKernelEndpointGradient.bounds false (N n) (a n) (b n)
  have extra : (r.val:ℝ)*transition false (a n) (b n) (4*N n) ≤ (r.val:ℝ)/N n := by
    apply (le_div_iff₀ np).mpr
    linarith only [mul_le_mul_of_nonneg_left cap.2 (Nat.cast_nonneg r.val (α:=ℝ))]
  have nn := mul_nonneg (Nat.cast_nonneg r.val (α:=ℝ)) cap.1
  change |(N n:ℝ)*transition false (a n) (b n) (4*N n)-approx p X Y| < _
  have id : (N n:ℝ)=(p:ℝ)^8*n+r.val := by dsimp [N,l]; push_cast; rfl
  rw [id,abs_lt]
  constructor <;> linarith only [(abs_le.mp mid).1,(abs_le.mp mid).2,nn,extra,small,ep]
end LatticeInteriorAllTimes
end

section
namespace LatticeQuadrantLocalLimit
open Real Filter LatticeRectangleIntegral LatticeInteriorSequences LatticeInteriorApprox LatticeMeshScales
open LatticeWordSlacks LatticeDualKernel
open scoped Topology Classical

theorem close (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) (x y : ℕ → Point)
    (cx : converges x X) (cy : converges y Y) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)*transition false (x n) (y n) (4*n)-approx p X Y| < ε := by
  let d := min (min X.1 X.2) (min Y.1 Y.2)/2
  have low : 0 < min (min X.1 X.2) (min Y.1 Y.2) := lt_min (lt_min px.1 px.2) (lt_min py.1 py.2)
  have dp : 0 < d := by dsimp [d]; positivity
  have bd : d < min (min X.1 X.2) (min Y.1 Y.2) := by dsimp [d]; linarith
  obtain ⟨⟨dx,dx'⟩,dy,dy'⟩ := (lt_min_iff.mp bd).imp lt_min_iff.mp lt_min_iff.mp
  have high (a : ℝ) : ∀ᶠ p : ℕ in atTop, a < (p:ℝ)/4 :=
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4)).eventually_gt_atTop a
  filter_upwards [(error_vanishes dp).eventually_lt_const (show 0 < ε/2 by linarith),
    eventually_ge_atTop 2,high X.1,high X.2,high Y.1,high Y.2] with p tiny hp a b c e
  filter_upwards [LatticeInteriorAllTimes.all_times hp dp X Y ⟨dx,dx',a,b⟩ ⟨dy,dy',c,e⟩ x y cx cy (ε:=ε/2) (by linarith)] with n h
  linarith

noncomputable def sample (X : ℝ × ℝ) (n : ℕ) : Point :=
  (LatticeLatticeSampling.rounded X.1 n,LatticeLatticeSampling.rounded X.2 n)
lemma sample_converges (X : ℝ × ℝ) : converges (sample X) X := by
  exact ⟨Eventually.of_forall (fun n => dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)),
    LatticeLatticeSampling.rounded_limit _,LatticeLatticeSampling.rounded_limit _⟩

theorem approximants (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) :
    ∃ K : ℝ, Tendsto (fun p : ℕ => approx p X Y) atTop (𝓝 K) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.mp (close X Y px py _ _ (sample_converges X) (sample_converges Y)
    (ε:=ε/2) (by linarith))
  refine ⟨N,?_⟩
  intro p hp q hq
  obtain ⟨n,a,b⟩ := ((hN p hp).and (hN q hq)).exists
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [(abs_lt.mp a).1,(abs_lt.mp a).2,(abs_lt.mp b).1,(abs_lt.mp b).2]

noncomputable def density (X Y : ℝ × ℝ) : ℝ :=
  if h : positive X ∧ positive Y then (approximants X Y h.1 h.2).choose else 0

/-- The same interior density is obtained for every pair of approximating lattice sequences. -/
theorem two_wall (X Y : ℝ × ℝ) (px : positive X) (py : positive Y) (x y : ℕ → Point)
    (cx : converges x X) (cy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density X Y)) := by
  have lim : Tendsto (fun p : ℕ => approx p X Y) atTop (𝓝 (density X Y)) := by
    unfold density; rw [dif_pos ⟨px,py⟩]; exact (approximants X Y px py).choose_spec
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half : 0 < ε/2 := by linarith
  obtain ⟨p,h,far⟩ := ((close X Y px py x y cx cy half).and (Metric.tendsto_nhds.mp lim _ half)).exists
  filter_upwards [h] with n hn
  rw [Real.dist_eq,abs_lt] at far ⊢
  constructor <;> linarith only [far.1,far.2,(abs_lt.mp hn).1,(abs_lt.mp hn).2]
end LatticeQuadrantLocalLimit
end

section
namespace LatticeQuadrantCompatible
open Real Filter LatticeWordSlacks LatticeDualKernel LatticeRectangleIntegral LatticeInteriorSequences
open scoped Topology

def scales (x : ℕ → Point) (X : ℝ × ℝ) :=
  Tendsto (fun n : ℕ => ((x n).1:ℝ)/Real.sqrt n) atTop (𝓝 X.1) ∧
    Tendsto (fun n : ℕ => ((x n).2:ℝ)/Real.sqrt n) atTop (𝓝 X.2)

theorem compare (t : ℕ) (x y v : Point) (hv : good v) :
    transition false x y t ≤ transition false (x+v) (y+v) t := by
  classical
  rw [forward,forward,show y+v-(x+v)=y-x by abel]
  apply LatticeWordExpectation.mono
  intro w _
  have ok (g : legal x w) : legal (x+v) w := by
    intro i hi
    obtain ⟨a,b⟩ := g i hi
    obtain ⟨va,vb⟩ := hv
    dsimp [good] at *; exact ⟨by omega,by omega⟩
  unfold LatticeBridgeSplit.kept
  split_ifs <;> norm_num <;> tauto

def adjust (x : Point) : Point := (0,(x.1-x.2)%4)
lemma adjusted (x : Point) : compatible (x+adjust x) := by dsimp [compatible,adjust]; omega
lemma second_ok {x y : Point} (per : compatible (y-x)) : compatible (y+adjust x) := by
  dsimp [compatible,adjust] at *; omega
lemma small (x : ℕ → Point) (z : ℕ → Point) (Z : ℝ × ℝ) (hz : scales z Z) :
    scales (fun n => z n+adjust (x n)) Z := by
  have tiny : Tendsto (fun n : ℕ => (((adjust (x n)).2:ℝ)/Real.sqrt n)) atTop (𝓝 0) := by
    have const : Tendsto (fun n : ℕ => 4/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
    apply squeeze_zero (fun n : ℕ => div_nonneg (by exact_mod_cast (show 0 ≤ (adjust (x n)).2 by dsimp [adjust]; omega)) (Real.sqrt_nonneg n))
      (fun n : ℕ => div_le_div_of_nonneg_right (by exact_mod_cast (show (adjust (x n)).2 ≤ 4 by dsimp [adjust]; omega)) (Real.sqrt_nonneg n)) const
  constructor
  · simpa [adjust] using hz.1
  · simpa only [Prod.snd_add,Int.cast_add,add_div,add_zero] using hz.2.add tiny

theorem local_limit {X Y : ℝ × ℝ} (px : positive X) (py : positive Y)
    (x y : ℕ → Point) (cx : scales x X) (cy : scales y Y)
    (per : ∀ᶠ n in atTop, compatible (y n-x n)) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (LatticeQuadrantLocalLimit.density X Y)) := by
  let u (n : ℕ) := x n+adjust (x n)
  let v (n : ℕ) := y n+adjust (x n)
  have ux : converges u X := ⟨Eventually.of_forall (fun n => adjusted (x n)),small x x X cx⟩
  have vy : converges v Y := ⟨per.mono (fun n hn => second_ok hn),small x y Y cy⟩
  let c : Point := (-4,-4)
  have cp : compatible c := by dsimp [compatible,c]; norm_num
  have upper := LatticeQuadrantLocalLimit.two_wall X Y px py u v ux vy
  have lower := LatticeQuadrantLocalLimit.two_wall X Y px py _ _ (translated ux cp) (translated vy cp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro n
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    let b := -(adjust (x n)+c)
    have bp : good b := by dsimp [b,adjust,c,good]; constructor <;> omega
    have e := compare (4*n) (u n+c) (v n+c) b bp
    have Xeq : u n+c+b=x n := by dsimp [u,b]; abel
    have Yeq : v n+c+b=y n := by dsimp [v,b]; abel
    rwa [Xeq,Yeq] at e
  · intro n
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply compare
    dsimp [adjust,good]; exact ⟨le_rfl,by omega⟩
end LatticeQuadrantCompatible
end

#print axioms LatticeDiagonalTranslation.diagonal

#print axioms LatticeLiftContinuity.modulus

#print axioms LatticeLiftedMesh.lower

#print axioms LatticeMeshScales.error_vanishes

#print axioms LatticeInteriorAllTimes.all_times

#print axioms LatticeQuadrantLocalLimit.approximants

#print axioms LatticeQuadrantCompatible.local_limit
