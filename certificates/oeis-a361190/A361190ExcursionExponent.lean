import A361190InteriorBridge
import A361190DeepEntrance

namespace LatticeWordKernel
open LatticeWordSlacks (Word Point)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeKernelBox

theorem admits_append (r : Bool) (x : Point) (u v : Word) :
    admits r x (u++v) ↔ admits r x u ∧ admits r (walkEnd r x u) v := by
  induction u generalizing x with
  | nil =>
    have nil : LatticeWordSlacks.shift []=0 := by decide
    have eq : walkEnd r x []=x := by simp [walkEnd,nil]
    have h (a : Word) : admits r x a → admits r x [] := by
      intro e k hk
      have p := e 0 (by omega)
      simpa [eq] using p
    simp only [List.nil_append,eq]
    exact ⟨fun a => ⟨h v a,a⟩,And.right⟩
  | cons i u ih =>
    have e : walkEnd r x (i::u)=walkEnd r (walkEnd r x [i]) u := walk_append r x [i] u
    simp only [List.cons_append,cons,ih,e,and_assoc]

noncomputable def evolve (r : Bool) (n : ℕ) (f : Point → ℝ) (x : Point) : ℝ := by
  classical exact avg n (fun w => if admits r x w then f (walkEnd r x w) else 0)

theorem add (r : Bool) (n m : ℕ) (f : Point → ℝ) (x : Point) :
    evolve r (n+m) f x=evolve r n (evolve r m f) x := by
  classical
  unfold evolve
  rw [append]
  congr 1; funext u
  by_cases p : admits r x u
  · simp [admits_append,walk_append,p]
  · simp [admits_append,p,LatticeWallExit.constant]

theorem nonneg (r : Bool) (n : ℕ) {f : Point → ℝ} (nn : ∀ y, 0 ≤ f y) (x : Point) :
    0 ≤ evolve r n f x := by
  classical
  unfold evolve
  calc
    0 = avg n (fun _ => 0) := (LatticeWallExit.constant n 0).symm
    _ ≤ _ := mono _ (fun w _ => by split <;> first | exact nn _ | rfl)

theorem restrict (r : Bool) (n : ℕ) (x : Point) (S : Finset Point) {f : Point → ℝ} {c : ℝ}
    (nn : ∀ y,0 ≤ f y) (lo : ∀ y ∈ S,c ≤ f y) :
    c*mass r x S n ≤ evolve r n f x := by
  classical
  unfold evolve mass
  rw [←scale]
  apply mono
  intro w _; by_cases h : admits r x w
  · by_cases s : walkEnd r x w ∈ S
    · simpa [h,s] using lo _ s
    · simp [h,s,nn]
  · simp [h]
end LatticeWordKernel

namespace LatticeCorridorChain
open LatticeWordSlacks (Word Point)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeKernelBox LatticeCorridorBlock LatticeWordKernel LatticeInteriorKernel

def upper (N : ℕ) (ts : List ℕ) := (ts.map (fun t => t+4*(t/N))).sum
def clock (ts : List ℕ) := (ts.map (fun t => 4*t^2)).sum
def valid (A : ℝ) (N : ℕ) (b : ℝ) : List ℕ → Prop
  | [] => True
  | t::ts => 2*N ≤ t ∧ A*t ≤ b ∧ valid A N (b+t) ts

def area (x y : Point) (low hi : ℕ) : Prop :=
  (low:ℤ) ≤ y.1-x.1 ∧ y.1-x.1 ≤ (hi:ℤ) ∧ (low:ℤ) ≤ y.2-x.2 ∧ y.2-x.2 ≤ (hi:ℤ) ∧
    4 ∣ (y-x).2-(y-x).1

theorem compose {x y z : Point} {a b c d : ℕ} (h : area x y a b) (k : area y z c d) :
    area x z (a+c) (b+d) := by
  obtain ⟨a1,a2,a3,a4,⟨u,hu⟩⟩ := h
  obtain ⟨b1,b2,b3,b4,⟨v,hv⟩⟩ := k
  simp only [Prod.fst_sub,Prod.snd_sub] at hu hv
  exact ⟨by omega,by omega,by omega,by omega,⟨u+v,by simp only [Prod.fst_sub,Prod.snd_sub]; omega⟩⟩

/-- Arbitrary deterministic sequences of admissible inward blocks can be joined;
    the final rectangle retains a fixed factor of probability per block. -/
theorem chain {A : ℝ} (ap : 0 < A) (room : 32 ≤ lowerConstant 2*A^2) {N : ℕ} (n4 : 4 ≤ N)
    (r : Bool) (ts : List ℕ) (x : Point) {b c : ℝ} (bc : 0 ≤ c) (ok : valid A N b ts)
    (h1 : b ≤ (x.1:ℝ)) (h2 : b ≤ (x.2:ℝ)) (g : LatticeTiltBarrier.good x)
    (f : Point → ℝ) (nn : ∀ z,0 ≤ f z) (last : ∀ z,area x z ts.sum (upper N ts) → c ≤ f z) :
    (lowerConstant 2/(8*(N:ℝ)^2))^ts.length*c ≤ evolve r (clock ts) f x := by
  classical
  let q := lowerConstant 2/(8*(N:ℝ)^2)
  have qp : 0 ≤ q := by dsimp [q]; positivity [positive 2]
  induction ts generalizing x b with
  | nil =>
    have nil : LatticeWordSlacks.shift []=0 := by decide
    have stay : admits r x [] := by simpa [admits,walkEnd,nil] using g
    have e := last x (by simp [area,upper])
    simpa [clock,evolve,avg,stay,walkEnd,nil] using e
  | cons t ts ih =>
    obtain ⟨nt,at0,next⟩ := ok
    let S := places x t (t/N)
    have hmass := inward n4 nt ap room r x (at0.trans h1) (at0.trans h2)
    have cont (y : Point) (hy : y ∈ S) :
        q^ts.length*c ≤ evolve r (clock ts) f y := by
      obtain ⟨i1,i2,j1,j2,e⟩ := bounds hy
      have deep1 : b+t ≤ (y.1:ℝ) := by linarith [show (t:ℝ) ≤ (y.1:ℝ)-x.1 by exact_mod_cast i1]
      have deep2 : b+t ≤ (y.2:ℝ) := by linarith [show (t:ℝ) ≤ (y.2:ℝ)-x.2 by exact_mod_cast j1]
      have gy : LatticeTiltBarrier.good y := by
        obtain ⟨gx,gy⟩ := g
        exact ⟨by omega,by omega⟩
      apply ih y next deep1 deep2 gy
      intro z hz; apply last
      have one : area x y t (t+4*(t/N)) := by
        unfold area; push_cast; exact ⟨i1,i2,j1,j2,e⟩
      simpa [upper] using compose one hz
    have cut := restrict r (4*t^2) x S (nonneg r (clock ts) nn) cont
    have mul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ q^ts.length*c by positivity)
    change q^(ts.length+1)*c ≤ evolve r (4*t^2+clock ts) f x
    rw [add,pow_succ]
    change q ≤ mass r x S (4*t^2) at hmass
    change (q^ts.length*c)*q ≤ (q^ts.length*c)*mass r x S (4*t^2) at mul
    linarith only [mul,cut]
end LatticeCorridorChain

namespace LatticeDyadicSchedule
open LatticeCorridorChain

/-- L blocks of length 4t² at each scale, doubling t after each group. -/
def schedule (L t : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => List.replicate L t ++ schedule L (2*t) k

theorem duration_append (u v : List ℕ) : clock (u++v)=clock u+clock v := by simp [clock]
theorem duration_group (L t : ℕ) : clock (List.replicate L t)=L*(4*t^2) := by simp [clock]
theorem length (L t k : ℕ) : (schedule L t k).length=L*k := by
  induction k generalizing t with
  | zero => simp [schedule]
  | succ k ih => simp [schedule,ih]; ring

theorem total (L t k : ℕ) : (schedule L t k).sum+L*t=L*t*2^k := by
  induction k generalizing t with
  | zero => simp [schedule]
  | succ k ih =>
    simp only [schedule,List.sum_append,List.sum_replicate,smul_eq_mul,pow_succ]
    nlinarith only [ih (2*t)]

theorem duration (L t k : ℕ) : 3*clock (schedule L t k)+4*L*t^2=4*L*(t*2^k)^2 := by
  induction k generalizing t with
  | zero => simp [schedule,clock]
  | succ k ih =>
    rw [schedule,duration_append,duration_group,pow_succ 2 k]
    nlinarith only [ih (2*t)]

theorem width (N : ℕ) (ts : List ℕ) : N*upper N ts ≤ (N+4)*ts.sum := by
  induction ts with
  | nil => simp [upper]
  | cons t ts ih =>
    change N*((t+4*(t/N))+upper N ts) ≤ (N+4)*(t+ts.sum)
    nlinarith only [ih,Nat.div_mul_le_self t N]

private theorem group_ok {A b : ℝ} (N t : ℕ) (big : 2*N ≤ t) (depth : A*t ≤ b)
    (L : ℕ) (tail : List ℕ) (rest : valid A N (b+L*t) tail) :
    valid A N b (List.replicate L t ++ tail) := by
  induction L generalizing b with
  | zero => simpa using rest
  | succ L ih =>
    rw [List.replicate_succ,List.cons_append]
    refine ⟨big,depth,ih (by linarith) ?_⟩
    convert rest using 1 <;> push_cast <;> ring

theorem valid_schedule {A : ℝ} (N L t k : ℕ) (big : 2*N ≤ t) (fast : A ≤ L) {b : ℝ} (depth : A*t ≤ b) :
    valid A N b (schedule L t k) := by
  induction k generalizing t b with
  | zero => trivial
  | succ k ih =>
    rw [schedule]
    apply group_ok N t big depth
    apply ih (2*t) (by omega)
    push_cast
    linarith only [depth,mul_le_mul_of_nonneg_right fast (show (0:ℝ) ≤ t by positivity)]
end LatticeDyadicSchedule

namespace LatticeReturnJoin
open LatticeWordSlacks (Word Point shift)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeWordKernel

noncomputable def delta (y z : Point) : ℝ := if z=y then 1 else 0

theorem atom (r : Bool) (x y : Point) (n : ℕ) : evolve r n (delta y) x=transition r x y n := by
  classical
  unfold evolve transition delta
  congr 1; funext w; split_ifs <;> aesop

/-- Evolving first towards a free endpoint z and then towards a fixed target y is
    equivalent to evolving backwards from y with the forward transition to the new endpoint. -/
theorem switch (x y : Point) (n m : ℕ) :
    evolve false n (fun z => transition false z y m) x =
    evolve true m (fun z => transition false x z n) y := by
  classical
  calc
    _ = evolve false (n+m) (delta y) x := by
      rw [add]
      have e : evolve false m (delta y)=fun z => transition false z y m := by funext z; rw [atom]
      rw [e]
    _ = transition true y x (m+n) := by rw [atom,dual,Nat.add_comm]
    _ = evolve true m (fun z => transition false x z n) y := by
      rw [←atom,add]; congr 1; funext z; rw [atom,dual]

theorem join (o : Point) (h m : ℕ) :
    transition false o o (h+(m+h)) =
      evolve false h (fun x => evolve true h (fun y => transition false x y m) o) o := by
  rw [←atom,add]
  congr 1; funext x
  rw [add]
  have e : evolve false h (delta o)=fun z => transition false z o h := by funext z; rw [atom]
  rw [e,switch]
end LatticeReturnJoin

namespace LatticeEntranceTransfer
open LatticeWordSlacks (Word Point shift length_counts)
open LatticeWordExpectation LatticeWordSurvival LatticeWordKernel LatticeTiltBarrier LatticeStripStop

theorem power_eq (r : Bool) (n : ℕ) (x : Point) (f : Point → ℝ) (off : ∀ y, ¬good y → f y=0) :
    power good r f n x=evolve r n f x := by
  classical
  induction n generalizing x with
  | zero =>
    have nil : shift []=0 := by decide
    have p : admits r x [] ↔ good x := by simp [admits,walkEnd,nil]
    by_cases g : good x <;> simp [power,evolve,avg,p,g,walkEnd,nil,off x]
  | succ n ih =>
    have eq (i : Fin 3) (w : Word) : walkEnd r x (i::w)=walkEnd r (walkEnd r x [i]) w := walk_append r x [i] w
    rw [power]
    by_cases g : good x
    · have fold (i : Fin 3) (w : Word) : (if admits r x (i::w) then f (walkEnd r x (i::w)) else 0)=
          (if admits r (walkEnd r x [i]) w then f (walkEnd r (walkEnd r x [i]) w) else 0) := by
        rw [eq,cons]; simp only [g,true_and]
      simp only [if_pos g,evolve,avg,fold]
      have step (i : Fin 3) : avg n (fun w => if admits r (walkEnd r x [i]) w then f (walkEnd r (walkEnd r x [i]) w) else 0)=
          power good r f n (walkEnd r x [i]) := (ih _).symm
      simp_rw [step]
      rcases x with ⟨a,b⟩; cases r <;> simp [walkEnd,sign,free,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
    · simp [g,evolve,avg,cons,LatticeWallExit.constant]

theorem residue (r : Bool) (n : ℕ) (w : Word) (hw : w.length=4*n) :
    4 ∣ (walkEnd r 0 w).2-(walkEnd r 0 w).1 := by
  have len := length_counts w
  cases r
  · refine ⟨(w.count 1:ℤ)-n,?_⟩
    simp [walkEnd,shift]; omega
  · refine ⟨(n:ℤ)-w.count 1,?_⟩
    simp [walkEnd,shift]; omega

theorem extract (r : Bool) (n : ℕ) (f : Point → ℝ) (c B d : ℝ)
    (nn : ∀ x, 0 ≤ f x) (bound : ∀ x, good x → d ≤ LatticeHarmonicLift.depth x → LatticeGaussian.level x ≤ B →
      4 ∣ x.2-x.1 → c ≤ f x) :
    c*power good r (LatticeDeepEntrance.gate B d) (4*n) 0 ≤ evolve r (4*n) f 0 := by
  classical
  rw [power_eq r _ _ _ (by intro y hy; simp [LatticeDeepEntrance.gate,hy])]
  unfold evolve
  rw [←scale]
  apply mono
  intro w hw
  by_cases p : admits r 0 w
  · simp only [if_pos p,LatticeDeepEntrance.gate]
    split
    · rename_i h; simpa using bound _ h.1 h.2.1 h.2.2 (residue _ _ _ hw)
    · simpa using nn (walkEnd r 0 w)
  · simp [p]
end LatticeEntranceTransfer

namespace LatticeCornerAssembly
open LatticeWordSlacks (Point)
open LatticeWordKernel LatticeDualKernel LatticeEntranceTransfer LatticeCorridorChain LatticeInteriorKernel
open LatticeTiltBarrier LatticeHarmonicLift LatticeGaussian LatticeDeepEntrance LatticeStripStop

def reaches (B d : ℝ) (N : ℕ) (ts : List ℕ) (y : Point) : Prop :=
  ∃ x : Point, good x ∧ d ≤ depth x ∧ level x ≤ B ∧ 4 ∣ x.2-x.1 ∧ area x y ts.sum (upper N ts)

noncomputable def deepMass (r : Bool) (n : ℕ) (B d : ℝ) := power good r (gate B d) (4*n) 0

theorem deep_nn (r : Bool) (n : ℕ) (B d : ℝ) : 0 ≤ deepMass r n B d := by
  unfold deepMass; rw [power_eq r _ _ _ (by intro y hy; simp [gate,hy])]
  exact nonneg r _ (fun z => by unfold gate; split <;> norm_num) _

theorem arrive {A : ℝ} (ap : 0 < A) (room : 32 ≤ lowerConstant 2*A^2) {N : ℕ} (n4 : 4 ≤ N)
    (r : Bool) (ts : List ℕ) (n : ℕ) (B d : ℝ) (ok : valid A N (d-2) ts)
    (f : Point → ℝ) {c : ℝ} (cp : 0 ≤ c) (nn : ∀ z,0 ≤ f z)
    (last : ∀ z,reaches B d N ts z → c ≤ f z) :
    ((lowerConstant 2/(8*(N:ℝ)^2))^ts.length*c)*deepMass r n B d ≤
      evolve r (4*n+clock ts) f 0 := by
  rw [add]
  apply extract r n _ _ B d (nonneg r _ nn)
  intro x gx dx hB hper
  have minle := le_min_iff.mp dx
  exact chain ap room n4 r ts x cp ok (by linarith [minle.1]) (by linarith [minle.2]) gx f nn
    (fun y hy => last y ⟨x,gx,dx,hB,hper,hy⟩)

theorem pair {A : ℝ} (ap : 0 < A) (room : 32 ≤ lowerConstant 2*A^2) {N : ℕ} (n4 : 4 ≤ N)
    (ts : List ℕ) (n m : ℕ) (B d : ℝ) (ok : valid A N (d-2) ts)
    {c : ℝ} (cp : 0 ≤ c) (middle : ∀ x y, reaches B d N ts x → reaches B d N ts y →
      c ≤ transition false x y m) :
    (lowerConstant 2/(8*(N:ℝ)^2))^(2*ts.length)*c*deepMass false n B d*deepMass true n B d ≤
      transition false 0 0 ((4*n+clock ts)+(m+(4*n+clock ts))) := by
  let q := lowerConstant 2/(8*(N:ℝ)^2)
  have qnn : 0 ≤ q := by dsimp [q]; positivity [positive 2]
  have nn (x y : Point) : 0 ≤ transition false x y m := by
    rw [←LatticeReturnJoin.atom]; exact nonneg false m (fun z => by unfold LatticeReturnJoin.delta; split <;> norm_num) _
  rw [LatticeReturnJoin.join]
  have back (x : Point) (h : reaches B d N ts x) := arrive ap room n4 true ts n B d ok
    (fun y => transition false x y m) cp (nn x) (fun y hy => middle x y h hy)
  have dpos := deep_nn true n B d
  have cpos : 0 ≤ (q^ts.length*c)*deepMass true n B d := by positivity
  have front := arrive ap room n4 false ts n B d ok _ cpos (fun x => nonneg true _ (nn x) _) back
  convert front using 1
  change q^(2*ts.length)*c*deepMass false n B d*deepMass true n B d=_
  rw [two_mul,pow_add]; ring
end LatticeCornerAssembly

namespace LatticeCornerGeometry
open LatticeWordSlacks (Point)
open LatticeCornerAssembly LatticeCorridorChain LatticeTiltBarrier LatticeGaussian LatticeHarmonicLift
open LatticeKernelBox LatticeDualKernel LatticeInteriorKernel

theorem features {B d : ℝ} {N : ℕ} {ts : List ℕ} {z : Point} (h : reaches B d N ts z) :
    (ts.sum:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ B+upper N ts ∧
    (ts.sum:ℝ) ≤ (z.2:ℝ) ∧ (z.2:ℝ) ≤ B+upper N ts ∧ 4 ∣ z.2-z.1 := by
  obtain ⟨x,⟨gx,gy⟩,_,bound,⟨i,hi⟩,a,b,c,e,⟨j,hj⟩⟩ := h
  unfold level at bound
  have gx' : (0:ℝ) ≤ x.1 := by exact_mod_cast gx
  have gy' : (0:ℝ) ≤ x.2 := by exact_mod_cast gy
  have b' : (z.1:ℝ)-x.1 ≤ upper N ts := by exact_mod_cast b
  have e' : (z.2:ℝ)-x.2 ≤ upper N ts := by exact_mod_cast e
  have cast {k : ℕ} {v : ℤ} (h : (k:ℤ) ≤ v) : (k:ℝ) ≤ (v:ℝ) := by exact_mod_cast h
  exact ⟨cast (by omega),by linarith,
    cast (by omega),by linarith,⟨i+j,by
      simp only [Prod.snd_sub,Prod.fst_sub] at hj; omega⟩⟩

theorem middle {B d : ℝ} {N : ℕ} {ts : List ℕ} {m : ℕ} (hm : 2 ≤ m)
    {K A : ℝ} (kp : 0 ≤ K) (ap : 0 < A) (scale : 16*K^2 ≤ (m:ℝ)) (room : 32 ≤ lowerConstant K*A^2)
    (deep : A*Real.sqrt m ≤ ts.sum) (narrow : B+upper N ts-ts.sum ≤ K*Real.sqrt m)
    (x y : Point) (hx : reaches B d N ts x) (hy : reaches B d N ts y) :
    lowerConstant K/(2*(m:ℝ)) ≤ transition false x y (4*m) := by
  obtain ⟨a,b,c,e,⟨u,hu⟩⟩ := features hx
  obtain ⟨f,g,h,i,⟨v,hv⟩⟩ := features hy
  apply both hm kp ap scale room false x y (deep.trans a) (deep.trans c) (deep.trans f) (deep.trans h)
  · exact ⟨v-u,by simp only [Prod.snd_sub,Prod.fst_sub]; omega⟩
  · simp only [Prod.fst_sub,Int.cast_sub]; apply abs_le.mpr; constructor <;> linarith
  · simp only [Prod.snd_sub,Int.cast_sub]; apply abs_le.mpr; constructor <;> linarith
end LatticeCornerGeometry

namespace LatticeFiniteReturn
open LatticeCornerAssembly LatticeCorridorChain LatticeDyadicSchedule LatticeInteriorKernel
open LatticeDualKernel LatticeExcursionSplit LatticeWordSurvival LatticeWordExpectation
open OMA.S_oeis_a361190

theorem registered (n : ℕ) : transition false 0 0 (4*n) = (a n:ℝ)/64^n := by
  rw [forward,←mass]
  congr 1

/-- An explicit finite return lower bound in terms of two already controlled deep entrance probabilities. -/
theorem lower {A J K : ℝ} (ap : 0 < A) (room : 32 ≤ lowerConstant 2*A^2) {N : ℕ} (n4 : 4 ≤ N)
    {ts : List ℕ} {n m v : ℕ} {B d : ℝ} (ok : valid A N (d-2) ts)
    (hm : 2 ≤ m) (kp : 0 ≤ K) (jp : 0 < J) (scale : 16*K^2 ≤ (m:ℝ)) (away : 32 ≤ lowerConstant K*J^2)
    (deep : J*Real.sqrt m ≤ ts.sum) (narrow : B+upper N ts-ts.sum ≤ K*Real.sqrt m)
    (time : (4*v+clock ts)+(4*m+(4*v+clock ts))=4*n) :
    (lowerConstant 2/(8*(N:ℝ)^2))^(2*ts.length)*(lowerConstant K/(2*(m:ℝ)))*
      deepMass false v B d*deepMass true v B d ≤ (a n:ℝ)/64^n := by
  have p := pair ap room n4 ts v (4*m) B d ok (by positivity [positive K])
    (LatticeCornerGeometry.middle hm kp jp scale away deep narrow)
  rwa [time,registered] at p
end LatticeFiniteReturn

namespace LatticeScheduleParameters
open LatticeDyadicSchedule LatticeCorridorChain

theorem choose_scale {s : ℝ} {M t : ℕ} (mp : 0 < M) (tp : 0 < t) (small : 8*M*(t:ℝ) ≤ s) :
    ∃ k : ℕ, 8*M*((t:ℝ)*2^k) ≤ s ∧ s ≤ 16*M*((t:ℝ)*2^k) := by
  have pos : 0 < 8*(M:ℝ)*t := by positivity
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (x:=s/(8*(M:ℝ)*t)) ((one_le_div pos).2 small)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨k,?_,?_⟩
  · have h := (le_div_iff₀ pos).mp lo
    linarith only [h]
  · have h := (div_lt_iff₀ pos).mp hi
    rw [pow_succ] at h
    linarith only [h]

theorem clock_mod (ts : List ℕ) : 4 ∣ clock ts := by
  induction ts with
  | nil => simp [clock]
  | cons t ts ih => exact dvd_add (dvd_mul_right ..) ih

structure Fit (n m v : ℕ) (N : ℕ) (ts : List ℕ) (B J : ℝ) : Prop where
  time : (4*v+clock ts)+(4*m+(4*v+clock ts))=4*n
  middle : n ≤ 2*m
  small : m ≤ n
  deep : J*Real.sqrt m ≤ ts.sum
  narrow : B+upper N ts-ts.sum ≤ Real.sqrt m

theorem fit {n v M t N k : ℕ} {J B : ℝ} (mp : 0 < M) (jp : 0 ≤ J)
    (large : 32*J ≤ M) (mesh : 8*M ≤ N) (start : 32*(M:ℝ)*t ≤ Real.sqrt n)
    (low : 8*M*((t:ℝ)*2^k) ≤ Real.sqrt n) (high : Real.sqrt n ≤ 16*M*((t:ℝ)*2^k))
    (early : 16*v ≤ n) (rad : 8*B ≤ Real.sqrt n) :
    ∃ m, Fit n m v N (schedule (M^2) t k) B J := by
  let ts := schedule (M^2) t k
  have coords := total (M^2) t k
  have steps := duration (M^2) t k
  have wc := width N ts
  obtain ⟨u,hu⟩ := clock_mod ts
  change clock ts=4*u at hu
  change (ts.sum)+M^2*t=M^2*t*2^k at coords
  change 3*clock ts+4*M^2*t^2=4*M^2*(t*2^k)^2 at steps
  have cr : (ts.sum:ℝ)+(M:ℝ)^2*t=M^2*t*2^k := by exact_mod_cast coords
  have st : 12*(u:ℝ)+4*(M:ℝ)^2*t^2=4*M^2*(t*2^k)^2 := by
    rw [hu] at steps
    exact_mod_cast (show 12*u+4*M^2*t^2=4*M^2*(t*2^k)^2 by nlinarith only [steps])
  have sq := Real.sq_sqrt (Nat.cast_nonneg n)
  have nr : (0:ℝ) ≤ M := by positivity
  have scaled := mul_self_le_mul_self (by positivity : 0 ≤ 8*(M:ℝ)*(t*2^k)) low
  have timeU : 16*u ≤ n := by
    exact_mod_cast (show 16*(u:ℝ) ≤ n by nlinarith [sq_nonneg ((M:ℝ)*t)])
  let m := n-2*(v+u)
  have mid : n ≤ 2*m := by dsimp [m]; omega
  have sml : m ≤ n := Nat.sub_le ..
  refine ⟨m,⟨by change (4*v+clock ts)+(4*m+(4*v+clock ts))=4*n; rw [hu]; dsimp [m]; omega,mid,sml,?_,?_⟩⟩
  · have root := Real.sqrt_le_sqrt (show (m:ℝ) ≤ n by exact_mod_cast sml)
    have s1 := mul_le_mul_of_nonneg_left high nr
    have s2 := mul_le_mul_of_nonneg_left start nr
    have jsize := mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg (n:ℝ))
    have jroot := mul_le_mul_of_nonneg_left root jp
    change J*Real.sqrt m ≤ (ts.sum:ℝ)
    nlinarith only [s1,s2,jsize,jroot,cr]
  · have wr : (N:ℝ)*(upper N ts) ≤ (N+4)*ts.sum := by exact_mod_cast wc
    have summax := mul_le_mul_of_nonneg_left low nr
    have meshR : 8*(M:ℝ) ≤ N := by exact_mod_cast mesh
    have base : (ts.sum:ℝ) ≤ (M:ℝ)*Real.sqrt n/8 := by nlinarith [mul_nonneg (sq_nonneg (M:ℝ)) (Nat.cast_nonneg t)]
    have sqM := Real.sq_sqrt (Nat.cast_nonneg m)
    have md : (n:ℝ) ≤ 2*m := by exact_mod_cast mid
    have smroot : Real.sqrt n ≤ 2*Real.sqrt m := by nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sqrt_nonneg (m:ℝ)]
    have Np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have spread : (upper N ts:ℝ)-ts.sum ≤ Real.sqrt n/8 := by
      apply (mul_le_mul_iff_right₀ Np).mp
      nlinarith only [wr,base,mul_le_mul_of_nonneg_right meshR (Real.sqrt_nonneg (n:ℝ)),mul_nonneg nr (Real.sqrt_nonneg (n:ℝ))]
    change B+(upper N ts:ℝ)-ts.sum ≤ Real.sqrt m
    linarith [Real.sqrt_nonneg (m:ℝ)]
end LatticeScheduleParameters

namespace LatticeAsymptoticScales
open Filter Real LatticeRadialTail

noncomputable def rounded (s : ℝ) (n : ℕ) := ⌊(n:ℝ)^s⌋₊
theorem rounded_le (s : ℝ) (n : ℕ) : (rounded s n:ℝ) ≤ (n:ℝ)^s := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem grow (s : ℝ) (p : 0 < s) : Tendsto (fun n : ℕ => (n:ℝ)^s) atTop atTop :=
  (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop

theorem absorb {a b : ℝ} (h : a < b) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  filter_upwards [(grow (b-a) (by linarith)).eventually_ge_atTop C,eventually_ge_atTop 1] with n e hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have m := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg np.le a)
  rwa [←Real.rpow_add np,sub_add_cancel] at m

theorem rounded_grow {s : ℝ} (h : 0 < s) : Tendsto (rounded s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [(grow s h).eventually_ge_atTop (k:ℝ)] with n e
  exact Nat.le_floor e

theorem half_round {s : ℝ} (h : 0 < s) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^s ≤ 2*(rounded s n:ℝ) := by
  filter_upwards [(rounded_grow h).eventually_ge_atTop 1] with n hn
  have e := Nat.lt_floor_add_one ((n:ℝ)^s)
  change (n:ℝ)^s < (rounded s n:ℝ)+1 at e
  have one : (1:ℝ) ≤ rounded s n := by exact_mod_cast hn
  linarith

structure Ready (n v t : ℕ) (M N : ℕ) (A η : ℝ) : Prop where
  depth : A*t ≤ ((4*v:ℕ):ℝ)^(1/2-η/2)-2
  start : 32*(M:ℝ)*t ≤ Real.sqrt n
  stage : 2*N ≤ t
  early : 16*v ≤ n
  radius : 8*cutoff (4*v) ≤ Real.sqrt n
  mild : (n:ℝ)^(1/2-2*η) ≤ 2*(t:ℝ)

theorem ready {η : ℝ} (hp : 0 < η) (small : η < 1/8) (A : ℝ) (ap : 0 ≤ A) (M N : ℕ) :
    ∀ᶠ n : ℕ in atTop, Ready n (rounded (1-η) n) (rounded (1/2-2*η) n) M N A η := by
  let a := 1-η
  let b := 1/2-2*η
  let c := 1/2-η/2
  let e := η/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have r1 : b < a*c := by dsimp [a,b,c]; nlinarith [sq_nonneg η]
  have r2 : a*(1/2+e) < 1/2 := by dsimp [a,e]; nlinarith [sq_nonneg η]
  have four : Tendsto (fun n => 4*rounded a n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k; filter_upwards [(rounded_grow ha).eventually_ge_atTop k] with n hn; omega
  filter_upwards [half_round ha,half_round hb,(rounded_grow hb).eventually_ge_atTop (2*N),
    (four.eventually (cutoff_le he)),absorb r1 (A+2),
    absorb (by dsimp [b]; linarith : b < 1/2) (32*M),
    absorb (by dsimp [a]; linarith : a < 1) 16,absorb r2 (64* (4:ℝ)^(1/2+e)),
    eventually_ge_atTop 1] with n vlo tlo big cut deep start early rad hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have np1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have vu := rounded_le a n
  have tu := rounded_le b n
  have one := Real.one_le_rpow np1 hb.le
  have lower := Real.rpow_le_rpow (Real.rpow_nonneg np.le a)
    (show (n:ℝ)^a ≤ 4*(rounded a n:ℝ) by linarith [show (0:ℝ) ≤ rounded a n by positivity]) hc.le
  rw [←Real.rpow_mul np.le] at lower
  have upper := Real.rpow_le_rpow (by positivity : 0 ≤ 4*(rounded a n:ℝ))
    (mul_le_mul_of_nonneg_left vu (by norm_num : (0:ℝ) ≤ 4)) (show 0 ≤ 1/2+e by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Real.rpow_nonneg np.le a),←Real.rpow_mul np.le] at upper
  refine ⟨?_,?_,big,?_,?_,tlo⟩
  · push_cast; change A*rounded b n ≤ (4*(rounded a n:ℝ))^c-2
    linarith [mul_le_mul_of_nonneg_left tu ap]
  · rw [Real.sqrt_eq_rpow]; exact (mul_le_mul_of_nonneg_left tu (by positivity)).trans start
  · rw [Real.rpow_one] at early
    exact_mod_cast (show 16*(rounded a n:ℝ) ≤ n by linarith)
  · rw [Real.sqrt_eq_rpow]
    push_cast at cut
    linarith only [cut,upper,rad]
end LatticeAsymptoticScales

namespace LatticeDeepMassScale
open Filter Real LatticeAsymptoticScales LatticeCornerAssembly LatticeDeepEntrance LatticeRadialTail
open LatticeHarmonicProfile (order order_pos)

noncomputable def source (η : ℝ) (r : Bool) (n : ℕ) :=
  let v := rounded (1-η) n
  deepMass r v (cutoff (4*v)) (((4*v:ℕ):ℝ)^(1/2-η/2))

theorem entrance {η : ℝ} (ep : 0 < η) (small : η < 1/8) (r : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)^((1+η)*(order/2))*source η r n := by
  obtain ⟨c,cp,data⟩ := deep_entrance r 0 (by decide) (show 0 < η/2 by positivity)
  have grows := rounded_grow (by linarith : 0 < 1-η)
  have four : Tendsto (fun n => 4*rounded (1-η) n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k; filter_upwards [grows.eventually_ge_atTop k] with n e; omega
  have logs := (isLittleO_log_rpow_atTop ep).bound zero_lt_one
  refine ⟨c,cp,?_⟩
  filter_upwards [four.eventually data,tendsto_natCast_atTop_atTop.eventually logs,
    (ready ep small 1 (by norm_num) 1 1),grows.eventually_ge_atTop 1,eventually_ge_atTop 1] with n val lg rd v1 n1
  let v := rounded (1-η) n
  have vpos : 0 < 4*v := by dsimp [v]; omega
  have vp : 0 < ((4*v:ℕ):ℝ) := by exact_mod_cast vpos
  have vp1 : 1 ≤ ((4*v:ℕ):ℝ) := by exact_mod_cast vpos
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have prev := rd.early
  have vlen : ((4*v:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*v ≤ n by dsimp [v]; omega)
  have lpos := Real.log_nonneg vp1
  have ln := Real.log_le_log vp vlen
  have nlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast n1)
  simp only [Real.norm_eq_abs,abs_of_nonneg nlog,one_mul,abs_of_nonneg (Real.rpow_nonneg np.le _)] at lg
  have b := mul_le_mul vlen (ln.trans lg) lpos np.le
  have p := Real.rpow_le_rpow (mul_nonneg vp.le lpos) b (half_pos order_pos).le
  have eq : (n:ℝ)*(n:ℝ)^η=(n:ℝ)^(1+η) := by rw [Real.rpow_add np,Real.rpow_one]
  rw [eq,←Real.rpow_mul np.le] at p
  change c ≤ (((4*v:ℕ):ℝ)*Real.log (4*v:ℕ))^(order/2)*source η r n at val
  exact val.trans (mul_le_mul_of_nonneg_right p (deep_nn ..))
end LatticeDeepMassScale

namespace LatticeCorridorCost
open LatticeDyadicSchedule

theorem cost {n M t k j : ℕ} {η q : ℝ} (np : 0 < n) (mp : 0 < M)
    (low : 8*M*((t:ℝ)*2^k) ≤ Real.sqrt n)
    (mild : (n:ℝ)^(1/2-2*η) ≤ 2*(t:ℝ)) (qlo : 1/(2:ℝ)^j ≤ q) :
    1 ≤ (n:ℝ)^(4*η*(M:ℝ)^2*j)*q^(2*(schedule (M^2) t k).length) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  have big : 1 ≤ (M:ℝ) := by exact_mod_cast mp
  have sk : (n:ℝ)^(1/2-2*η)*(2:ℝ)^k ≤ Real.sqrt n := by
    have s1 := mul_le_mul_of_nonneg_right mild (show 0 ≤ (2:ℝ)^k by positivity)
    have s2 := mul_le_mul_of_nonneg_right big (show 0 ≤ (t:ℝ)*2^k by positivity)
    linarith [show (0:ℝ) ≤ (t:ℝ)*2^k by positivity]
  rw [Real.sqrt_eq_rpow] at sk
  have factor : (n:ℝ)^(1/2-2*η)*(n:ℝ)^(2*η)=(n:ℝ)^(1/2:ℝ) := by rw [←Real.rpow_add pos]; congr 1; ring
  rw [←factor] at sk
  have dy := (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos pos _)).mp sk
  let L := 2*M^2
  have bigpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^k) dy (j*L)
  have qpos : (0:ℝ) < 2^j := by positivity
  have one : 1 ≤ 2^j*q := by have e := (div_le_iff₀ qpos).mp qlo; linarith only [e]
  have ample := one_le_pow₀ one (n:=k*L)
  have id : ((2:ℝ)^j)^(k*L)=(2^k)^(j*L) := by rw [←pow_mul,←pow_mul]; congr 1; ring
  have eq : (n:ℝ)^(4*η*(M:ℝ)^2*j)=((n:ℝ)^(2*η))^(j*L) := by
    rw [←Real.rpow_natCast ((n:ℝ)^(2*η)) (j*L),←Real.rpow_mul pos.le]; congr 1; dsimp [L]; push_cast; ring
  rw [mul_pow,id] at ample
  rw [length,show 2*(M^2*k)=k*L by dsimp [L]; ring,eq]
  apply ample.trans
  exact mul_le_mul_of_nonneg_right bigpow (pow_nonneg (le_trans (by positivity) qlo) _)
end LatticeCorridorCost

namespace LatticeCornerRate
open Filter Real LatticeInteriorKernel LatticeDyadicSchedule LatticeScheduleParameters LatticeAsymptoticScales
open LatticeDeepMassScale LatticeCorridorChain LatticeCornerAssembly LatticeRadialTail
open LatticeHarmonicProfile (order order_pos)
open OMA.S_oeis_a361190

private theorem margin (K : ℝ) : ∃ A : ℝ, 0 < A ∧ 32 ≤ lowerConstant K*A^2 := by
  have cp := positive K
  let A := 32/lowerConstant K+1
  have big : 1 ≤ A := by dsimp [A]; linarith [div_pos (by norm_num : (0:ℝ) < 32) cp]
  have bnd : 32 ≤ lowerConstant K*A := by dsimp [A]; field_simp; nlinarith
  refine ⟨A,by linarith,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left big (show 0 ≤ lowerConstant K*A by linarith),bnd]

theorem above {β : ℝ} (hβ : 1+order < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^β*((a n:ℝ)/64^n) := by
  obtain ⟨A,ap,room⟩ := margin 2
  obtain ⟨J,jp,away⟩ := margin 1
  obtain ⟨M,mbig⟩ := exists_nat_ge (max (32*J) (A+1))
  have size : 32*J ≤ M := (le_max_left ..).trans mbig
  have mA : A+1 ≤ M := (le_max_right ..).trans mbig
  have mp : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  have fast : A ≤ ((M^2:ℕ):ℝ) := by push_cast; nlinarith [show (1:ℝ) ≤ M by exact_mod_cast mp,sq_nonneg ((M:ℝ)-1)]
  let N := 8*M
  have n4 : 4 ≤ N := by dsimp [N]; omega
  let q := lowerConstant 2/(8*(N:ℝ)^2)
  have qp : 0 < q := by dsimp [q]; positivity [positive 2]
  obtain ⟨j,jlo⟩ := exists_pow_lt_of_lt_one qp (by norm_num : (1/2:ℝ) < 1)
  have qlo : 1/(2:ℝ)^j ≤ q := by simpa only [one_div_pow] using jlo.le
  let D := 4*(M:ℝ)^2*j+order
  have dp : 0 < D := by dsimp [D]; positivity [order_pos]
  let η := min (1/16) ((β-1-order)/(2*D))
  have ep : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have small : η < 1/8 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have budget : 4*η*(M:ℝ)^2*j+1+(1+η)*order ≤ β := by
    have e : η ≤ (β-1-order)/(2*D) := min_le_right .. 
    have b := (le_div_iff₀ (by positivity)).mp e
    dsimp [D] at b
    nlinarith only [b,hβ]
  obtain ⟨cf,cfp,ef⟩ := entrance ep small false
  obtain ⟨cr,crp,er⟩ := entrance ep small true
  refine ⟨(lowerConstant 1/2)*cf*cr,by positivity [positive 1],?_⟩
  filter_upwards [ready ep small A ap.le M N,ef,er,eventually_ge_atTop 64] with n ready' f rev n64
  let v := rounded (1-η) n
  let t := rounded (1/2-2*η) n
  let B := cutoff (4*v)
  let d := ((4*v:ℕ):ℝ)^(1/2-η/2)
  have rd : Ready n v t M N A η := ready'
  have tp : 0 < t := by have := rd.stage; omega
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k,lo,hi⟩ := choose_scale mp tp (show 8*M*(t:ℝ) ≤ Real.sqrt n by
    linarith [rd.start,mul_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) (Nat.cast_nonneg t)])
  let ts := schedule (M^2) t k
  obtain ⟨m,fit'⟩ := fit mp jp.le size (by rfl : 8*M ≤ N) rd.start lo hi rd.early rd.radius
  have ft : Fit n m v N ts B J := fit'
  have ok := valid_schedule N (M^2) t k rd.stage fast rd.depth
  have nm := ft.middle
  have m16 : 16 ≤ m := by omega
  have mreal : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have law := LatticeFiniteReturn.lower ap room n4 (B:=B) ok (by omega : 2 ≤ m)
    (K:=1) (by norm_num) jp (by norm_num; exact_mod_cast m16) away ft.deep (by simpa using ft.narrow) ft.time
  have cost := LatticeCorridorCost.cost (by omega : 0 < n) mp lo rd.mild qlo
  let price := q^(2*ts.length)
  let loss := 4*η*(M:ℝ)^2*j
  let power := (1+η)*(order/2)
  change 1 ≤ (n:ℝ)^loss*price at cost
  change cf ≤ (n:ℝ)^power*source η false n at f
  change cr ≤ (n:ℝ)^power*source η true n at rev
  change price*(lowerConstant 1/(2*(m:ℝ)))*source η false n*source η true n ≤ _ at law
  have modal : lowerConstant 1/2 ≤ n*(lowerConstant 1/(2*(m:ℝ))) := by
    have h := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast ft.small)
      (show 0 ≤ lowerConstant 1/(2*(m:ℝ)) by positivity [positive 1])
    have eq : (m:ℝ)*(lowerConstant 1/(2*(m:ℝ)))=lowerConstant 1/2 := by field_simp
    rwa [eq] at h
  have h1 := mul_le_mul cost modal (by positivity [positive 1]) (by linarith : 0 ≤ (n:ℝ)^loss*price)
  have h2 := mul_le_mul h1 f cfp.le (mul_nonneg (by linarith only [cost]) (le_trans (by positivity [positive 1]) modal))
  have h3 := mul_le_mul h2 rev crp.le (mul_nonneg (mul_nonneg (by linarith only [cost]) (le_trans (by positivity [positive 1]) modal)) (cfp.le.trans f))
  have expid : (n:ℝ)^loss*(n:ℝ)*((n:ℝ)^power*(n:ℝ)^power)=(n:ℝ)^(loss+1+power+power) := by
    rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_add np,Real.rpow_one]; ring
  have e1 := mul_le_mul_of_nonneg_left law (show 0 ≤ (n:ℝ)^(loss+1+power+power) by positivity)
  rw [←expid] at e1
  have e2 := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    (show loss+1+power+power ≤ β by dsimp [loss,power]; linarith only [budget])
  have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ (a n:ℝ)/64^n by positivity)
  rw [←expid] at e3
  linarith only [h3,e1,e3]
end LatticeCornerRate

namespace LatticeExcursionLog
open Filter Real OMA.S_oeis_a361190 LatticeHarmonicProfile LatticeCornerRate
open scoped Topology

theorem above_cone_exponent {β : ℝ} (h : 1+order < β) :
    Tendsto (fun n : ℕ => (n:ℝ)^β*((a n:ℝ)/64^n)) atTop atTop := by
  obtain ⟨t,lo,hi⟩ := exists_between h
  obtain ⟨c,cp,bound⟩ := above lo
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [bound,(LatticeAsymptoticScales.grow (β-t) (by linarith)).eventually_ge_atTop (M/c),
    eventually_ge_atTop 1] with n b e hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have s := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg np.le (β-t))
  rw [←mul_assoc,←Real.rpow_add np,sub_add_cancel] at s
  have m := (div_le_iff₀ cp).mp e
  linarith only [s,m]

/-- The exact subexponential power for the registered A361190 count. -/
theorem logarithmic_exponent :
    Tendsto (fun n : ℕ => Real.log ((a n:ℝ)/64^n)/Real.log n) atTop (𝓝 (-(1+order))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have upper := LatticeExcursionRate.below_cone_exponent (β:=1+order-ε/2) (by
    change 1+order-ε/2 < 1+order; linarith)
  have lower := above_cone_exponent (β:=1+order+ε/2) (by linarith)
  filter_upwards [upper.eventually_lt_const zero_lt_one,lower.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n u l hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let R := (a n:ℝ)/64^n
  change (n:ℝ)^(1+order-ε/2)*R < 1 at u
  change 1 ≤ (n:ℝ)^(1+order+ε/2)*R at l
  have rp : 0 < R := by
    by_contra! bad
    have p := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg np.le (1+order+ε/2)) bad
    linarith only [p,l]
  have lb := Real.log_le_log zero_lt_one l
  have ub := Real.log_lt_log (mul_pos (Real.rpow_pos_of_pos np _) rp) u
  rw [Real.log_mul (Real.rpow_pos_of_pos np _).ne' rp.ne',Real.log_rpow np,Real.log_one] at lb ub
  rw [Real.dist_eq,abs_lt]
  change -ε < Real.log R/Real.log n-(-(1+order)) ∧ Real.log R/Real.log n-(-(1+order)) < ε
  have l1 := div_le_div_of_nonneg_right lb lp.le
  have u1 := div_lt_div_of_pos_right ub lp
  simp only [zero_div,add_div,mul_div_assoc,div_self lp.ne',mul_one] at l1 u1
  constructor <;> linarith
end LatticeExcursionLog

#print axioms LatticeFiniteReturn.lower
#print axioms LatticeCornerRate.above
#print axioms LatticeExcursionLog.above_cone_exponent
#print axioms LatticeExcursionLog.logarithmic_exponent
