import A361190SurvivalUpper
import A361190CatalanBounds

namespace LatticeWordExpectation
open Finset LatticeWordSlacks

noncomputable def avg (n : ℕ) (f : Word → ℝ) : ℝ :=
  match n with
  | 0 => f []
  | k+1 => avg k (fun w => f (0::w))/4+avg k (fun w => f (1::w))/4+avg k (fun w => f (2::w))/2

theorem mono {f g : Word → ℝ} (n : ℕ) (h : ∀ w,w.length=n → f w≤g w) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [avg]; gcongr <;> apply ih <;> intro w hw <;> apply h <;> simp [hw]

theorem scale (n : ℕ) (c : ℝ) (f : Word → ℝ) : avg n (fun w => c*f w)=c*avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem linear (n : ℕ) (f g h : Word → ℝ) :
    avg n (fun w => f w/4+g w/4+h w/2) = avg n f/4+avg n g/4+avg n h/2 := by
  induction n generalizing f g h with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem append (n m : ℕ) (f : Word → ℝ) :
    avg (n+m) f=avg n (fun u => avg m (fun v => f (u++v))) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih => simp only [Nat.succ_add,avg,ih,List.cons_append]

theorem commute (n m : ℕ) (f : Word → Word → ℝ) :
    avg n (fun u => avg m (f u))=avg m (fun v => avg n (fun u => f u v)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,linear,ih]

theorem reverse (n : ℕ) (f : Word → ℝ) : avg n (fun w => f w.reverse)=avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,append,show 1+n=n+1 by omega,append]
    change avg n (fun w => f ((0::w).reverse))/4+avg n (fun w => f ((1::w).reverse))/4+
      avg n (fun w => f ((2::w).reverse))/2=_
    simp only [List.reverse_cons,avg,linear]
    rw [ih (fun w => f (w++[0])),ih (fun w => f (w++[1])),ih (fun w => f (w++[2]))]

noncomputable def wt (w : Word) := (1/4:ℝ)^(w.count 0+w.count 1)*(1/2:ℝ)^w.count 2

theorem as_sum (n : ℕ) (f : Word → ℝ) :
    avg n f=∑ u : Fin n → Fin 3, wt (List.ofFn u)*f (List.ofFn u) := by
  induction n generalizing f with
  | zero => simp [avg,wt]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Fin.sum_univ_three]
    simp only [avg,ih]
    have cons (i : Fin 3) (u : Fin n → Fin 3) :
        List.ofFn (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3) (i,u))=i::List.ofFn u := by
      simp [Fin.consEquiv,List.ofFn_succ]
    simp_rw [cons]
    rw [Finset.sum_div,Finset.sum_div,Finset.sum_div]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intro u hu <;>
        simp [wt,List.count_cons,pow_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring
    · apply Finset.sum_congr rfl; intro u hu; simp [wt,List.count_cons,pow_succ]; ring
end LatticeWordExpectation

namespace LatticeFreeMode
open Nat

/-- The Poisson weight r^k/k! is maximal at k=r for an integer r. -/
theorem factorial_mode (r k : ℕ) : r.factorial*r^k ≤ k.factorial*r^r := by
  by_cases le : k≤r
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
    have b (j : ℕ) (hj : k+j≤r) : (k+j).factorial ≤ k.factorial*r^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
        calc
          _ ≤ r*(k.factorial*r^j) := Nat.mul_le_mul (by omega) (ih (by omega))
          _ = _ := by ring
    have h := Nat.mul_le_mul_right (r^k) (b t (by omega))
    rw [←ht] at h
    calc
      _ ≤ _ := h
      _ = k.factorial*r^(t+k) := by rw [pow_add]; ring
      _ = _ := by rw [show t+k=r by omega]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    have b (j : ℕ) : r.factorial*r^j ≤ (r+j).factorial := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show r+(j+1)=(r+j)+1 by omega,Nat.factorial_succ (r+j),pow_succ,←mul_assoc,mul_comm _ r]
        exact Nat.mul_le_mul (by omega) ih
    calc
      _ = (r.factorial*r^t)*r^r := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (b t)

theorem mode_weight (m u d l : ℕ) (hm : 0< m) (h : u+d+l=4*m) :
    2^l*m.factorial^2*(2*m).factorial ≤ 2^(2*m)*u.factorial*d.factorial*l.factorial := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul (factorial_mode m u) (factorial_mode m d)) (factorial_mode (2*m) l)
  rw [mul_pow,mul_pow] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0< m^(4*m) by positivity)
  calc
    _ = (m.factorial*m^u*(m.factorial*m^d))*((2*m).factorial*(2^l*m^l)) := by
      rw [←h,pow_add,pow_add]; ring
    _ ≤ _ := a
    _ = _ := by rw [show 4*m=(m+m)+2*m by omega,pow_add,pow_add]; ring

theorem peak (m u d l : ℕ) (hm : 0< m) (tot : u+d+l=4*m) :
    (3*m+1)*((4*m).choose l*(u+d).choose u)*2^l ≤ 4^(4*m) := by
  have a := Nat.choose_mul_factorial_mul_factorial (show l≤4*m by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u≤u+d by omega)
  rw [show 4*m-l=u+d by omega] at a
  rw [show u+d-u=d by omega] at b
  have c := Nat.choose_mul_factorial_mul_factorial (show 2*m≤4*m by omega)
  have e := Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)
  rw [show 4*m-2*m=2*m by omega] at c
  rw [show 2*m-m=m by omega] at e
  have eq : ((4*m).choose l*(u+d).choose u)*(u.factorial*d.factorial*l.factorial)=(4*m).factorial := by
    rw [←a,←b]; ring
  have center : (centralBinom (2*m)*centralBinom m)*(m.factorial^2*(2*m).factorial)=(4*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,show 2*(2*m)=4*m by omega,←c,←e]; ring
  have md := mode_weight m u d l hm tot
  have result : ((4*m).choose l*(u+d).choose u)*2^l ≤ (centralBinom (2*m)*centralBinom m)*2^(2*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0< m.factorial^2*(2*m).factorial by positivity)
    calc
      _ = ((4*m).choose l*(u+d).choose u)*(2^l*m.factorial^2*(2*m).factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ md
      _ = ((4*m).factorial)*2^(2*m) := by rw [←eq]; ring
      _ = _ := by rw [←center]; ring
  calc
    _ = (3*m+1)*(((4*m).choose l*(u+d).choose u)*2^l) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ result
    _ = ((3*m+1)*(centralBinom (2*m)*centralBinom m))*2^(2*m) := by ring
    _ ≤ 64^m*2^(2*m) := Nat.mul_le_mul_right _ (LatticeBinomialEnvelope.pair_upper m)
    _ = _ := by rw [pow_mul,←mul_pow,pow_mul]; norm_num
end LatticeFreeMode

namespace LatticeFreeDensity
open LatticeWordSlacks LatticeWordExpectation Finset
private def sites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :=
  Finset.univ.filter (fun j => f j=i)
private theorem nsites {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (i : α) :
    (sites f i).card = (List.ofFn f).count i := by
  induction m with
  | zero => simp [sites]
  | succ m ih =>
    rw [sites,Fin.card_filter_univ_succ,List.ofFn_succ,List.count_cons]
    change (if f 0=i then (sites (fun j => f j.succ) i).card+1 else _) = _
    have hrec := ih (fun j => f j.succ)
    unfold sites at hrec
    by_cases h : f 0=i <;> simp [h,sites,hrec]

private theorem count_bound {t u d l : ℕ} (len : t=u+d+l) (S : Finset (Fin t → Fin 3))
    (counts : ∀ f ∈ S, (List.ofFn f).count 0=u ∧ (List.ofFn f).count 2=l) :
    S.card ≤ t.choose l*(u+d).choose u := by
  let allSets := (Finset.univ : Finset (Fin t)).powersetCard l
  let bundle := allSets.sigma (fun L => (Finset.univ \ L).powersetCard u)
  let enc (f : Fin t → Fin 3) : (Σ _ : Finset (Fin t), Finset (Fin t)) :=
    ⟨sites f 2, sites f 0⟩
  have total : bundle.card = t.choose l * (u+d).choose u := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _L ∈ allSets, (u+d).choose u := by
        apply Finset.sum_congr rfl
        intro L hL
        have sz := (Finset.mem_powersetCard.mp hL).2
        rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ L),sz]
        simp [show t-l=u+d by omega]
      _ = _ := by simp [allSets]
  rw [← total]
  change S.card ≤ bundle.card
  apply Finset.card_le_card_of_injOn enc
  · intro f hf
    have c := counts f hf
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(nsites f 2).trans c.2⟩,
      Finset.mem_powersetCard.mpr ⟨?_,(nsites f 0).trans c.1⟩⟩
    intro j hj
    have eq := (Finset.mem_filter.mp hj).2
    simpa [enc,sites,eq]
  · intro u _ v _ he
    have e1 := congrArg Sigma.fst he
    have e2 := congrArg (fun z : Σ _ : Finset (Fin t), Finset (Fin t) => z.2) he
    funext j
    have eL : u j=2 ↔ v j=2 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e1)
    have eU : u j=0 ↔ v j=0 := by simpa [enc,sites] using Iff.of_eq (congrArg (fun s => j ∈ s) e2)
    have small (x y : Fin 3) (a : x=0 ↔ y=0) (b : x=2 ↔ y=2) : x=y := by
      fin_cases x <;> fin_cases y <;> simp_all
    exact small _ _ eU eL


theorem concentration (m : ℕ) (hm : 0< m) (z : Point) :
    (3*(m:ℝ)+1)*avg (4*m) (fun w => if shift w=z then 1 else 0) ≤ 1 := by
  classical
  let S := Finset.univ.filter (fun f : Fin (4*m) → Fin 3 => shift (List.ofFn f)=z)
  rw [as_sum]
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  change (3*(m:ℝ)+1)*(∑ f ∈ S,wt (List.ofFn f)) ≤ 1
  rcases S.eq_empty_or_nonempty with h|⟨f,hf⟩
  · simp [h]
  let w := List.ofFn f
  let u := w.count 0
  let d := w.count 1
  let l := w.count 2
  have length : u+d+l=4*m := by simpa [u,d,l,w] using (length_counts w).symm
  have ct (g) (hg : g∈S) : (List.ofFn g).count 0=u ∧ (List.ofFn g).count 1=d ∧ (List.ofFn g).count 2=l := by
    have eq := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hf).2.symm
    have p := congrArg Prod.fst eq
    have q := congrArg Prod.snd eq
    change ((List.ofFn g).count 0:ℤ)-(List.ofFn g).count 1=(u:ℤ)-d at p
    change 2*((List.ofFn g).count 1:ℤ)-(List.ofFn g).count 2=2*(d:ℤ)-l at q
    have e := length_counts (List.ofFn g); rw [List.length_ofFn] at e
    omega
  have card := count_bound length.symm S (fun g h => ⟨(ct g h).1,(ct g h).2.2⟩)
  have weight (g) (hg : g∈S) : wt (List.ofFn g)=(2:ℝ)^l/4^(4*m) := by
    obtain ⟨h1,h2,h3⟩ := ct g hg
    rw [wt,h1,h2,h3,←length,pow_add (4:ℝ) (u+d) l]
    rw [show (4:ℝ)^l=2^l*2^l by rw [←mul_pow]; norm_num]
    simp only [one_div_pow]
    field_simp
  rw [Finset.sum_congr rfl weight,Finset.sum_const,nsmul_eq_mul]
  have mode := LatticeFreeMode.peak m u d l hm length
  have nbound := (Nat.mul_le_mul_right (2^l) (Nat.mul_le_mul_left (3*m+1) card)).trans mode
  have rb : (3*(m:ℝ)+1)*S.card*2^l ≤ (4:ℝ)^(4*m) := by exact_mod_cast nbound
  rw [←mul_div_assoc,←mul_div_assoc]
  exact (div_le_one (by positivity)).mpr (by simpa only [mul_assoc] using rb)
end LatticeFreeDensity

namespace LatticeWordSurvival
open LatticeWordSlacks (Word shift legal shift_append)
open LatticeTiltBarrier LatticeStripStop LatticeWordExpectation

def walkEnd (rev : Bool) (x : Site) (w : Word) := if rev then x-shift w else x+shift w
def admits (rev : Bool) (x : Site) (w : Word) := ∀ k≤w.length, good (walkEnd rev x (w.take k))

theorem ordinary (x : Site) (w : Word) : admits false x w ↔ legal x w := Iff.rfl

theorem walk_append (rev : Bool) (x : Site) (a b : Word) : walkEnd rev x (a++b)=walkEnd rev (walkEnd rev x a) b := by
  cases rev <;> simp [walkEnd,shift_append] <;> abel

private theorem nil_end (rev : Bool) (x : Site) : walkEnd rev x []=x := by
  have h : shift []=0 := by decide
  cases rev <;> simp [walkEnd,h]

theorem cons (rev : Bool) (x : Site) (i : Fin 3) (w : Word) :
    admits rev x (i::w) ↔ good x ∧ admits rev (walkEnd rev x [i]) w := by
  constructor
  · intro h
    refine ⟨by simpa [nil_end] using h 0 (by simp),?_⟩
    intro k hk
    have e := h (k+1) (by simp [hk])
    change good (walkEnd rev x ([i]++w.take k)) at e
    rwa [walk_append] at e
  · rintro ⟨g,h⟩ k hk
    cases k with
    | zero => simpa [nil_end] using g
    | succ k =>
      change good (walkEnd rev x ([i]++w.take k))
      rw [walk_append]
      exact h k (by simpa using hk)

theorem sum_live (rev : Bool) (n : ℕ) (x : Site) :
    (by classical exact avg n (fun w => if admits rev x w then (1:ℝ) else 0))=live good rev n x := by
  classical
  induction n generalizing x with
  | zero =>
    have a : admits rev x [] ↔ good x := by simp [admits,nil_end]
    simp [avg,live,power,a]
  | succ n ih =>
    rw [live_step]
    by_cases g : good x
    · simp only [if_pos g,avg,cons,true_and,ih,g]
      congr 1
      all_goals rcases x with ⟨a,b⟩; cases rev <;> simp [walkEnd,sign,free,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
    · simp [avg,cons,g,show ∀ k : ℕ, avg k (fun _ => 0)=0 by
        intro k; simpa only [zero_mul] using scale k 0 (fun _ => 0)]

theorem reverse_legal {w : Word} (h : legal (-shift w) w) : admits true 0 w.reverse := by
  intro k _
  have hs := h (w.length-k) (Nat.sub_le ..)
  have e := shift_append (w.take (w.length-k)) (w.drop (w.length-k))
  rw [List.take_append_drop] at e
  have r (v : Word) : shift v.reverse=shift v := by simp [shift]
  change good (0-shift (w.reverse.take k))
  rw [List.take_reverse,r,zero_sub]
  change good (-shift w+shift (w.take (w.length-k))) at hs
  have same : -shift w+shift (w.take (w.length-k))= -shift (w.drop (w.length-k)) := by
    rw [e]; abel
  rwa [same] at hs
end LatticeWordSurvival

namespace LatticeExcursionSplit
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival OMA.S_oeis_a361190
open LatticeStripStop (live)

noncomputable def event (w : Word) : ℝ := by classical exact if legal 0 w ∧ shift w=0 then 1 else 0
noncomputable def pass (r : Bool) (w : Word) : ℝ := by classical exact if admits r 0 w then 1 else 0

theorem mass (n : ℕ) : avg (4*n) event=(a n:ℝ)/64^n := by
  classical
  rw [as_sum]
  have each (f : Fin (4*n) → Fin 3) :
      wt (List.ofFn f)*event (List.ofFn f) =
      if (∀ k ≤ 4*n, 0 ≤ (pos f k).2 ∧ (pos f k).2 ≤ (pos f k).1) ∧ pos f (4*n)=(0,0) then 1/(64:ℝ)^n else 0 := by
    split_ifs with h
    · have v := (registered_iff f).mp h
      change legal 0 (List.ofFn f) ∧ shift (List.ofFn f)=0 at v
      rw [event,if_pos v,mul_one]
      obtain ⟨u,d,l⟩ := return_counts (n:=n) v.2 (by simp)
      rw [wt,u,d,l,show n+n=2*n by omega,pow_mul,pow_mul,←mul_pow]; norm_num; simp [one_div]
    · have v := mt (registered_iff f).mpr h
      change ¬(legal 0 (List.ofFn f) ∧ shift (List.ofFn f)=0) at v
      rw [event,if_neg v,mul_zero]
  simp_rw [each]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change _=(a n:ℝ)/64^n
  change (a n:ℝ)*(1/64^n)=(a n:ℝ)/64^n
  ring

private theorem restriction (u v w : Word) :
    event (u++v++w) ≤ pass false u*(pass true w.reverse*(if shift v= -shift u-shift w then (1:ℝ) else 0)) := by
  classical
  unfold event; split
  · rename_i h; obtain ⟨p,e⟩ := h
    have a := (legal_append ..).mp p
    have b := (legal_append ..).mp a.1
    have ep : shift u+shift v+shift w=0 := by simpa [shift_append,add_assoc] using e
    have q : shift v= -shift u-shift w := by
      calc
        _ = -shift u+(shift u+shift v+shift w)-shift w := by abel
        _ = _ := by rw [ep]; abel
    have suf : legal (-shift w) w := by
      have eq : (0:Point)+shift (u++v)= -shift w := by rw [zero_add,shift_append]; exact eq_neg_of_add_eq_zero_left ep
      exact eq ▸ a.2
    have pre : admits false 0 u := (ordinary ..).2 b.1
    simp [pass,pre,reverse_legal suf,q]
  · unfold pass; split_ifs <;> norm_num

theorem split (k m : ℕ) (hm : 0< m) :
    avg (k+(4*m+k)) event ≤ live LatticeTiltBarrier.good false k 0*
      (live LatticeTiltBarrier.good true k 0/(3*m+1:ℕ)) := by
  classical
  let R : ℝ := 1/(3*m+1:ℕ)
  have rpos : 0<R := by dsimp [R]; positivity
  have sw (u : Word) : avg (4*m+k) (fun t => event (u++t)) =
      avg k (fun w => avg (4*m) (fun v => event ((u++v)++w))) := by
    rw [append,commute]; simp [List.append_assoc]
  have mid (u w : Word) : avg (4*m) (fun v => event ((u++v)++w)) ≤ pass false u*(R*pass true w.reverse) := by
    apply (mono _ (fun v _ => restriction u v w)).trans
    rw [scale,scale]
    have e := LatticeFreeDensity.concentration m hm (-shift u-shift w)
    have eb : avg (4*m) (fun v => if shift v= -shift u-shift w then 1 else 0)≤R := by
      apply (le_div_iff₀ (by positivity : 0<((3*m+1:ℕ):ℝ))).2
      push_cast; linarith only [e]
    have nn (rev : Bool) (t : Word) : 0≤pass rev t := by unfold pass; split <;> norm_num
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eb (nn _ _)) (nn _ _)
  have rev : avg k (fun w => pass true w.reverse)=live LatticeTiltBarrier.good true k 0 := by
    rw [reverse]; exact sum_live true k 0
  have pre : avg k (pass false)=live LatticeTiltBarrier.good false k 0 := sum_live false k 0
  rw [append]; simp_rw [sw]
  calc
    _ ≤ avg k (fun u => avg k (fun w => pass false u*(R*pass true w.reverse))) :=
      mono _ (fun u _ => mono _ (fun w _ => mid u w))
    _ = _ := by
      simp_rw [scale,rev]
      rw [show (fun u => pass false u*(R*live LatticeTiltBarrier.good true k 0))=
        (fun u => (R*live LatticeTiltBarrier.good true k 0)*pass false u) by funext; ring,scale,pre]
      dsimp [R]; ring
end LatticeExcursionSplit

namespace LatticeExcursionRate
open Real Filter OMA.S_oeis_a361190 LatticeExcursionSplit
open LatticeHarmonicProfile (order order_bounds)
open LatticeStripStop (live)
open LatticeTiltBarrier (good)
open scoped Topology

theorem weighted {t : ℝ} (ht : 0<t) (lt : 2*t<order) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 4≤n → (n:ℝ)^(1+2*t)*((a n:ℝ)/64^n) ≤ C := by
  obtain ⟨Cf,pf,f⟩ := LatticeSurvivalRate.survival_upper ht lt false (0,0)
  obtain ⟨Cr,pr,r⟩ := LatticeSurvivalRate.survival_upper ht lt true (0,0)
  refine ⟨Cf*Cr,mul_nonneg pf pr,?_⟩
  intro n hn
  let m := n/2
  let k := 2*(n-m)
  have hm : 0< m := by dsimp [m]; omega
  have hk : n≤k := by dsimp [k,m]; omega
  have time : k+(4*m+k)=4*n := by dsimp [k,m]; omega
  have h := LatticeExcursionSplit.split k m hm
  rw [time,mass] at h
  let F := live good false k 0
  let R := live good true k 0
  have fp : 0≤F := (LatticeStripStop.bounds good false k 0).1
  have rp : 0≤R := (LatticeStripStop.bounds good true k 0).1
  have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have kn : (n:ℝ)^t ≤ (k:ℝ)^t := Real.rpow_le_rpow npos.le (by exact_mod_cast hk) ht.le
  have f' : (n:ℝ)^t*F≤Cf := (mul_le_mul_of_nonneg_right kn fp).trans (f k (by omega))
  have r' : (n:ℝ)^t*R≤Cr := (mul_le_mul_of_nonneg_right kn rp).trans (r k (by omega))
  have divp : 0<((3*m+1:ℕ):ℝ) := by positivity
  have dm : (n:ℝ)≤((3*m+1:ℕ):ℝ) := by exact_mod_cast (show n≤3*m+1 by dsimp [m]; omega)
  change (a n:ℝ)/64^n ≤ F*(R/((3*m+1:ℕ):ℝ)) at h
  rw [←mul_div_assoc] at h
  have small : (n:ℝ)*((a n:ℝ)/64^n) ≤ F*R := by
    have hb := (le_div_iff₀ divp).1 h
    apply (mul_le_mul_of_nonneg_right dm (show 0≤(a n:ℝ)/64^n by positivity)).trans
    simpa [mul_comm] using hb
  have e : (n:ℝ)^(1+2*t)=(n:ℝ)^t*((n:ℝ)^t*(n:ℝ)) := by
    rw [show 1+2*t=t+(t+1) by ring,Real.rpow_add npos,Real.rpow_add npos,Real.rpow_one]
  rw [e]
  calc
    _ = ((n:ℝ)^t*(n:ℝ)^t)*((n:ℝ)*((a n:ℝ)/64^n)) := by ring
    _ ≤ ((n:ℝ)^t*(n:ℝ)^t)*(F*R) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = ((n:ℝ)^t*F)*((n:ℝ)^t*R) := by ring
    _ ≤ _ := mul_le_mul f' r' (mul_nonneg (Real.rpow_nonneg npos.le t) rp) pf

/-- The normalized excursion count decays faster than every power strictly below the proposed exponent. -/
theorem below_cone_exponent {β : ℝ} (hβ : β<1+Real.pi/Real.arctan (Real.sqrt 2)) :
    Tendsto (fun n : ℕ => (n:ℝ)^β*((a n:ℝ)/64^n)) atTop (𝓝 0) := by
  change β<1+order at hβ
  have b : max 0 ((β-1)/2)<order/2 := max_lt (by linarith [order_bounds.1]) (by linarith)
  obtain ⟨t,lo,hi⟩ := exists_between b
  have tp : 0<t := lt_of_le_of_lt (le_max_left ..) lo
  have sep : 0<1+2*t-β := by linarith [lt_of_le_of_lt (le_max_right ..) lo]
  obtain ⟨C,c,bound⟩ := weighted tp (by linarith)
  have lim := (tendsto_rpow_neg_atTop sep).comp tendsto_natCast_atTop_atTop
  have sc : Tendsto (fun n : ℕ => (n:ℝ)^(-(1+2*t-β))*C) atTop (𝓝 0) := by simpa using lim.mul_const C
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ sc
  filter_upwards [eventually_ge_atTop 4] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ = (n:ℝ)^(-(1+2*t-β))*((n:ℝ)^(1+2*t)*((a n:ℝ)/64^n)) := by
      rw [←mul_assoc,←Real.rpow_add np]; congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound n hn) (by positivity)
end LatticeExcursionRate

#print axioms LatticeFreeDensity.concentration
#print axioms LatticeExcursionSplit.mass
#print axioms LatticeExcursionSplit.split
#print axioms LatticeExcursionRate.weighted
#print axioms LatticeExcursionRate.below_cone_exponent
