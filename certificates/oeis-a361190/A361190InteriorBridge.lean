import A361190ExcursionUpper

namespace LatticePoissonLocal
open Real

noncomputable def weight (r k : ℕ) : ℝ := (r:ℝ)^k/(k.factorial:ℝ)
private theorem pos {r : ℕ} (hr : 0<r) (k : ℕ) : 0<weight r k := by unfold weight; positivity
private theorem recur (r k : ℕ) : weight r (k+1)*((k:ℝ)+1)=weight r k*r := by
  unfold weight; rw [Nat.factorial_succ,pow_succ]; push_cast
  field_simp
private theorem ratio (a b : ℝ) (ha : 0<a) (ab : a≤b) : b ≤ Real.exp ((b-a)/a)*a := by
  have h := Real.add_one_le_exp ((b-a)/a)
  apply (div_le_iff₀ ha).mp
  calc
    b/a=(b-a)/a+1 := by field_simp <;> ring
    _ ≤ _ := h

private theorem upper_side {r k : ℕ} (hr : 0<r) (h : r≤k) :
    weight r r ≤ Real.exp (((k:ℝ)-r)^2/r)*weight r k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  let η := (j:ℝ)/r
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have step (i : ℕ) (hi : i<j) : weight r (r+i) ≤ Real.exp η*weight r (r+(i+1)) := by
    have rat : ((r+i:ℕ):ℝ)+1 ≤ Real.exp η*r := by
      have e := ratio (r:ℝ) ((r:ℝ)+j) rp (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      have ji : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      dsimp [η]; push_cast
      linarith only [ji,by simpa only [add_sub_cancel_left] using e]
    apply (mul_le_mul_iff_left₀ rp).mp
    rw [←recur r (r+i)]
    have cmp := mul_le_mul_of_nonneg_left rat (pos hr (r+i+1)).le
    simpa [Nat.add_assoc,mul_assoc,mul_comm,mul_left_comm] using cmp
  have iter (i : ℕ) (hi : i≤j) : weight r r ≤ (Real.exp η)^i*weight r (r+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega)).trans
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (step i (by omega)) (by positivity)
  have e := iter j le_rfl
  rw [←Real.exp_nat_mul] at e
  convert! e using 2 <;> dsimp [η] <;> push_cast <;> ring

private theorem lower_side {r k : ℕ} (hk : 0<k) (h : k≤r) :
    weight r r ≤ Real.exp (((r:ℝ)-k)^2/k)*weight r k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  let η := (j:ℝ)/k
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have rr : 0<k+j := by omega
  have rat : ((k+j:ℕ):ℝ) ≤ Real.exp η*k := by
    simpa [η] using ratio (k:ℝ) ((k:ℝ)+j) kp (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have step (i : ℕ) : weight (k+j) (k+(i+1)) ≤ Real.exp η*weight (k+j) (k+i) := by
    apply (mul_le_mul_iff_left₀ (show 0<((k+i:ℕ):ℝ)+1 by positivity)).mp
    rw [←Nat.add_assoc,recur]
    have v : ((k+j:ℕ):ℝ) ≤ Real.exp η*(((k+i:ℕ):ℝ)+1) := by
      apply rat.trans; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have cmp := mul_le_mul_of_nonneg_left v (pos rr (k+i)).le
    linarith only [cmp]
  have iter (i : ℕ) : weight (k+j) (k+i) ≤ (Real.exp η)^i*weight (k+j) k := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (step i).trans
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (mul_assoc ..).symm
  have e := iter j
  rw [←Real.exp_nat_mul] at e
  convert! e using 2 <;> dsimp [η] <;> push_cast <;> ring

theorem near_mode {r k : ℕ} (hr : 0<r) (hk : r≤2*k) {D : ℝ}
    (diff : |(k:ℝ)-r| ≤ D*Real.sqrt r) : weight r r ≤ Real.exp (2*D^2)*weight r k := by
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have ss := mul_self_le_mul_self (abs_nonneg _) diff
  rw [←sq,←sq,sq_abs,mul_pow,Real.sq_sqrt rp.le] at ss
  rcases le_total r k with h|h
  · apply (upper_side hr h).trans
    apply mul_le_mul_of_nonneg_right _ (pos hr k).le
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ rp).2
    nlinarith [mul_nonneg (sq_nonneg D) rp.le]
  · have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have frac : (r:ℝ)≤2*k := by exact_mod_cast hk
    apply (lower_side (by omega) h).trans
    apply mul_le_mul_of_nonneg_right _ (pos hr k).le
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ kp).2
    nlinarith [mul_le_mul_of_nonneg_left frac (sq_nonneg D)]
end LatticePoissonLocal

namespace LatticeFreeExact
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

private theorem count_exact {t u d l : ℕ} (len : t=u+d+l) (S : Finset (Fin t → Fin 3))
    (counts : ∀ f, f ∈ S ↔ (List.ofFn f).count 0=u ∧ (List.ofFn f).count 2=l) :
    S.card = t.choose l*(u+d).choose u := by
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
  change S.card = bundle.card
  apply Finset.card_bij (fun f _ => enc f)
  · intro f hf
    have c := (counts f).1 hf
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


  · rintro ⟨L,U⟩ hs
    obtain ⟨hl,hu⟩ := Finset.mem_sigma.mp hs
    obtain ⟨_,nL⟩ := Finset.mem_powersetCard.mp hl
    obtain ⟨dis,nU⟩ := Finset.mem_powersetCard.mp hu
    let f (j : Fin t) : Fin 3 := if j∈L then 2 else if j∈U then 0 else 1
    have el : sites f 2=L := by
      ext j; by_cases a : j∈L <;> by_cases b : j∈U <;> simp [sites,f,a,b]
    have eu : sites f 0=U := by
      ext j; by_cases b : j∈U
      · have a := (Finset.mem_sdiff.mp (dis b)).2; simp [sites,f,a,b]
      · by_cases a : j∈L <;> simp [sites,f,a,b]
    refine ⟨f,(counts _).2 ⟨by rw [←nsites,eu,nU],by rw [←nsites,el,nL]⟩,?_⟩
    simp [enc,el,eu]

/-- The free endpoint mass for the unique compatible triple of counts. -/
theorem exact_mass (t u d l : ℕ) (len : t=u+d+l) :
    avg t (fun w => if shift w=((u:ℤ)-d,2*(d:ℤ)-l) then 1 else 0) =
      ((t.choose l*(u+d).choose u:ℕ):ℝ)*(2:ℝ)^l/4^t := by
  classical
  let S := univ.filter (fun f : Fin t → Fin 3 => shift (List.ofFn f)=((u:ℤ)-d,2*(d:ℤ)-l))
  have ct (g : Fin t → Fin 3) : g∈S ↔ (List.ofFn g).count 0=u ∧ (List.ofFn g).count 2=l := by
    have e := length_counts (List.ofFn g); rw [List.length_ofFn] at e
    simp only [S,mem_filter,mem_univ,true_and,shift,Prod.mk.injEq]; omega
  have card := count_exact len S ct
  have weight (g) (hg : g∈S) : wt (List.ofFn g)=(2:ℝ)^l/4^t := by
    obtain ⟨a,b⟩ := (ct g).1 hg
    have e := length_counts (List.ofFn g); rw [List.length_ofFn,a,b] at e
    rw [wt,a,b,show (List.ofFn g).count 1=d by omega,len,pow_add (4:ℝ) (u+d) l]
    rw [show (4:ℝ)^l=2^l*2^l by rw [←mul_pow]; norm_num]
    simp only [one_div_pow]; field_simp
  rw [as_sum]
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  change (∑ g ∈ S, wt (List.ofFn g))=_
  rw [Finset.sum_congr rfl weight,Finset.sum_const,nsmul_eq_mul,card]; ring
end LatticeFreeExact

namespace LatticeFreeLocalLower
open Real LatticeWordSlacks LatticeWordExpectation LatticePoissonLocal

noncomputable def atom (t : ℕ) (z : Point) := avg t (fun w => if shift w=z then 1 else 0)

private theorem factor (m u d l : ℕ) (hm : 0< m) (len : u+d+l=4*m) :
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

theorem center (m : ℕ) (hm : 0< m) : 1 ≤ (6*(m:ℝ))*atom (4*m) 0 := by
  have h := LatticeFreeExact.exact_mass (4*m) m m (2*m) (by omega)
  have z : (((m:ℤ)-m),2*(m:ℤ)-(2*m:ℕ))=(0:Point) := by push_cast; ext <;> simp
  change atom (4*m) _=_ at h
  rw [z,show m+m=2*m by omega] at h
  rw [h]
  have pp := LatticeBinomialEnvelope.pair_lower m hm
  have p : (64:ℝ)^m ≤ 6*m*(((4*m).choose (2*m)*(2*m).choose m:ℕ):ℝ) := by
    simp only [Nat.centralBinom_eq_two_mul_choose,show 2*(2*m)=4*m by omega] at pp
    exact_mod_cast pp
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [show (4:ℝ)^(4*m)=64^m*2^(2*m) by rw [pow_mul,pow_mul,←mul_pow]; norm_num]
  have hh := mul_le_mul_of_nonneg_right p (show 0≤(2:ℝ)^(2*m) by positivity)
  linarith only [hh]

/-- A uniform free lower bound on the probability of each near-modal compatible endpoint. -/
theorem near_counts (m u d l : ℕ) (hm : 0< m) (sum : u+d+l=4*m) {D : ℝ} (hp : 0≤D)
    (large : 4*D^2 ≤ (m:ℝ)) (au : |(u:ℝ)-m| ≤ D*Real.sqrt m)
    (ad : |(d:ℝ)-m| ≤ D*Real.sqrt m) (al : |(l:ℝ)-2*m| ≤ D*Real.sqrt m) :
    Real.exp (-(6*D^2))/(6*(m:ℝ)) ≤ atom (4*m) ((u:ℤ)-d,2*(d:ℤ)-l) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have sr := Real.sq_sqrt mp.le
  have mid : D*Real.sqrt m ≤ (m:ℝ)/2 := by
    have h : 2*D ≤ Real.sqrt m := by nlinarith [Real.sqrt_nonneg (m:ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))]
  have compare {k : ℕ} (e : |(k:ℝ)-m|≤D*Real.sqrt m) : m≤2*k := by
    have cut := (abs_le.mp e).1
    exact_mod_cast (show (m:ℝ)≤2*k by linarith)
  have su := near_mode hm (compare au) au
  have sd := near_mode hm (compare ad) ad
  have sl := near_mode (r:=2*m) (k:=l) (by omega) (by
    have e := (abs_le.mp al).1
    exact_mod_cast (show 2*(m:ℝ)≤2*l by linarith)) (D:=D) (by
      push_cast
      exact al.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : (m:ℝ)≤2*m)) hp))
  have nn (a b : ℕ) : 0 ≤ weight a b := by unfold weight; positivity
  have v := mul_le_mul (mul_le_mul su sd (nn _ _) (mul_nonneg (Real.exp_pos _).le (nn _ _))) sl
    (nn _ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le (nn _ _)) (mul_nonneg (Real.exp_pos _).le (nn _ _)))
  let z : Point := ((u:ℤ)-d,2*(d:ℤ)-l)
  have rel : atom (4*m) 0 ≤ Real.exp (6*D^2)*atom (4*m) z := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<(4*m)^(4*m) by positivity)).mp
    rw [mul_assoc,factor m u d l hm sum]
    have f := factor m m m (2*m) hm (by omega)
    have zz : (((m:ℤ)-m),2*(m:ℤ)-(2*m:ℕ))=(0:Point) := by push_cast; ext <;> simp
    rw [zz] at f; rw [f,show 6*D^2=(2*D^2+2*D^2)+2*D^2 by ring,Real.exp_add,Real.exp_add]
    have w := mul_le_mul_of_nonneg_left v (show (0:ℝ)≤(4*m).factorial by positivity)
    linarith only [w]
  rw [Real.exp_neg,div_le_iff₀ (by positivity)]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
  have low := center m hm
  nlinarith only [low,mul_le_mul_of_nonneg_left rel (show 0≤6*(m:ℝ) by positivity)]
end LatticeFreeLocalLower

namespace LatticeFreeEndpoint
open LatticeWordSlacks LatticeFreeLocalLower

/-- Each compatible endpoint in a fixed diffusive box has free probability at least c(K)/m. -/
theorem local_lower {m : ℕ} (hm : 0 < m) {K : ℝ} (hn : 0 ≤ K)
    (large : 16*K^2 ≤ (m:ℝ)) {i j : ℤ} (period : 4 ∣ j-i)
    (hi : |(i:ℝ)| ≤ K*Real.sqrt m) (hj : |(j:ℝ)| ≤ K*Real.sqrt m) :
    Real.exp (-(24*K^2))/(6*(m:ℝ)) ≤ atom (4*m) (i,j) := by
  obtain ⟨q,hq⟩ := period
  have eq : (j:ℝ)-i=4*(q:ℝ) := by exact_mod_cast hq
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have sq := Real.sq_sqrt mp.le
  have hl : 4*K ≤ Real.sqrt m := by nlinarith [Real.sqrt_nonneg (m:ℝ)]
  have lim := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (m:ℝ))
  have ibe := abs_le.mp hi
  have jbe := abs_le.mp hj
  let u := ((m:ℤ)+q+i).toNat
  let d := ((m:ℤ)+q).toNat
  let l := (2*(m:ℤ)+2*q-j).toNat
  have U : (u:ℤ)=(m:ℤ)+q+i := Int.toNat_of_nonneg (by
    exact_mod_cast (show (0:ℝ) ≤ m+(q:ℝ)+i by linarith))
  have V : (d:ℤ)=(m:ℤ)+q := Int.toNat_of_nonneg (by
    exact_mod_cast (show (0:ℝ) ≤ m+(q:ℝ) by linarith))
  have W : (l:ℤ)=2*(m:ℤ)+2*q-j := Int.toNat_of_nonneg (by
    exact_mod_cast (show (0:ℝ) ≤ 2*m+2*(q:ℝ)-j by linarith))
  have Ur : (u:ℝ)=(m:ℝ)+q+i := by exact_mod_cast U
  have Dr : (d:ℝ)=(m:ℝ)+q := by exact_mod_cast V
  have Lr : (l:ℝ)=2*(m:ℝ)+2*q-j := by exact_mod_cast W
  have r := near_counts m u d l hm (by omega) (D:=2*K) (by positivity) (by nlinarith)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [show (u:ℤ)-d=i by omega,show 2*(d:ℤ)-l=j by omega] at r
  convert r using 1 <;> ring_nf
end LatticeFreeEndpoint

namespace LatticeWallExit
open LatticeWordSlacks (Word Point shift)
open LatticeTiltBarrier LatticeWordExpectation LatticeWordSurvival

noncomputable def energy (x y : Point) : ℝ := ((y.1:ℝ)-x.1)^2+((y.2:ℝ)-x.2)^2
noncomputable def loss (r : Bool) (y : Point) (w : Word) : ℝ := by
  classical exact if admits r y w then 0 else 1

theorem constant (n : ℕ) (c : ℝ) : avg n (fun _ => c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

private theorem step (r : Bool) (x y : Point) :
    energy x (walkEnd r y [0])/4 + energy x (walkEnd r y [1])/4 +
    energy x (walkEnd r y [2])/2 = energy x y+2 := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  have u : shift [0]=(1,0) := by decide
  have d1 : shift [1]=(-1,2) := by decide
  have l : shift [2]=(0,-1) := by decide
  cases r <;> norm_num [energy,walkEnd,u,d1,l,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- Maximal inequality for touching either wall up to time n, also for the reverse walk. -/
theorem maximal {R : ℝ} (r : Bool) (x : Point) (barrier : ∀ y, ¬good y → R ≤ energy x y)
    (n : ℕ) (y : Point) : R*avg n (loss r y) ≤ energy x y + 2*n := by
  classical
  induction n generalizing y with
  | zero =>
    have a : admits r y [] ↔ good y := by
      have nil : shift [] = 0 := by decide
      simp [admits,walkEnd,nil]
    simp only [avg,loss,a,Nat.cast_zero,mul_zero,add_zero]
    split
    · simp [energy]; positivity
    · rename_i h; simpa using barrier y h
  | succ n ih =>
    by_cases g : good y
    · have cons' (i : Fin 3) (w : Word) : loss r y (i::w)=loss r (walkEnd r y [i]) w := by
        simp [loss,cons,g]
      simp only [avg,cons',Nat.cast_succ]
      linarith only [ih (walkEnd r y [0]),ih (walkEnd r y [1]),ih (walkEnd r y [2]),step r x y]
    · have all (i : Fin 3) (w : Word) : loss r y (i::w)=1 := by simp [loss,cons,g]
      simp only [avg,all,constant,Nat.cast_succ]
      linarith [barrier y g,show (0:ℝ) ≤ n by positivity]

theorem from_interior {A : ℝ} (hA : 0 ≤ A) (r : Bool) (x : Point)
    (hx : A ≤ (x.1:ℝ)) (hy : A ≤ (x.2:ℝ)) (n : ℕ) :
    A^2*avg n (loss r x) ≤ 2*n := by
  have b (y : Point) (h : ¬good y) : A^2 ≤ energy x y := by
    unfold good at h
    push_neg at h
    by_cases s : y.1 < 0
    · have e : (y.1:ℝ) < 0 := by exact_mod_cast s
      have p : A^2 ≤ ((x.1:ℝ)-y.1)^2 := by gcongr; linarith
      unfold energy; nlinarith [sq_nonneg ((y.2:ℝ)-x.2)]
    · have e : (y.2:ℝ) < 0 := by exact_mod_cast h (by omega)
      have p : A^2 ≤ ((x.2:ℝ)-y.2)^2 := by gcongr; linarith
      unfold energy; nlinarith [sq_nonneg ((y.1:ℝ)-x.1)]
  simpa [energy] using maximal r x b n x
end LatticeWallExit

namespace LatticeBridgeSplit
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeFreeLocalLower LatticeWallExit

noncomputable def flag (z : Point) (w : Word) : ℝ := if shift w=z then 1 else 0
noncomputable def kept (x z : Point) (w : Word) : ℝ := by
  classical exact if legal x w ∧ shift w=z then 1 else 0

theorem backwards {v : Word} {y : Point} (h : admits true y v.reverse) : legal (y-shift v) v := by
  intro k hk
  have a := h (v.length-k) (by simp)
  have rev (t : Word) : shift t.reverse=shift t := by simp [shift]
  change LatticeTiltBarrier.good (y-shift (v.reverse.take (v.length-k))) at a
  rw [List.take_reverse,rev,show v.length-(v.length-k)=k by omega] at a
  have s := shift_append (v.take k) (v.drop k)
  rw [List.take_append_drop] at s
  have eq : y-shift v+shift (v.take k)=y-shift (v.drop k) := by rw [s]; abel
  exact eq ▸ a

private theorem cover (x y : Point) (u v : Word) :
    flag (y-x) (u++v) ≤ kept x (y-x) (u++v) +
    loss false x u * flag (y-x-shift u) v + loss true y v.reverse * flag (y-x-shift v) u := by
  classical
  by_cases h : shift (u++v)=y-x
  · have e : shift u+shift v=y-x := by simpa [shift_append] using h
    have e1 : shift v=y-x-shift u := by rw [←e]; abel
    have e2 : shift u=y-x-shift v := by rw [←e]; abel
    have mid : x+shift u=y-shift v := by rw [e2]; abel
    by_cases p : admits false x u
    · by_cases q : admits true y v.reverse
      · have ok := (legal_append ..).2 ⟨(ordinary ..).1 p,mid.symm ▸ backwards q⟩
        simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_pos p,if_pos q,if_pos (And.intro ok h)]; norm_num
      · simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_pos p,if_neg q]; split <;> norm_num
    · simp only [flag,kept,loss,if_pos h,if_pos e1,if_pos e2,if_neg p]; split_ifs <;> norm_num
  · unfold flag kept loss; split_ifs <;> norm_num

private theorem add_avg (n : ℕ) (f g : Word → ℝ) :
    avg n (fun w => f w+g w)= avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

private theorem bounded (a b : ℕ) (hb : 0 < b) (f : Word → ℝ) (nn : ∀ u, 0 ≤ f u) (z : Point) :
    avg (4*a) (fun u => avg (4*b) (fun v => f u*flag (z-shift u) v)) ≤ avg (4*a) f/(3*b+1) := by
  have h (u : Word) : avg (4*b) (flag (z-shift u)) ≤ 1/(3*b+1) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]; exact LatticeFreeDensity.concentration b hb (z-shift u)
  simp_rw [scale]
  calc
    _ ≤ avg (4*a) (fun u => (1/(3*b+1))*f u) := mono _ (fun u _ => by
      rw [mul_comm _ (f u)]; exact mul_le_mul_of_nonneg_left (h u) (nn u))
    _ = _ := by rw [scale]; ring

theorem split (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x y : Point) :
    atom (4*(a+b)) (y-x) ≤ avg (4*(a+b)) (kept x (y-x)) +
      avg (4*a) (loss false x)/(3*b+1) + avg (4*b) (loss true y)/(3*a+1) := by
  classical
  have nn (r : Bool) (x : Point) (w : Word) : 0 ≤ loss r x w := by unfold loss; split <;> norm_num
  change avg _ (flag _) ≤ _
  rw [Nat.mul_add,append,append]
  apply (mono _ (fun u _ => mono _ (fun v _ => cover x y u v))).trans
  simp_rw [add_avg]
  have a1 := bounded a b hb (loss false x) (nn false x) (y-x)
  have b1 := bounded b a ha (fun v => loss true y v.reverse) (fun _ => nn ..) (y-x)
  rw [reverse] at b1
  have sw := commute (4*a) (4*b) (fun u v => loss true y v.reverse*flag (y-x-shift v) u)
  linarith only [a1,b1,sw]
end LatticeBridgeSplit

namespace LatticeInteriorKernel
open LatticeWordSlacks LatticeWordExpectation LatticeWallExit LatticeBridgeSplit LatticeFreeLocalLower

noncomputable def lowerConstant (K : ℝ) := Real.exp (-(24*K^2))/6

theorem positive (K : ℝ) : 0 < lowerConstant K := by unfold lowerConstant; positivity

/-- Uniform local lower bound for the walk killed on leaving the quadrant. -/
theorem interior {m : ℕ} (hm : 2 ≤ m) {K A : ℝ} (kp : 0 ≤ K) (ap : 0 < A)
    (scale : 16*K^2 ≤ (m:ℝ)) (room : 32 ≤ lowerConstant K * A^2)
    (x y : Point) (hx : A*Real.sqrt m ≤ (x.1:ℝ)) (hx' : A*Real.sqrt m ≤ (x.2:ℝ))
    (hy : A*Real.sqrt m ≤ (y.1:ℝ)) (hy' : A*Real.sqrt m ≤ (y.2:ℝ))
    (period : 4 ∣ (y-x).2-(y-x).1)
    (d1 : |((y-x).1:ℝ)| ≤ K*Real.sqrt m) (d2 : |((y-x).2:ℝ)| ≤ K*Real.sqrt m) :
    lowerConstant K/(2*(m:ℝ)) ≤ avg (4*m) (kept x (y-x)) := by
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
  have eg := LatticeFreeEndpoint.local_lower (by omega : 0 < m) kp scale period d1 d2
  have base : lowerConstant K/(m:ℝ) ≤ atom (4*m) (y-x) := by
    unfold lowerConstant
    convert eg using 1 <;> ring
  have penalty : 2*(8/(A^2*(m:ℝ))) ≤ lowerConstant K/(2*m) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right room mp.le]
  linarith only [e,base,w1,w2,penalty,show lowerConstant K/m=2*(lowerConstant K/(2*m)) by ring]
end LatticeInteriorKernel

namespace LatticeDualKernel
open LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeBridgeSplit
noncomputable def transition (r : Bool) (x y : Point) (n : ℕ) : ℝ := by
  classical exact avg n (fun w => if admits r x w ∧ walkEnd r x w=y then 1 else 0)

private theorem back {y : Point} {v : Word} (h : legal (y-shift v) v) : admits true y v.reverse := by
  intro k hk
  have e := h (v.length-k) (Nat.sub_le ..)
  have s := shift_append (v.take (v.length-k)) (v.drop (v.length-k))
  rw [List.take_append_drop] at s
  have rev (t : Word) : shift t.reverse=shift t := by simp [shift]
  change LatticeTiltBarrier.good (y-shift (v.reverse.take k))
  rw [List.take_reverse,rev]
  have eq : y-shift v+shift (v.take (v.length-k))=y-shift (v.drop (v.length-k)) := by rw [s]; abel
  exact eq ▸ e

theorem forward (x y : Point) (n : ℕ) : transition false x y n=avg n (kept x (y-x)) := by
  classical
  unfold transition
  congr 1; funext w; unfold kept
  have iff : walkEnd false x w=y ↔ shift w=y-x := by
    change x+shift w=y ↔ _; constructor
    · intro h; rw [←h]; abel
    · intro h; rw [h]; abel
  simp only [ordinary,iff]

theorem dual (x y : Point) (n : ℕ) : transition true x y n=transition false y x n := by
  classical
  rw [forward]
  unfold transition
  rw [←reverse n (kept y (x-y))]
  congr 1; funext w
  unfold kept
  have rev : shift w.reverse=shift w := by simp [shift]
  have cond : (admits true x w ∧ walkEnd true x w=y) ↔ (legal y w.reverse ∧ shift w.reverse=x-y) := by
    change (admits true x w ∧ x-shift w=y) ↔ _
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨?_,by rw [rev]; abel⟩
      rw [←rev]; apply backwards; simpa using p
    · rintro ⟨p,e⟩
      have eq : x-shift w.reverse=y := by rw [e]; abel
      have h := back (y:=x) (v:=w.reverse) (eq.symm ▸ p)
      exact ⟨by simpa using h,by rwa [rev] at eq⟩
  simp only [cond]
end LatticeDualKernel

namespace LatticeKernelBox
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeInteriorKernel

theorem both {m : ℕ} (hm : 2 ≤ m) {K A : ℝ} (kp : 0 ≤ K) (ap : 0 < A)
    (scale : 16*K^2 ≤ (m:ℝ)) (room : 32 ≤ lowerConstant K * A^2)
    (r : Bool) (x y : Point) (hx : A*Real.sqrt m ≤ (x.1:ℝ)) (hx' : A*Real.sqrt m ≤ (x.2:ℝ))
    (hy : A*Real.sqrt m ≤ (y.1:ℝ)) (hy' : A*Real.sqrt m ≤ (y.2:ℝ))
    (period : 4 ∣ (y-x).2-(y-x).1)
    (d1 : |((y-x).1:ℝ)| ≤ K*Real.sqrt m) (d2 : |((y-x).2:ℝ)| ≤ K*Real.sqrt m) :
    lowerConstant K/(2*(m:ℝ)) ≤ transition r x y (4*m) := by
  cases r
  · rw [forward]; exact interior hm kp ap scale room x y hx hx' hy hy' period d1 d2
  · rw [dual,forward]
    apply interior hm kp ap scale room y x hy hy' hx hx'
    · have e : (x-y).2-(x-y).1 = -((y-x).2-(y-x).1) := by simp; ring
      rwa [e,dvd_neg]
    · rwa [show (x-y).1 = -(y-x).1 by simp,Int.cast_neg,abs_neg]
    · rwa [show (x-y).2 = -(y-x).2 by simp,Int.cast_neg,abs_neg]

noncomputable def mass (r : Bool) (x : Point) (S : Finset Point) (n : ℕ) : ℝ := by
  classical exact avg n (fun w => if admits r x w ∧ walkEnd r x w ∈ S then 1 else 0)

private theorem sum_avg {α : Type*} (n : ℕ) (S : Finset α) (f : α → Word → ℝ) :
    avg n (fun w => ∑ y ∈ S, f y w)=∑ y ∈ S, avg n (f y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]

theorem mass_sum (r : Bool) (x : Point) (S : Finset Point) (n : ℕ) :
    mass r x S n=∑ y ∈ S, transition r x y n := by
  classical
  unfold transition mass
  rw [←sum_avg]
  congr 1; funext w
  by_cases h : admits r x w <;> simp [h,eq_comm]

theorem box (r : Bool) (x : Point) (S : Finset Point) (n : ℕ) {c : ℝ}
    (h : ∀ y ∈ S, c ≤ transition r x y n) : S.card*c ≤ mass r x S n := by
  rw [mass_sum]
  simpa using Finset.sum_le_sum h
end LatticeKernelBox

namespace LatticeCorridorBlock
open LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeInteriorKernel LatticeKernelBox

def places (x : Point) (t h : ℕ) : Finset Point :=
  Finset.univ.map (⟨fun ij : Fin h × Fin h =>
    (x.1+(t:ℤ)+4*(ij.1.val:ℤ),x.2+(t:ℤ)+4*(ij.2.val:ℤ)),by
      intro u v e
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      apply Prod.ext <;> apply Fin.ext <;> dsimp at a b <;> omega⟩)

theorem size (x : Point) (t h : ℕ) : (places x t h).card=h^2 := by simp [places,pow_two]

theorem bounds {x y : Point} {t h : ℕ} (hy : y ∈ places x t h) :
    (t:ℤ) ≤ y.1-x.1 ∧ y.1-x.1 ≤ t+4*(h:ℤ) ∧
    (t:ℤ) ≤ y.2-x.2 ∧ y.2-x.2 ≤ t+4*(h:ℤ) ∧ 4 ∣ (y-x).2-(y-x).1 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp hy
  let a : ℤ := x.1+t+4*(i:ℤ)
  let b : ℤ := x.2+t+4*(j:ℤ)
  change (t:ℤ) ≤ a-x.1 ∧ a-x.1 ≤ t+4*(h:ℤ) ∧ (t:ℤ) ≤ b-x.2 ∧ b-x.2 ≤ t+4*(h:ℤ) ∧ 4 ∣ (b-x.2)-(a-x.1)
  dsimp [a,b]
  have il := i.isLt
  have jl := j.isLt
  exact ⟨by omega,by omega,by omega,by omega,⟨(j:ℤ)-i,by ring⟩⟩

/-- An inward block of length 4t² can be confined to a narrow rectangle of endpoints
    at a probability cost independent of the block size and starting point. -/
theorem inward {t N : ℕ} (n4 : 4 ≤ N) (nt : 2*N ≤ t) {A : ℝ} (ap : 0 < A)
    (room : 32 ≤ lowerConstant 2*A^2) (r : Bool) (x : Point)
    (h1 : A*t ≤ (x.1:ℝ)) (h2 : A*t ≤ (x.2:ℝ)) :
    lowerConstant 2/(8*(N:ℝ)^2) ≤ mass r x (places x t (t/N)) (4*t^2) := by
  have np : 0 < N := by omega
  have tp : 8 ≤ t := by omega
  have ht : 2 ≤ t^2 := by nlinarith
  have tr : (8:ℝ) ≤ t := by exact_mod_cast tp
  have sr : Real.sqrt (t^2:ℕ)=(t:ℝ) := by push_cast; simp
  have sm : (t/N)*N ≤ t := Nat.div_mul_le_self .. 
  have small : 4*(t/N) ≤ t := by nlinarith
  have all (y : Point) (hy : y ∈ places x t (t/N)) :
      lowerConstant 2/(2*(t^2:ℕ)) ≤ transition r x y (4*t^2) := by
    obtain ⟨a,b,c,d,e⟩ := bounds hy
    refine both (m:=t^2) ht (K:=2) (by norm_num) ap (by push_cast; nlinarith) room r x y ?_ ?_ ?_ ?_ e ?_ ?_
    all_goals rw [sr]
    · exact h1
    · exact h2
    · exact h1.trans (by exact_mod_cast (show x.1 ≤ y.1 by omega))
    · exact h2.trans (by exact_mod_cast (show x.2 ≤ y.2 by omega))
    · change |((y.1-x.1:ℤ):ℝ)| ≤ 2*t
      rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ y.1-x.1 by omega))]
      exact_mod_cast (show y.1-x.1 ≤ 2*(t:ℤ) by omega)
    · change |((y.2-x.2:ℤ):ℝ)| ≤ 2*t
      rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ y.2-x.2 by omega))]
      exact_mod_cast (show y.2-x.2 ≤ 2*(t:ℤ) by omega)
  have lower := box r x _ _ all
  rw [size] at lower
  apply le_trans _ lower
  push_cast
  have mod := Nat.mod_add_div t N
  have rest := Nat.mod_lt t np
  have divge : t ≤ 2*(t/N)*N := by
    have hn : 1 ≤ t/N := (Nat.le_div_iff_mul_le np).2 (by omega)
    nlinarith
  have realge : (t:ℝ) ≤ 2*(t/N:ℕ)*N := by exact_mod_cast divge
  have sqge := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ t) realge
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left sqge (positive 2).le]
end LatticeCorridorBlock

#print axioms LatticeFreeEndpoint.local_lower
#print axioms LatticeWallExit.from_interior
#print axioms LatticeKernelBox.both
#print axioms LatticeCorridorBlock.inward
