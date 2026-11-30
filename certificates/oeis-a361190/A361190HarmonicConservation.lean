import A361190QuadrantComposition

import A361190ExcursionExponent

section
namespace LatticeMovingHarmonicProfile
open Filter Real LatticeHarmonicProfile LatticeWalkGreen LatticeDiscreteProfile
open scoped Topology
/-- The cubic error in the lattice harmonic function disappears on every diffusive spatial scale. -/
theorem normalized {H : LatticeWalkGreen.Field} {D : ℝ} (bound : ∀ q, |H q-u q| ≤ D*V q)
    (q : ℕ → LatticeWalkGreen.Site) (S : ℕ → ℝ) (grow : Tendsto S atTop atTop) {X Y : ℝ}
    (hx : Tendsto (fun n => ((q n).1:ℝ)/S n) atTop (𝓝 X))
    (hy : Tendsto (fun n => ((q n).2:ℝ)/S n) atTop (𝓝 Y)) :
    Tendsto (fun n => H (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
  let a (n : ℕ) := ((q n).1:ℝ)+1
  let b (n : ℕ) := ((q n).2:ℝ)+1
  have pos := grow.eventually_gt_atTop 0
  have one : Tendsto (fun n => 1/S n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have ax : Tendsto (fun n => a n/S n) atTop (𝓝 X) := by simpa [a,add_div] using hx.add one
  have by' : Tendsto (fun n => b n/S n) atTop (𝓝 Y) := by simpa [b,add_div] using hy.add one
  have gx : 0 ≤ X := le_of_tendsto_of_tendsto tendsto_const_nhds hx (pos.mono fun n p => by positivity)
  have gy : 0 ≤ Y := le_of_tendsto_of_tendsto tendsto_const_nhds hy (pos.mono fun n p => by positivity)
  have cont : Continuous (fun P : ℝ × ℝ => point P.1 P.2)  := by
    have cf : Continuous (fun P : ℝ × ℝ => (((P.1+P.2)/2:ℝ):ℂ)+((Real.sqrt 2*P.1/2:ℝ):ℂ)*Complex.I) := by fun_prop
    exact cf.congr (fun P => by apply Complex.ext <;> simp [point])
  have coords := cont.continuousAt.tendsto.comp (ax.prodMk_nhds by')
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point X Y) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (X+Y)/2 by positivity)) (by simpa using order_pos)
  have appr : Tendsto (fun n => u (q n)/(S n)^order) atTop (𝓝 (profile (point X Y))) := by
    apply (Complex.continuous_im.continuousAt.tendsto.comp (pw.tendsto.comp coords)).congr'
    filter_upwards [pos] with n p
    have eq : z (q n)=(S n:ℂ)*point (a n/S n) (b n/S n) := by
      apply Complex.ext <;> simp [z,point,a,b,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring
    change profile (point (a n/S n) (b n/S n))=profile (z (q n))/(S n)^order
    rw [eq,homogeneity _ p]; field_simp [Real.rpow_pos_of_pos p order |>.ne']
  let F (n : ℕ) := D*(a n/S n)*(b n/S n)*(7*(a n/S n)+4*(b n/S n))
  have poly : Tendsto F atTop (𝓝 (D*X*Y*(7*X+4*Y))) :=
    ((ax.const_mul D).mul by').mul ((ax.const_mul 7).add (by'.const_mul 4))
  have dec := (tendsto_rpow_neg_atTop (show 0 < order-3 by linarith [order_bounds.1])).comp grow
  have small : Tendsto (fun n => |H (q n)/(S n)^order-u (q n)/(S n)^order|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ (by simpa only [mul_zero] using poly.mul dec)
    filter_upwards [pos] with n p
    rw [←sub_div,abs_div,abs_of_pos (Real.rpow_pos_of_pos p _)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos p _)).mpr
    apply (bound _).trans_eq
    change D*barrier (a n) (b n)=(F n*(S n)^(-(order-3)))*(S n)^order
    rw [mul_assoc,←Real.rpow_add p,show -(order-3)+order=3 by ring]
    norm_num only [Real.rpow_ofNat]
    dsimp [F,barrier]; field_simp
  have e : Tendsto (fun n => H (q n)/(S n)^order-u (q n)/(S n)^order) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using small)
  simpa only [zero_add,sub_add_cancel] using e.add appr
end LatticeMovingHarmonicProfile
end

section
namespace LatticeDiffusiveWeightedTail
open LatticeHarmonicLift LatticeTiltBarrier LatticeStripStop LatticeGaussian
open LatticeHarmonicProfile (order order_bounds order_pos)
open Real

/-- Uniform integrability of the normalized harmonic weight on diffusive boxes. -/
theorem weighted {r H C} (h : Witness r H C) {n : ℕ} (hn : 0<n) (x : Site)
    {M : ℝ} (hm : 1 ≤ M) :
    power good r (beyond (M*Real.sqrt n) H) (4*n) x / (Real.sqrt n)^order ≤
      384*C*Real.exp (2+level x/Real.sqrt n-M/2) := by
  let S := Real.sqrt (n:ℝ)
  let B := M*S
  let G := beyond B H
  have sp : 0 < S := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have sq : S^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have kp : 0 < S^order := Real.rpow_pos_of_pos sp _
  have pos : 0 ≤ C*(S^order/S^4) := by positivity [h.coeff]
  have bd (y : Site) (hy : good y) : G y ≤ C*(S^order/S^4)*level y^4 := by
    dsimp only [G,beyond]; split
    · rename_i ok
      have low : S ≤ level y := (le_mul_of_one_le_left sp.le hm).trans ok.2.le
      have ratio : 1 ≤ level y/S := (one_le_div sp).mpr low
      have pow := Real.rpow_le_rpow_of_exponent_le ratio order_bounds.2.le
      rw [Real.rpow_ofNat,Real.div_rpow (by linarith : 0 ≤ level y) sp.le,div_pow] at pow
      have lam := (div_le_div_iff₀ kp (pow_pos sp 4)).mp pow
      have g : H y ≤ C*(level y)^order := growth h y hy
      apply g.trans
      calc
        C*level y^order ≤ C*((S^order/S^4)*level y^4) := by
          apply mul_le_mul_of_nonneg_left _ h.coeff.le
          field_simp
          linarith only [lam]
        _ = _ := by ring
    · have := size_pos hy
      positivity
  have twice : beyond B G = G := by funext y; dsimp [G,beyond]; split <;> simp_all
  have bpos : 0 < 1/S := by positivity
  have ub := weighted_tail pos bd x r (4*n) bpos B
  rw [twice] at ub
  have exponent : ((4*n:ℕ):ℝ)*(1/S)^2/2+1/S*level x-1/S*B/2=2+level x/S-M/2 := by
    dsimp only [B]; push_cast; rw [←sq]; field_simp; ring
  rw [exponent] at ub
  change power good r G (4*n) x / S^order ≤ 384*C*Real.exp (2+level x/S-M/2)
  apply (div_le_iff₀ kp).mpr
  apply ub.trans_eq
  have c : 384 * (C*(S^order/S^4))/(1/S)^4 = 384*C*S^order := by field_simp
  rw [c]; ring
end LatticeDiffusiveWeightedTail
end

section
namespace LatticeNormalizedWitness
open LatticeTiltBarrier LatticeHarmonicLift LatticeHarmonicProfile LatticeDiscreteProfile
open Real
theorem exists_normalized :
    ∃ h : LatticeWalkGreen.Field, ∃ D C : ℝ, (∀ x, |h x-u x| ≤ D*LatticeWalkGreen.V x) ∧
      Witness false (lift h) C := by
  obtain ⟨h,pos,har,⟨D,hD,bd⟩,_⟩ := positive_harmonic
  let C := Real.sqrt 2*order+12*D
  have step (i j : ℕ) : Q false (lift h) (i,j) = LatticeWalkGreen.T h (i,j) := by
    cases i <;> cases j <;> simp (disch := omega) [Q,free,lift,LatticeTiltBarrier.sign,good,LatticeWalkGreen.T]
    all_goals try split_ifs <;> try omega
    all_goals congr 8 <;> omega
  refine ⟨h,D,C,bd,⟨fun x hx => by simpa [lift,hx] using pos (x.1.toNat,x.2.toNat),
    fun x hx => by simp [lift,hx],?_,by dsimp [C]; positivity [order_pos],?_⟩⟩
  · intro x
    by_cases hx : good x
    · obtain ⟨i,j⟩ := x
      obtain ⟨hi,hj⟩ := hx
      lift i to ℕ using hi
      lift j to ℕ using hj
      rw [step,har]; simp [lift,good]
    · simp [Q,lift,hx]
  · intro x hx
    obtain ⟨i,j⟩ := x
    obtain ⟨hi,hj⟩ := hx
    lift i to ℕ using hi
    lift j to ℕ using hj
    simpa [C,lift,good,LatticeWallGrowth.size,LatticeWallGrowth.depth,size,depth] using LatticeWallGrowth.forward hD bd (i,j)
end LatticeNormalizedWitness
end

section
namespace LatticeHarmonicExtension
open Filter Real LatticeWordSlacks LatticeRectangleIntegral LatticeHarmonicProfile
open scoped Topology

noncomputable def weight (X : ℝ × ℝ) := profile (point (max X.1 0) (max X.2 0))
def natural (z : Point) : LatticeWalkGreen.Site := (z.1.toNat,z.2.toNat)

theorem continuous_weight : Continuous weight := by
  let a (P : ℝ × ℝ) := max P.1 0
  let b (P : ℝ × ℝ) := max P.2 0
  have c : Continuous (fun P : ℝ × ℝ => point (a P) (b P)) := by
    have cf : Continuous (fun P : ℝ × ℝ => (((a P+b P)/2:ℝ):ℂ)+((Real.sqrt 2*a P/2:ℝ):ℂ)*Complex.I) := by dsimp [a,b]; fun_prop
    exact cf.congr (fun P => by apply Complex.ext <;> simp [point])
  apply continuous_iff_continuousAt.mpr
  intro X
  have pw := Complex.continuousAt_cpow_const_of_re_pos (z:=point (a X) (b X)) (w:=(order:ℂ))
    (Or.inl (show 0 ≤ (a X+b X)/2 by dsimp [a,b]; positivity)) (by simpa using order_pos)
  exact Complex.continuous_im.continuousAt.comp_of_eq (pw.comp_of_eq (c.continuousAt (x:=X)) rfl) rfl

theorem nonneg (X : ℝ × ℝ) : 0 ≤ weight X := by
  obtain ⟨i,j⟩ := X
  by_cases a : 0 < i
  · by_cases b : 0 < j
    · simpa [weight,max_eq_left a.le,max_eq_left b.le] using (positive_inside a b).le
    · simp [weight,max_eq_left a.le,max_eq_right (le_of_not_gt b),(wall_values a.le).1]
  · simp [weight,max_eq_right (le_of_not_gt a),(wall_values (le_max_right j 0)).2]

theorem limit {h : LatticeWalkGreen.Field} {D : ℝ}
    (bd : ∀ q, |h q-LatticeDiscreteProfile.u q| ≤ D*LatticeWalkGreen.V q)
    (z : ℕ → Point) (Z : ℝ × ℝ) (cz : converges z Z) :
    Tendsto (fun n : ℕ => h (natural (z n))/(Real.sqrt n)^order) atTop (𝓝 (weight Z)) := by
  have coord (k : ℕ → ℤ) (t : ℝ) (l : Tendsto (fun n : ℕ => (k n:ℝ)/Real.sqrt n) atTop (𝓝 t)) :
      Tendsto (fun n : ℕ => ((k n).toNat:ℝ)/Real.sqrt n) atTop (𝓝 (max t 0)) := by
    apply (l.max (tendsto_const_nhds (x:=(0:ℝ)))).congr
    intro n
    have cast : ((k n).toNat:ℝ)=max (k n:ℝ) 0 := by exact_mod_cast (Int.toNat_eq_max (k n))
    rw [cast,←max_div_div_right (Real.sqrt_nonneg _),zero_div]
  exact LatticeMovingHarmonicProfile.normalized bd (fun n => natural (z n)) (fun n : ℕ => Real.sqrt n)
    LatticeRectangleAxis.root_grows (coord _ _ cz.2.1) (coord _ _ cz.2.2)

end LatticeHarmonicExtension
end

section
namespace LatticeHarmonicBoxLaw
open Real Filter Set MeasureTheory LatticeRectangleIntegral LatticeQuadrantLocalLimit LatticeQuadrantConvolution
open LatticeWordSlacks (Point)
open LatticeDualKernel LatticeQuadrantClosure LatticeHarmonicExtension LatticeUnitGrid
open LatticeHarmonicProfile (order order_pos)
open LatticeTiltBarrier LatticeHarmonicLift
open scoped Topology

noncomputable def sum (B : Box) (H : Site → ℝ) (n : ℕ) (x : Point) :=
  ∑ z ∈ B.grid n, transition false x z (4*n)*H z

theorem law {h : LatticeWalkGreen.Field} {C D : ℝ} (wit : Witness false (lift h) C)
    (bd : ∀ q, |h q-LatticeDiscreteProfile.u q| ≤ D*LatticeWalkGreen.V q)
    (X : ℝ × ℝ) (x : ℕ → Point) (cx : converges x X) {M : ℝ} (mp : 0 < M) :
    Tendsto (fun n : ℕ => sum (LatticeMeshUpper.box M mp) (lift h) n (x n)/(Real.sqrt n)^order) atTop
      (𝓝 ((1/4)*(∫ z in square M, density X z*weight z))) := by
  let B := LatticeMeshUpper.box M mp
  obtain ⟨U,hu⟩ := (isCompact_Icc (a:=((0,0):ℝ × ℝ)) (b:=(M,M))).bddAbove_image continuous_weight.continuousOn
  let L := max 1 (max U (C*(2*M+4)^order))
  have lp : 0<L := zero_lt_one.trans_le (le_max_left ..)
  let H (n : ℕ) (z : Point) := h (natural z)/(Real.sqrt n)^order
  have pos (z : Point) : 0 ≤ h (natural z) := by
    have e := wit.pos (((natural z).1:ℤ),((natural z).2:ℤ)) (by simp [good])
    simpa only [lift,good,Nat.cast_nonneg,Int.toNat_natCast,if_true,and_self] using e.le
  let v (n : ℕ) (z : Point) := min (H n z) L/L
  let V (Z : ℝ × ℝ) := min (weight Z) L/L
  have large (n : ℕ) (hn : 0 < n) (z : Point) (mem : z ∈ B.grid n) :
      good z ∧ H n z ≤ L := by
    obtain ⟨⟨⟨a,b⟩,c,d⟩,_⟩ := (LatticeMidpointSites.mem_iff mp.le mp.le hn z).mp mem
    have sp : 0 < Real.sqrt n := by positivity
    have s1 : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by exact_mod_cast hn)
    have gz : good z := ⟨by have q := (le_div_iff₀ sp).mp a; simp only [zero_mul] at q; exact_mod_cast q,
      by have q := (le_div_iff₀ sp).mp c; simp only [zero_mul] at q; exact_mod_cast q⟩
    refine ⟨gz,?_⟩
    have top : size z/Real.sqrt n ≤ 2*M+4 := by
      apply (div_le_iff₀ sp).mpr
      dsimp [size]; linarith [(div_lt_iff₀ sp).mp b,(div_lt_iff₀ sp).mp d]
    have gr := growth wit z gz
    change h (natural z)/(Real.sqrt n)^order ≤ L
    have k : lift h z = h (natural z) := if_pos gz
    rw [←k]; apply (div_le_div_of_nonneg_right gr (Real.rpow_nonneg sp.le _)).trans
    rw [mul_div_assoc,←Real.div_rpow (le_trans zero_le_one (size_pos gz)) sp.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (le_trans zero_le_one (size_pos gz)) sp.le) top order_pos.le) wit.coeff.le).trans
      ((le_max_right ..).trans (le_max_right ..))
  have lim := integrate B (fun n z => ((n:ℝ)*transition false (x n) z (4*n))*v n z)
    (fun Z => density X Z*V Z) (by
      intro n z
      have k := LatticeKernelEndpointGradient.bounds false n (x n) z
      have p : 0 ≤ v n z := div_nonneg (le_min (div_nonneg (pos z) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) lp.le) lp.le
      have u : v n z ≤ 1 := (div_le_one lp).mpr (min_le_right ..)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) k.1) p)]
      simpa using mul_le_mul k.2 u p zero_le_one) (by
      intro z Z cz
      have a := all_endpoints X Z x z cx.2 cz.2 (cx.1.and cz.1 |>.mono (fun _ s => LatticeInteriorGlue.diff_per s.1 s.2))
      exact a.mul (((limit bd z Z cz).min tendsto_const_nhds).div_const L))
  have eqint : (∫ z in square M, density X z*V z) = (∫ z in square M,density X z*weight z)/L := by
    rw [←integral_div]
    apply setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
    intro z hz
    have w := hu (mem_image_of_mem weight (show z ∈ Icc (0,0) (M,M) from ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2.le,hz.2.2.le⟩))
    dsimp only [V]; rw [min_eq_left (w.trans ((le_max_left ..).trans (le_max_right ..)))]; ring
  have total : (B.area/4*(∫ p in unitSquare, density X (B.atPoint p)*V (B.atPoint p)))*L =
      1/4*(∫ z in square M,density X z*weight z) := by
    have e := rescale mp (fun z => density X z*V z)
    change B.area*_=_ at e
    rw [eqint] at e
    calc
      _ = (B.area*(∫ p in unitSquare,density X (B.atPoint p)*V (B.atPoint p)))*L/4 := by ring
      _ = _ := by rw [e]; field_simp
  have scaled := lim.mul_const L
  rw [total] at scaled
  apply scaled.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨good,cap⟩ := large n hn z hz
  dsimp only [v]; rw [min_eq_left cap]
  change _ = transition false (x n) z (4*n)*lift h z/(Real.sqrt n)^order
  rw [show lift h z=h (natural z) from if_pos good]
  dsimp only [H]; field_simp
end LatticeHarmonicBoxLaw
end

section
namespace LatticeHarmonicBoxTail
open Real Filter Set
open LatticeWordSlacks (Word Point)
open LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeRectangleIntegral
open LatticeTiltBarrier LatticeStripStop LatticeHarmonicLift LatticeGaussian LatticeHarmonicBoxLaw
open LatticeHarmonicProfile (order)
open scoped Topology Classical

lemma restricted (B : Box) (H : Site → ℝ) (n : ℕ) (x : Point) :
    sum B H n x=avg (4*n) (fun w => if admits false x w ∧ walkEnd false x w ∈ B.grid n then H (walkEnd false x w) else 0) := by
  classical
  let f (z : Point) (w : Word) := (if admits false x w ∧ walkEnd false x w=z then 1 else 0:ℝ)*H z
  have co (z) : avg (4*n) (f z)=transition false x z (4*n)*H z := by
    have e (w : Word) : f z w=H z*(if admits false x w ∧ walkEnd false x w=z then 1 else 0) := mul_comm ..
    rw [show f z = _ from funext e,scale]; exact mul_comm ..
  have swap (m : ℕ) (g : Point → Word → ℝ) :
      avg m (fun w => ∑ z ∈ B.grid n,g z w)=∑ z ∈ B.grid n,avg m (g z) := by
    induction m generalizing g with
    | zero => rfl
    | succ m ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]
  unfold sum; rw [←Finset.sum_congr rfl (fun z (_ : z ∈ B.grid n) => co z),←swap]
  congr 1; funext w
  by_cases a : admits false x w <;> by_cases b : walkEnd false x w ∈ B.grid n <;> simp [f,a,b]

theorem bound {H C} (wit : Witness false H C) {n : ℕ} (hn : 0 < n) (x : Point) (per : compatible x)
    {M : ℝ} (hm : 1 ≤ M) :
    0 ≤ (H x-sum (LatticeMeshUpper.box M (zero_lt_one.trans_le hm)) H n x)/(Real.sqrt n)^order ∧
      (H x-sum (LatticeMeshUpper.box M (zero_lt_one.trans_le hm)) H n x)/(Real.sqrt n)^order ≤
      384*C*Real.exp (2+level x/Real.sqrt n-M/2) := by
  classical
  let B := LatticeMeshUpper.box M (zero_lt_one.trans_le hm)
  let b := M*Real.sqrt n
  have off (y : Point) (g : ¬good y) : beyond b H y=0 := by simp [beyond,g]
  have representation : H x=LatticeWordKernel.evolve false (4*n) H x :=
    (fixed wit _ _).symm.trans (LatticeEntranceTransfer.power_eq _ _ _ _ wit.off)
  have nonneg (y : Point) : 0 ≤ H y := by
    by_cases gy : good y
    · exact (wit.pos y gy).le
    · rw [wit.off y gy]
  have subavg (k : ℕ) (f g : Word → ℝ) : avg k (fun w => f w-g w)=avg k f-avg k g := by
    induction k generalizing f g with
    | zero => rfl
    | succ k ih => simp only [avg,ih]; ring
  have lower : 0 ≤ H x-sum B H n x := by
    rw [representation,restricted,LatticeWordKernel.evolve,←subavg]
    apply (LatticeWallExit.constant (4*n) 0).symm.le.trans
    apply mono; intro w _
    split_ifs <;> simp_all [nonneg]
  have upper : H x-sum B H n x ≤ power good false (beyond b H) (4*n) x := by
    rw [representation,restricted,LatticeEntranceTransfer.power_eq _ _ _ _ off,LatticeWordKernel.evolve,LatticeWordKernel.evolve,←subavg]
    apply mono; intro w len
    let y := walkEnd false x w
    by_cases live : admits false x w
    · have gy : good y := by simpa only [List.take_length] using live w.length le_rfl
      have cp : compatible y := LatticeSkeletonEvents.compatible_add per (LatticeSkeletonEvents.period w len)
      have inside (low : level y ≤ b) : y ∈ B.grid n := by
        have sp : 0 < Real.sqrt n := by positivity
        have a : (0:ℝ) ≤ y.1 := by exact_mod_cast gy.1
        have c : (0:ℝ) ≤ y.2 := by exact_mod_cast gy.2
        refine (LatticeMidpointSites.mem_iff (zero_le_one.trans hm) (zero_le_one.trans hm) hn y).mpr ⟨⟨⟨div_nonneg a sp.le,?_⟩,div_nonneg c sp.le,?_⟩,cp⟩
        all_goals apply (div_lt_iff₀ sp).mpr; dsimp [level,b] at low; linarith
      change (if admits false x w then H y else 0)-(if admits false x w ∧ y ∈ B.grid n then H y else 0) ≤
        (if admits false x w then beyond b H y else 0)
      by_cases p : y ∈ B.grid n
      · simp only [live,p,and_self,if_true,sub_self,beyond,gy,true_and]; split <;> simp [nonneg]
      · have far : b<level y := lt_of_not_ge (fun h => p (inside h))
        simp [live,p,beyond,gy,far]
    · simp [live]
  exact ⟨div_nonneg lower (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    (div_le_div_of_nonneg_right upper (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans
      (LatticeDiffusiveWeightedTail.weighted wit hn x hm)⟩
end LatticeHarmonicBoxTail
end

section
namespace LatticeHarmonicConservation
open Real Filter Set MeasureTheory LatticeQuadrantLocalLimit LatticeQuadrantConvolution
open LatticeQuadrantRegularity LatticeInteriorSequences LatticeHarmonicExtension LatticeRectangleIntegral
open LatticeHarmonicLift LatticeTiltBarrier LatticeHarmonicBoxLaw LatticeUnitGrid
open LatticeHarmonicProfile (order)
open scoped Topology

lemma cutoff {h : LatticeWalkGreen.Field} {D C : ℝ} (wit : Witness false (lift h) C)
    (bd : ∀ q, |h q-LatticeDiscreteProfile.u q| ≤ D*LatticeWalkGreen.V q)
    (X : ℝ × ℝ) (px : positive X) {M : ℝ} (hm : 1 ≤ M) :
    0 ≤ weight X-1/4*(∫ z in square M,density X z*weight z) ∧
    weight X-1/4*(∫ z in square M,density X z*weight z) ≤ 384*C*Real.exp (2+(X.1+X.2)-M/2) := by
  let x := sample X
  have cx := sample_converges X
  have gx : ∀ᶠ n in atTop, good (x n) := by
    filter_upwards [cx.2.1.eventually_const_lt px.1,cx.2.2.eventually_const_lt px.2,eventually_ge_atTop 1] with n a b hn
    have s : 0 < Real.sqrt n := by positivity
    have i := (lt_div_iff₀ s).mp a
    have j := (lt_div_iff₀ s).mp b
    simp only [zero_mul] at i j
    exact ⟨by exact_mod_cast i.le,by exact_mod_cast j.le⟩
  have total : Tendsto (fun n : ℕ => lift h (x n)/(Real.sqrt n)^order) atTop (𝓝 (weight X)) := by
    apply (limit bd x X cx).congr'
    filter_upwards [gx] with n g; rw [lift,if_pos g]; rfl
  have law := total.sub (LatticeHarmonicBoxLaw.law wit bd X x cx (zero_lt_one.trans_le hm))
  have four : Tendsto (fun n : ℕ => 4/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
  have level : Tendsto (fun n : ℕ => LatticeGaussian.level (x n)/Real.sqrt n) atTop (𝓝 (X.1+X.2)) := by
    simpa [x,LatticeGaussian.level,add_div] using (cx.2.1.add cx.2.2).add four
  have tail := (Real.continuous_exp.continuousAt.tendsto.comp ((level.const_add 2).sub_const (M/2))).const_mul (384*C)
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds law
    filter_upwards [cx.1,eventually_ge_atTop 1] with n cp hn
    simpa only [sub_div,Function.comp_apply] using (LatticeHarmonicBoxTail.bound wit hn (x n) cp hm).1
  · apply le_of_tendsto_of_tendsto law tail
    filter_upwards [cx.1,eventually_ge_atTop 1] with n cp hn
    simpa only [sub_div,Function.comp_apply] using (LatticeHarmonicBoxTail.bound wit hn (x n) cp hm).2

/-- Conservation of the explicit homogeneous harmonic profile for the two-wall continuum kernel. -/
theorem preserves (X : ℝ × ℝ) :
    (∫ z : ℝ × ℝ, density X z*weight z) = 4*weight X := by
  by_cases px : positive X
  swap
  · have z (y : ℝ × ℝ) : density X y=0 := dif_neg (fun c => px c.1)
    have wx : weight X = 0 := by
      by_cases a : 0 < X.1
      · have b : X.2 ≤ 0 := le_of_not_gt (fun t => px ⟨a,t⟩)
        simp [weight,max_eq_left a.le,max_eq_right b,(LatticeHarmonicProfile.wall_values a.le).1]
      · simp [weight,max_eq_right (le_of_not_gt a),(LatticeHarmonicProfile.wall_values (le_max_right X.2 0)).2]
    simp [z,wx]
  obtain ⟨h,D,C,bd,wit⟩ := LatticeNormalizedWitness.exists_normalized
  let F (z : ℝ × ℝ) := density X z*weight z
  let Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have qm : MeasurableSet Q := measurableSet_Ici.prod measurableSet_Ici
  have sub (n : ℕ) : square n ⊆ Q := fun _ h => ⟨h.1.1,h.2.1⟩
  have cov : AECover (volume.restrict Q) atTop (fun n : ℕ => square n) := by
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) qm] with z hz
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop z.1,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop z.2] with n a b
      exact ⟨⟨hz.1,a⟩,hz.2,b⟩
    · intro n; exact measurableSet_Ico.prod measurableSet_Ico
  have cont : Continuous F := (continuous_density.comp (continuous_const.prodMk continuous_id)).mul continuous_weight
  have inside (n : ℕ) : square n ⊆ Icc (0,0) ((n:ℝ),(n:ℝ)) :=
    fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2.le,h.2.2.le⟩
  have int (n : ℕ) : IntegrableOn F (square n) (volume.restrict Q) := by
    rw [IntegrableOn,Measure.restrict_restrict_of_subset (sub n)]
    exact (cont.integrableOn_Icc (μ:=volume)).mono_set (inside n)
  let J (n : ℕ) := ∫ z in square n, F z
  have ev : ∀ᶠ n : ℕ in atTop, 0 ≤ weight X-1/4*J n ∧ weight X-1/4*J n ≤
      384*C*Real.exp (2+(X.1+X.2)-(n:ℝ)/2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cutoff wit bd X px (by exact_mod_cast hn)
  have grow : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have decay := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).const_mul (384*C*Real.exp (2+(X.1+X.2)))
  have tiny : Tendsto (fun n : ℕ => weight X-1/4*J n) atTop (𝓝 0) := by
    apply squeeze_zero' (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2)
    simpa only [Function.comp_apply,Real.exp_sub,Real.exp_neg,div_eq_mul_inv,mul_assoc,mul_zero] using decay
  have lim : Tendsto J atTop (𝓝 (4*weight X)) := by
    have h := (tendsto_const_nhds (x:=4*weight X)).sub (tiny.const_mul 4)
    simp only [mul_zero,sub_zero] at h
    exact h.congr (fun n => by ring)
  have total := cov.integral_eq_of_tendsto_of_nonneg_ae (4*weight X)
    (ae_of_all _ (fun z => mul_nonneg (envelope X z).1 (nonneg z))) int
    (by simpa only [Measure.restrict_restrict_of_subset (sub _)] using lim)
  have zero : ∀ z, z ∉ Q → F z=0 := by
    intro z hz
    have outside : ¬(positive X ∧ positive z) := fun h => hz ⟨h.2.1.le,h.2.2.le⟩
    change density X z*_=0
    rw [density,dif_neg outside,zero_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero zero).symm.trans total
end LatticeHarmonicConservation
end

section
namespace LatticeDoobDensity
open Real Filter Set MeasureTheory LatticeHarmonicExtension LatticeQuadrantLocalLimit LatticeQuadrantSymmetry
open LatticeInteriorSequences LatticeQuadrantConvolution LatticeHarmonicProfile LatticeHarmonicBoxLaw
open LatticeTiltBarrier LatticeHarmonicLift LatticeRectangleIntegral
open LatticeWordSlacks (Point)
open scoped Topology

noncomputable def kernel (X Y : ℝ × ℝ) := density X Y * weight Y / (4*weight X)

lemma weight_pos {X : ℝ × ℝ} (px : positive X) : 0 < weight X := by
  simpa [weight,max_eq_left px.1.le,max_eq_left px.2.le] using positive_inside px.1 px.2

theorem normalized {X : ℝ × ℝ} (px : positive X) : (∫ z : ℝ × ℝ, kernel X z)=1 := by
  simp only [kernel,integral_div,LatticeHarmonicConservation.preserves]
  exact div_self (by positivity [weight_pos px])

theorem reversible (X Y : ℝ × ℝ) : (weight X)^2*kernel X Y = (weight Y)^2*kernel Y X := by
  unfold kernel
  by_cases x : weight X=0
  · simp [x]
  by_cases y : weight Y=0
  · simp [y]
  rw [symmetric Y X]
  field_simp

/-- Rectangular laws of the discrete Doob transform converge from diffusive interior starts. -/
theorem box_probability {h : LatticeWalkGreen.Field} {C D : ℝ} (wit : Witness false (lift h) C)
    (bd : ∀ q, |h q-LatticeDiscreteProfile.u q| ≤ D*LatticeWalkGreen.V q)
    {X : ℝ × ℝ} (px : positive X) (x : ℕ → Point) (cx : converges x X) {M : ℝ} (mp : 0 < M) :
    Tendsto (fun n : ℕ => sum (LatticeMeshUpper.box M mp) (lift h) n (x n)/lift h (x n)) atTop
      (𝓝 (∫ z in square M, kernel X z)) := by
  have den : Tendsto (fun n : ℕ => lift h (x n)/(Real.sqrt n)^order) atTop (𝓝 (weight X)) := by
    apply (limit bd x X cx).congr'
    filter_upwards [cx.2.1.eventually_const_lt px.1,cx.2.2.eventually_const_lt px.2,eventually_ge_atTop 1] with n a b hn
    have sp : 0 < Real.sqrt n := by positivity
    have i := (lt_div_iff₀ sp).mp a
    have j := (lt_div_iff₀ sp).mp b
    simp only [zero_mul] at i j
    have good : LatticeTiltBarrier.good (x n) := ⟨by exact_mod_cast i.le,by exact_mod_cast j.le⟩
    rw [lift,if_pos good]; rfl
  have l := (law wit bd X x cx mp).div den (weight_pos px).ne'
  simp only [kernel,integral_div]
  convert l.congr' _ using 1
  · congr 1; ring
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (Real.sqrt n)^order ≠ 0) _ _
end LatticeDoobDensity
end

#print axioms LatticeMovingHarmonicProfile.normalized

#print axioms LatticeDiffusiveWeightedTail.weighted

#print axioms LatticeHarmonicBoxLaw.law

#print axioms LatticeHarmonicConservation.preserves

#print axioms LatticeDoobDensity.normalized

#print axioms LatticeDoobDensity.reversible

#print axioms LatticeDoobDensity.box_probability
