import A361190QuadrantLimit

section
namespace LatticeInteriorUniform
open Filter Real LatticeWordSlacks LatticeRectangleIntegral LatticeInteriorSequences LatticeQuadrantLocalLimit
open LatticeQuadrantCompatible LatticeDualKernel LatticeLatticeSampling LatticeUniformGaussian
open scoped Topology Classical
lemma scaled_converges {z : ℕ → Point} {Z : ℝ × ℝ} : scales z Z ↔
    Tendsto (fun n => scaled n (z n)) atTop (𝓝 Z) := by
  constructor
  · intro h; exact h.1.prodMk_nhds h.2
  · intro h; exact ⟨continuous_fst.continuousAt.tendsto.comp h,continuous_snd.continuousAt.tendsto.comp h⟩

def hasLimit (X Y : ℝ × ℝ) := ∀ x y : ℕ → Point, scales x X → scales y Y →
  (∀ᶠ n in atTop,compatible (y n-x n)) → Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density X Y))
theorem along_of_limit {φ : ℕ → ℕ} (mono : StrictMono φ) {X Y : ℝ × ℝ} (law : hasLimit X Y)
    (x y : ℕ → Point) (cx : Tendsto (fun k => scaled (φ k) (x k)) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (y k)) atTop (𝓝 Y)) (cp : ∀ᶠ k in atTop, compatible (y k-x k)) :
    Tendsto (fun k => (φ k:ℝ)*transition false (x k) (y k) (4*φ k)) atTop (𝓝 (density X Y)) := by
  let P := fill φ (fun k => (x k,y k)) (fun n => (sample X n,sample Y n))
  have cv (pr : Point × Point → Point) (Z : ℝ × ℝ)
      (base : Tendsto (fun n => scaled n (pr (sample X n,sample Y n))) atTop (𝓝 Z))
      (sel : Tendsto (fun k => scaled (φ k) (pr (x k,y k))) atTop (𝓝 Z)) : scales (fun n => pr (P n)) Z := by
    apply scaled_converges.mpr; apply Metric.tendsto_nhds.mpr
    intro e ep
    exact transfer mono _ _ (fun n s => dist (scaled n (pr s)) Z < e)
      (Metric.tendsto_nhds.mp base _ ep) (Metric.tendsto_nhds.mp sel _ ep)
  have per : ∀ᶠ n in atTop, compatible ((P n).2-(P n).1) := by
    apply transfer mono (fun k => (x k,y k)) (fun n => (sample X n,sample Y n))
      (fun _ (p : Point × Point) => compatible (p.2-p.1)) _ cp
    filter_upwards [(sample_converges X).1,(sample_converges Y).1] with n a b
    change 4 ∣ ((sample Y n).2-(sample X n).2)-((sample Y n).1-(sample X n).1)
    rw [show ((sample Y n).2-(sample X n).2)-((sample Y n).1-(sample X n).1) =
      ((sample Y n).2-(sample Y n).1)-((sample X n).2-(sample X n).1) by abel]
    exact dvd_sub b a
  have l := law _ _ (cv Prod.fst X (scaled_converges.mp (sample_converges X).2) cx)
    (cv Prod.snd Y (scaled_converges.mp (sample_converges Y).2) cy) per
  simpa [Function.comp_def,P,on_indices mono] using l.comp mono.tendsto_atTop

theorem along {φ : ℕ → ℕ} (mono : StrictMono φ) {X Y : ℝ × ℝ} (px : positive X) (py : positive Y)
    (x y : ℕ → Point) (cx : Tendsto (fun k => scaled (φ k) (x k)) atTop (𝓝 X))
    (cy : Tendsto (fun k => scaled (φ k) (y k)) atTop (𝓝 Y)) (cp : ∀ᶠ k in atTop, compatible (y k-x k)) :
    Tendsto (fun k => (φ k:ℝ)*transition false (x k) (y k) (4*φ k)) atTop (𝓝 (density X Y)) := along_of_limit mono (local_limit px py) x y cx cy cp

theorem neighborhood_of_limit {X Y : ℝ × ℝ} (law : hasLimit X Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) →
      dist (scaled n x) X < δ → dist (scaled n y) Y < δ →
        |(n:ℝ)*transition false x y (4*n)-density X Y| < ε := by
  classical
  by_contra hn
  let radius (k : ℕ) := 1/((k:ℝ)+1)
  have rp (k) : 0 < radius k := by dsimp [radius]; positivity
  have rv : Tendsto radius atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (by apply tendsto_atTop.mpr; intro b; filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n h; linarith)
  have bad (k b : ℕ) : ∃ n : ℕ, b ≤ n ∧ ∃ x y : Point, compatible (y-x) ∧
      dist (scaled n x) X < radius k ∧ dist (scaled n y) Y < radius k ∧
      ε ≤ |(n:ℝ)*transition false x y (4*n)-density X Y| := by
    by_contra! no
    apply hn; refine ⟨radius k,rp k,eventually_atTop.mpr ⟨b,?_⟩⟩
    intro n hb x y cp cx cy; exact no n hb x y cp cx cy
  choose time bound x y per a b fail using bad
  let φ : ℕ → ℕ := Nat.rec (time 0 0) (fun k prev => time (k+1) (prev+1))
  let start (k : ℕ) := match k with | 0 => 0 | j+1 => φ j+1
  have id (k : ℕ) : φ k=time k (start k) := by cases k <;> rfl
  have mono : StrictMono φ := strictMono_nat_of_lt_succ (fun k => bound (k+1) (φ k+1))
  let u (k : ℕ) := x k (start k)
  let v (k : ℕ) := y k (start k)
  have close (z : ℕ → Point) (Z : ℝ × ℝ) (h : ∀ k,dist (scaled (φ k) (z k)) Z < radius k) :
      Tendsto (fun k => scaled (φ k) (z k)) atTop (𝓝 Z) := by
    apply Metric.tendsto_nhds.mpr; intro e pos
    filter_upwards [rv.eventually_lt_const pos] with k hk
    exact (h k).trans hk
  have limit := along_of_limit mono law u v (close u X (fun k => by rw [id]; exact a ..))
    (close v Y (fun k => by rw [id]; exact b ..)) (Eventually.of_forall (fun k => per ..))
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp limit ε ep).exists
  rw [Real.dist_eq,id] at h
  exact (not_lt_of_ge (fail k (start k))) h
theorem neighborhood {X Y : ℝ × ℝ} (px : positive X) (py : positive Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) →
      dist (scaled n x) X < δ → dist (scaled n y) Y < δ →
        |(n:ℝ)*transition false x y (4*n)-density X Y| < ε := neighborhood_of_limit (local_limit px py) ep
end LatticeInteriorUniform
end

section
namespace LatticeInteriorGlue
open Real Filter Set MeasureTheory LatticeRectangleIntegral LatticeGaussianSkeleton LatticeDualKernel
open LatticeInteriorSequences LatticeQuadrantLocalLimit LatticeWordSlacks LatticeUniformGaussian
open scoped Topology
lemma card_limit (B : Box) :
    Tendsto (fun n : ℕ => ((B.grid n).card:ℝ)/n) atTop (𝓝 (B.area/4)) := by
  have h := integrate B (fun _ _ => (1:ℝ)) (fun _ => 1) (by intros; norm_num)
    (fun _ _ _ => tendsto_const_nhds)
  simpa [LatticeUnitGrid.unitSquare,Measure.volume_eq_prod,Real.volume_real_Ico,div_eq_inv_mul] using h

lemma near_points {X Z : ℝ × ℝ} (px : positive X) (pz : positive Z) {k : ℝ} (pk : k < density X Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x z : Point, compatible (z-x) →
      dist (scaled n x) X < δ → dist (scaled n z) Z < δ → k ≤ (n:ℝ)*transition false x z (4*n) := by
  obtain ⟨δ,dp,h⟩ := LatticeInteriorUniform.neighborhood px pz (sub_pos.mpr pk)
  refine ⟨δ,dp,?_⟩
  filter_upwards [h] with n hn
  intro x z per a b
  linarith only [(abs_lt.mp (hn x z per a b)).1]

lemma diff_per {x z : Point} (a : compatible x) (b : compatible z) : compatible (z-x) := by
  dsimp [compatible] at *; omega

lemma midpoint {X Y Z : ℝ × ℝ} (px : positive X) (py : positive Y) (pz : positive Z)
    (left : 0 < density (dilate (Real.sqrt 2) X) Z)
    (right : 0 < density Z (dilate (Real.sqrt 2) Y)) : 0 < density X Y := by
  let S := dilate (Real.sqrt 2) X
  let T := dilate (Real.sqrt 2) Y
  have ps : positive S := ⟨mul_pos (by positivity) px.1,mul_pos (by positivity) px.2⟩
  have pt : positive T := ⟨mul_pos (by positivity) py.1,mul_pos (by positivity) py.2⟩
  let k := min (density S Z) (density Z T)/2
  have kp : 0 < k := half_pos (lt_min left right)
  have kl : k < density S Z := lt_of_lt_of_le (half_lt_self (lt_min left right)) (min_le_left ..)
  have kr : k < density Z T := lt_of_lt_of_le (half_lt_self (lt_min left right)) (min_le_right ..)
  obtain ⟨a,ap,ha⟩ := near_points ps pz kl
  obtain ⟨b,bp,hb⟩ := near_points pz pt kr
  let r := min a b/2
  have rp : 0 < r := half_pos (lt_min ap bp)
  let B : Box := ⟨Z.1-r,Z.1+r,Z.2-r,Z.2+r,by linarith,by linarith⟩
  have grid {n : ℕ} (hn : 0 < n) {z : Point} (hz : z ∈ B.grid n) :
      dist (scaled n z) Z ≤ r ∧ compatible z := by
    obtain ⟨⟨⟨x1,x2⟩,y1,y2⟩,per⟩ := (LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z).mp hz
    dsimp [B] at x1 x2 y1 y2
    exact ⟨by rw [Prod.dist_eq,max_le_iff]; simp only [Real.dist_eq,scaled,abs_le]; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,per⟩
  let x (n : ℕ) := sample X (2*n)
  let y (n : ℕ) := sample Y (2*n)
  have hx : converges x S := by simpa [x,S] using progression_limit (sample_converges X) (l:=2) (by decide) 0
  have hy : converges y T := by simpa [y,T] using progression_limit (sample_converges Y) (l:=2) (by decide) 0
  have lim := (two_wall X Y px py _ _ (sample_converges X) (sample_converges Y)).comp (progression (l:=2) (by decide) 0)
  have full : Tendsto (fun n : ℕ => (2*(n:ℝ))*transition false (x n) (y n) ((4*n)+(4*n))) atTop (𝓝 (density X Y)) := by
    simpa [Function.comp_def,x,y,show ∀ n : ℕ,4*(2*n)=4*n+4*n by intro n; ring] using lim
  have g := (card_limit B).const_mul (2*k^2)
  have le : 2*k^2*(B.area/4) ≤ density X Y := by
    apply le_of_tendsto_of_tendsto g full
    filter_upwards [ha,hb,Metric.tendsto_nhds.mp (LatticeInteriorUniform.scaled_converges.mp hx.2) a ap,
      Metric.tendsto_nhds.mp (LatticeInteriorUniform.scaled_converges.mp hy.2) b bp,hx.1,hy.1,eventually_ge_atTop 1]
      with n lo hi sx sy perX perY pos
    have leg (z : Point) (mem : z ∈ B.grid n) :
        k^2 ≤ (n:ℝ)^2*(transition false (x n) z (4*n)*transition false z (y n) (4*n)) := by
      obtain ⟨near,p⟩ := grid pos mem
      have a' := lo _ _ (diff_per perX p) sx (near.trans_lt ((half_lt_self (lt_min ap bp)).trans_le (min_le_left ..)))
      have b' := hi _ _ (diff_per p perY) (near.trans_lt ((half_lt_self (lt_min ap bp)).trans_le (min_le_right ..))) sy
      nlinarith only [mul_le_mul a' b' kp.le (kp.trans_le a').le]
    have sum := Finset.sum_le_sum leg
    rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at sum
    have joined := LatticeMeshLower.compose (x n) (y n) (4*n) (4*n) (B.grid n)
    change 2*k^2*(_/(n:ℝ)) ≤ _
    rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sum,mul_le_mul_of_nonneg_left joined (sq_nonneg (n:ℝ))]
  have area : 0 < B.area := mul_pos (sub_pos.mpr B.ab) (sub_pos.mpr B.cd)
  exact lt_of_lt_of_le (by positivity) le
end LatticeInteriorGlue
end

section
namespace LatticeInteriorPositive
open Real Filter LatticeRectangleIntegral LatticeDualKernel LatticeInteriorSequences
open LatticeQuadrantLocalLimit LatticeWordSlacks LatticeInteriorKernel
open scoped Topology
private theorem foothold {A : ℝ} (ap : 0 < A) (room : 32 ≤ lowerConstant 1*A^2)
    {X Y : ℝ × ℝ} (a : A < X.1) (b : A < X.2) (c : A < Y.1) (d : A < Y.2)
    (u : |Y.1-X.1| < 1) (v : |Y.2-X.2| < 1) : 0 < density X Y := by
  let x := sample X
  let y := sample Y
  have hx := sample_converges X
  have hy := sample_converges Y
  have lim := two_wall X Y ⟨ap.trans a,ap.trans b⟩ ⟨ap.trans c,ap.trans d⟩ x y hx hy
  have le : lowerConstant 1/2 ≤ density X Y := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [hx.1,hy.1,hx.2.1.eventually_const_lt a,hx.2.2.eventually_const_lt b,
      hy.2.1.eventually_const_lt c,hy.2.2.eventually_const_lt d,
      (hy.2.1.sub hx.2.1).abs.eventually_lt_const u,(hy.2.2.sub hx.2.2).abs.eventually_lt_const v,eventually_ge_atTop 16]
      with n perX perY a' b' c' d' du dv hn
    have r : 0 < Real.sqrt n := by positivity
    have diff (i j : ℤ) (h : |(i:ℝ)/Real.sqrt n-(j:ℝ)/Real.sqrt n| < 1) :
        |((i-j:ℤ):ℝ)| ≤ 1*Real.sqrt n := by
      rw [←sub_div,abs_div,abs_of_pos r] at h
      push_cast; exact ((div_lt_iff₀ r).mp h).le
    have st := interior (m:=n) (by omega) (show (0:ℝ) ≤ 1 by norm_num) ap
      (by norm_num; exact_mod_cast hn) room (x n) (y n)
      ((lt_div_iff₀ r).mp a').le ((lt_div_iff₀ r).mp b').le ((lt_div_iff₀ r).mp c').le ((lt_div_iff₀ r).mp d').le
      (LatticeInteriorGlue.diff_per perX perY) (diff _ _ du) (diff _ _ dv)
    rw [←forward] at st
    have h := (div_le_iff₀ (by positivity)).mp st
    linarith only [h]
  exact (half_pos (LatticeInteriorKernel.positive 1)).trans_le le

theorem positive_density {X Y : ℝ × ℝ} (px : LatticeInteriorSequences.positive X) (py : LatticeInteriorSequences.positive Y) :
    0 < density X Y := by
  let A := Real.sqrt (32/lowerConstant 1)
  have cp := LatticeInteriorKernel.positive 1
  have ap : 0 < A := by dsimp [A]; positivity
  have room : 32 ≤ lowerConstant 1*A^2 := by dsimp [A]; rw [Real.sq_sqrt (by positivity)]; field_simp <;> norm_num
  let t := Real.sqrt 2
  have tp : 0 < t := by dsimp [t]; positivity
  have tsq : t^2=2 := Real.sq_sqrt (by norm_num)
  have gt : 1 < t := by nlinarith only [tsq,tp]
  have chain (k : ℕ) (P Q : ℝ × ℝ) (a : A < t^k*P.1) (b : A < t^k*P.2)
      (c : A < t^k*Q.1) (d : A < t^k*Q.2) (u : |Q.1-P.1| < t^k) (v : |Q.2-P.2| < t^k) : 0 < density P Q := by
    induction k generalizing P Q with
    | zero =>
      simp only [pow_zero,one_mul] at *
      exact foothold ap room a b c d u v
    | succ k ih =>
      rw [pow_succ] at a b c d u v
      let Z : ℝ × ℝ := (t*(P.1+Q.1)/2,t*(P.2+Q.2)/2)
      have pwr : 0 < t^k*t := by positivity
      have pos (w : ℝ) (h : A < t^k*t*w) : 0 < w := pos_of_mul_pos_right (ap.trans h) pwr.le
      have p1 := pos _ a; have p2 := pos _ b; have q1 := pos _ c; have q2 := pos _ d
      have dz (i j : ℝ) (h : |j-i| < t^k*t) :
          |t*(i+j)/2-t*i| < t^k ∧ |t*j-t*(i+j)/2| < t^k := by
        have g := mul_lt_mul_of_pos_left h (half_pos tp)
        have e : t/2*(t^k*t)=t^k := by calc
          _ = t^k*(t^2/2) := by ring
          _ = _ := by rw [tsq]; ring
        rw [e] at g
        have r : |t/2*(j-i)| < t^k := by rwa [abs_mul,abs_of_pos (half_pos tp)]
        constructor <;> convert r using 2 <;> ring
      have xmid : A < t^k*Z.1 := by dsimp [Z]; linarith only [a,c]
      have ymid : A < t^k*Z.2 := by dsimp [Z]; linarith only [b,d]
      apply LatticeInteriorGlue.midpoint (Z:=Z) ⟨p1,p2⟩ ⟨q1,q2⟩ ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
      · apply ih (dilate t P) Z (by dsimp [dilate]; linarith only [a]) (by dsimp [dilate]; linarith only [b]) xmid ymid (dz _ _ u).1 (dz _ _ v).1
      · apply ih Z (dilate t Q) xmid ymid (by dsimp [dilate]; linarith only [c]) (by dsimp [dilate]; linarith only [d]) (dz _ _ u).2 (dz _ _ v).2
  have pow := tendsto_pow_atTop_atTop_of_one_lt gt
  have high (w : ℝ) (wp : 0 < w) : ∀ᶠ k : ℕ in atTop, A < t^k*w := (pow.atTop_mul_const wp).eventually_gt_atTop _
  obtain ⟨k,h⟩ := (high X.1 px.1 |>.and (high X.2 px.2) |>.and (high Y.1 py.1) |>.and (high Y.2 py.2)
    |>.and (pow.eventually_gt_atTop |Y.1-X.1|) |>.and (pow.eventually_gt_atTop |Y.2-X.2|)).exists
  exact chain k X Y h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
end LatticeInteriorPositive
end

section
namespace LatticeQuadrantContinuity
open Real Filter Set LatticeWordSlacks LatticeDualKernel LatticeUniformGaussian LatticeRectangleIntegral
open LatticeQuadrantLocalLimit LatticeInteriorSequences LatticeInteriorUniform
open scoped Topology
abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)
noncomputable def K (P : Pair) := density P.1 P.2
def interior (P : Pair) := positive P.1 ∧ positive P.2
lemma interior_open : IsOpen {P | interior P} := by
  have x1 : Continuous (fun P : Pair => P.1.1) := continuous_fst.comp continuous_fst
  have x2 : Continuous (fun P : Pair => P.1.2) := continuous_snd.comp continuous_fst
  have y1 : Continuous (fun P : Pair => P.2.1) := continuous_fst.comp continuous_snd
  have y2 : Continuous (fun P : Pair => P.2.2) := continuous_snd.comp continuous_snd
  exact ((isOpen_lt continuous_const x1).inter (isOpen_lt continuous_const x2)).inter
    ((isOpen_lt continuous_const y1).inter (isOpen_lt continuous_const y2))
theorem continuous_at (P : Pair) (inside : interior P) : ContinuousAt K P := by
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  obtain ⟨d,dp,hu⟩ := neighborhood inside.1 inside.2 (show 0 < ε/2 by linarith)
  obtain ⟨e,ee,contained⟩ := Metric.mem_nhds_iff.mp (interior_open.mem_nhds inside)
  refine ⟨min e d,lt_min ee dp,?_⟩
  intro Q close
  have iq : interior Q := contained (lt_of_lt_of_le close (min_le_left ..))
  have distQ := close.trans_le (min_le_right ..)
  rw [Prod.dist_eq,max_lt_iff] at distQ
  have x := sample_converges Q.1
  have y := sample_converges Q.2
  have endp := two_wall Q.1 Q.2 iq.1 iq.2 _ _ x y
  have f := (scaled_converges.mp x.2).dist (tendsto_const_nhds (x:=P.1))
  have g := (scaled_converges.mp y.2).dist (tendsto_const_nhds (x:=P.2))
  have bound : |K Q-K P| ≤ ε/2 := by
    apply le_of_tendsto_of_tendsto ((endp.sub_const (K P)).abs) tendsto_const_nhds
    filter_upwards [hu,x.1,y.1,f.eventually_lt_const distQ.1,g.eventually_lt_const distQ.2] with n hn a b c d'
    exact (hn _ _ (LatticeInteriorGlueAux a b) c d').le
  rw [Real.dist_eq]; linarith only [bound,ep]
where
  LatticeInteriorGlueAux {x z : Point} (a : compatible x) (b : compatible z) : compatible (z-x) := by
    dsimp [compatible] at *; omega

theorem compact_uniform (C : Set Pair) (compact : IsCompact C) (inside : ∀ P ∈ C, interior P)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) → (scaled n x,scaled n y) ∈ C →
      |(n:ℝ)*transition false x y (4*n)-density (scaled n x) (scaled n y)| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ x y : Point, compatible (y-x) ∧ (scaled n x,scaled n y) ∈ C ∧
      ε ≤ |(n:ℝ)*transition false x y (4*n)-density (scaled n x) (scaled n y)| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop bad
  choose x y per loc gap using w
  obtain ⟨P,hP,ψ,hψ,lim⟩ := compact.tendsto_subseq loc
  have pos := inside P hP
  have cx : Tendsto (fun k => scaled (φ (ψ k)) (x (ψ k))) atTop (𝓝 P.1) := continuous_fst.continuousAt.tendsto.comp lim
  have cy : Tendsto (fun k => scaled (φ (ψ k)) (y (ψ k))) atTop (𝓝 P.2) := continuous_snd.continuousAt.tendsto.comp lim
  have l := along (hφ.comp hψ) pos.1 pos.2 _ _ cx cy (Eventually.of_forall (fun k => per (ψ k)))
  have z := l.sub ((continuous_at P pos).tendsto.comp lim)
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp z ε ep).exists
  exact (not_lt_of_ge (gap (ψ k))) (by simpa [Real.dist_eq,Function.comp_def,K] using h)
end LatticeQuadrantContinuity
end

section
namespace LatticeSingleWallSurvival
open Real LatticeTiltBarrier LatticeStripStop
open scoped Classical
def coord (snd : Bool) (x : Site) : ℝ := if snd then x.2 else x.1
noncomputable def poly (R a : ℝ) (t : ℕ) := 2*(a+2)*(R+2-a)+(t:ℝ)*((a+2)/(R+2))
noncomputable def potential (R : ℝ) (snd : Bool) (t : ℕ) (x : Site) :=
  if good x then if coord snd x < R then poly R (coord snd x) t else (t:ℝ)*((coord snd x+2)/(R+2)) else 0

lemma drift (R : ℝ) (snd rev : Bool) (t : ℕ) (x : Site) :
    free rev (fun y => poly R (coord snd y) t) x ≤ poly R (coord snd x) t - 1 := by
  cases snd <;> cases rev <;> simp [coord,free,LatticeTiltBarrier.sign,poly] <;> push_cast <;> ring_nf <;> linarith

theorem estimate {R : ℝ} (r : 0 < R) (snd rev : Bool) (n : ℕ) (x : Site) :
    (n:ℝ)*live good rev n x ≤ potential R snd n x := by
  have qpos (y : Site) (h : good y) : 0 ≤ coord snd y := by cases snd <;> simp [coord] <;> exact_mod_cast (by first | exact h.1 | exact h.2)
  have rr : 0 < R+2 := by linarith
  have pnn (a : ℝ) (t : ℕ) (lo : -2 ≤ a) (hi : a ≤ R+2) : 0 ≤ poly R a t := by
    have a' : 0 ≤ a+2 := by linarith
    have b : 0 ≤ R+2-a := by linarith
    unfold poly; positivity
  have nn (y : Site) (t : ℕ) : 0 ≤ potential R snd t y := by
    by_cases h : good y
    · by_cases a : coord snd y < R
      · simpa [potential,h,a] using pnn _ t (by linarith [qpos y h]) (by linarith)
      · simp only [potential,if_pos h,if_neg a]
        have q := qpos y h; positivity
    · simp [potential,h]
  induction n generalizing x with
  | zero => simpa using nn x 0
  | succ n ih =>
    by_cases g : good x
    · by_cases a : coord snd x < R
      · have q := qpos x g
        have localBound (z : Site) (lo : coord snd x-2 ≤ coord snd z) (hi : coord snd z ≤ coord snd x+2) :
            potential R snd n z ≤ poly R (coord snd z) n := by
          have lp : 0 ≤ coord snd z+2 := by linarith
          have top : 0 ≤ R+2-coord snd z := by linarith
          by_cases gz : good z
          · by_cases bz : coord snd z < R
            · simp [potential,gz,bz]
            · simp only [potential,if_pos gz,if_neg bz,poly]; linarith only [mul_nonneg lp top]
          · simp only [potential,if_neg gz]; exact pnn _ _ (by linarith) (by linarith)
        have f : free rev (potential R snd n) x ≤ free rev (fun y => poly R (coord snd y) n) x := by
          dsimp only [free]
          gcongr <;> apply localBound <;> cases snd <;> cases rev <;> simp [coord,LatticeTiltBarrier.sign] <;> push_cast <;> linarith
        have ind := free_mono rev (f:=fun z => (n:ℝ)*live good rev n z) (g:=potential R snd n) ih x
        rw [free_scale] at ind
        have h := (ind.trans f).trans (drift R snd rev n x)
        have cap := (bounds good rev (n+1) x).2
        rw [live_step,if_pos g] at cap ⊢
        simp only [potential,if_pos g,if_pos a,Nat.cast_succ]
        unfold poly at h ⊢
        have non : 0 ≤ (coord snd x+2)/(R+2) := by positivity
        push_cast
        linarith only [h,cap,non]
      · simp only [potential,if_pos g,if_neg a]
        have z : 1 ≤ (coord snd x+2)/(R+2) := (one_le_div rr).2 (by linarith only [le_of_not_gt a])
        exact mul_le_mul_of_nonneg_left ((bounds good rev (n+1) x).2.trans z) (by positivity)
    · simp [potential,live_step,g]

theorem boundary {n : ℕ} (hn : 0 < n) (snd rev : Bool) (x : Site) (gx : good x) :
    Real.sqrt n*live good rev n x ≤ 7*(coord snd x+2) := by
  let R := Real.sqrt n
  have r : 0 < R := by dsimp [R]; positivity
  have big : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have sq : R^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have q : 0 ≤ coord snd x := by cases snd <;> simp [coord] <;> exact_mod_cast (by first | exact gx.1 | exact gx.2)
  have c := estimate r snd rev n x
  change R*live good rev n x ≤ _
  by_cases h : coord snd x < R
  · simp only [potential,if_pos gx,if_pos h,poly] at c
    have eq : (n:ℝ)*((coord snd x+2)/(R+2))=((n:ℝ)/(R+2))*(coord snd x+2) := by ring
    have k : (n:ℝ)/(R+2) ≤ R := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [sq,r])
    rw [eq] at c
    apply le_of_mul_le_mul_left (a:=R) _ r
    rw [←sq] at c k
    nlinarith only [c,mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ coord snd x+2),mul_le_mul_of_nonneg_right big (by linarith : 0 ≤ coord snd x+2),sq_nonneg (coord snd x),q]
  · have le := mul_le_mul_of_nonneg_left (bounds good rev n x).2 r.le
    linarith
end LatticeSingleWallSurvival
end

section
namespace LatticeBoundaryKernel
open Real Filter LatticeWordSlacks LatticeWordSurvival LatticeWordExpectation LatticeDualKernel
open LatticeStripStop LatticeSingleWallSurvival
open scoped Topology Classical

theorem prefix_upper (r : Bool) (x y : Point) (a b : ℕ) {C : ℝ}
    (bound : ∀ z, transition r z y b ≤ C) :
    transition r x y (a+b) ≤ C*live LatticeTiltBarrier.good r a x := by
  rw [LatticeKernelEndpointGradient.split,←sum_live,←scale]
  apply mono
  intro u _
  by_cases h : admits r x u <;> simp [h,bound]

theorem split_bound {n : ℕ} (hn : 6 ≤ n) (x y : Point) :
    (n:ℝ)*transition false x y (4*n) ≤
      3*live LatticeTiltBarrier.good false (4*(n/3)) x*live LatticeTiltBarrier.good true (4*(n/3)) y := by
  let j := n/3
  let m := n-2*j
  have eq : j+(j+m)=n := by dsimp [m,j]; omega
  have le : n ≤ 3*m := by dsimp [m,j]; omega
  have mp : 0 < m := by omega
  let C := 1/(m:ℝ)
  have cap (a b : Point) : transition true a b (4*m) ≤ C := by
    apply (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    linarith only [(LatticeKernelEndpointGradient.bounds true m a b).2]
  have inner (z : Point) : transition false z y (4*j+4*m) ≤ C*live LatticeTiltBarrier.good true (4*j) y := by
    rw [←dual]; apply prefix_upper; intro a; exact cap _ _
  have main := prefix_upper false x y (4*j) (4*j+4*m) inner
  rw [show 4*j+(4*j+4*m)=4*n by rw [←eq]; ring] at main
  have ratio : (n:ℝ)*C ≤ 3 := by
    dsimp [C]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; exact_mod_cast le
  have a := (bounds LatticeTiltBarrier.good false (4*j) x).1
  have b := (bounds LatticeTiltBarrier.good true (4*j) y).1
  have result := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg n (α:=ℝ))
  change _ ≤ 3*live LatticeTiltBarrier.good false (4*j) x*live LatticeTiltBarrier.good true (4*j) y
  linarith only [result,mul_le_mul_of_nonneg_right ratio (mul_nonneg a b)]

theorem one_side {n : ℕ} (hn : 6 ≤ n) (x y : Point) (r snd : Bool) (gx : LatticeTiltBarrier.good x) :
    (n:ℝ)*transition r x y (4*n) ≤ 42*((coord snd x+2)/Real.sqrt n) := by
  have p : 0 < 4*(n/3) := by omega
  have h := boundary p snd r x gx
  have size : Real.sqrt n ≤ 2*Real.sqrt (4*(n/3):ℕ) := by
    rw [←Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),←Real.sqrt_mul (sq_nonneg (2:ℝ))]
    apply Real.sqrt_le_sqrt
    norm_num; exact_mod_cast (show n ≤ 4*(4*(n/3)) by omega)
  have live_n := (bounds LatticeTiltBarrier.good r (4*(n/3)) x).1
  have ab : (n:ℝ)*transition r x y (4*n) ≤ 3*live LatticeTiltBarrier.good r (4*(n/3)) x := by
    cases r
    · have b := (bounds LatticeTiltBarrier.good true (4*(n/3)) y).2
      linarith only [split_bound hn x y,mul_le_mul_of_nonneg_left b live_n]
    · rw [dual]
      have a := (bounds LatticeTiltBarrier.good false (4*(n/3)) y).2
      linarith only [split_bound hn y x,mul_le_mul_of_nonneg_right a live_n]
  rw [←mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right ab (Real.sqrt_nonneg n),mul_le_mul_of_nonneg_right size live_n,h]

theorem product {n : ℕ} (hn : 6 ≤ n) (x y : Point) (a b : Bool)
    (gx : LatticeTiltBarrier.good x) (gy : LatticeTiltBarrier.good y) :
    (n:ℝ)^2*transition false x y (4*n) ≤ 588*(coord a x+2)*(coord b y+2) := by
  have p : 0 < 4*(n/3) := by omega
  let t := 4*(n/3)
  have l := boundary p a false x gx
  have r := boundary p b true y gy
  have left := bounds LatticeTiltBarrier.good false t x
  have right := bounds LatticeTiltBarrier.good true t y
  have C : 0 ≤ 7*(coord a x+2) := le_trans (mul_nonneg (Real.sqrt_nonneg t) left.1) l
  have prod := mul_le_mul l r (mul_nonneg (Real.sqrt_nonneg t) right.1) C
  have sq := Real.mul_self_sqrt (Nat.cast_nonneg t (α:=ℝ))
  have w : (Real.sqrt t*live LatticeTiltBarrier.good false t x)*(Real.sqrt t*live LatticeTiltBarrier.good true t y)=
      (t:ℝ)*(live LatticeTiltBarrier.good false t x*live LatticeTiltBarrier.good true t y) := by
    conv_rhs => rw [←sq]
    ring
  change (Real.sqrt t*live LatticeTiltBarrier.good false t x)*(Real.sqrt t*live LatticeTiltBarrier.good true t y) ≤ _ at prod
  rw [w] at prod
  have scale : (n:ℝ) ≤ 4*(t:ℝ) := by exact_mod_cast (show n ≤ 4*t by dsimp [t]; omega)
  have m := mul_le_mul_of_nonneg_left (split_bound hn x y) (Nat.cast_nonneg n (α:=ℝ))
  change _ ≤ (n:ℝ)*(3*live LatticeTiltBarrier.good false t x*live LatticeTiltBarrier.good true t y) at m
  linarith only [m,prod,mul_le_mul_of_nonneg_right scale (mul_nonneg left.1 right.1)]
end LatticeBoundaryKernel
end

section
namespace LatticeQuadrantClosure
open Real Filter LatticeWordSlacks LatticeDualKernel LatticeRectangleIntegral LatticeInteriorSequences
open LatticeQuadrantLocalLimit LatticeQuadrantCompatible LatticeSingleWallSurvival
open scoped Topology Classical

lemma outside (r : Bool) (x y : Point) (n : ℕ) (bad : ¬LatticeTiltBarrier.good x) :
    transition r x y n=0 := by
  have nil : shift []=0 := by decide
  have fail (w : Word) : ¬LatticeWordSurvival.admits r x w := by
    intro a
    have h := a 0 (Nat.zero_le _)
    cases r <;> exact bad (by simpa [LatticeWordSurvival.walkEnd,nil] using h)
  simp [transition,fail,LatticeWallExit.constant]

def pick (b : Bool) (X : ℝ × ℝ) := if b then X.2 else X.1
theorem wall_limit {X : ℝ × ℝ} (x y : ℕ → Point) (cx : scales x X) (r snd : Bool) (low : pick snd X ≤ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition r (x n) (y n) (4*n)) atTop (𝓝 0) := by
  have sc : Tendsto (fun n : ℕ => coord snd (x n)/Real.sqrt n) atTop (𝓝 (pick snd X)) := by
    cases snd <;> first | exact cx.1 | exact cx.2
  have e : Tendsto (fun n : ℕ => 2/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop LatticeRectangleAxis.root_grows
  have top := ((sc.max (tendsto_const_nhds (x:=(0:ℝ)))).add e).const_mul 42
  simp only [max_eq_right low,zero_add,mul_zero] at top
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (Nat.cast_nonneg n) (LatticeKernelEndpointGradient.bounds r n (x n) (y n)).1)) _ top
  filter_upwards [eventually_ge_atTop 6] with n hn
  by_cases g : LatticeTiltBarrier.good (x n)
  · have h := LatticeBoundaryKernel.one_side hn (x n) (y n) r snd g
    rw [add_div] at h
    apply h.trans
    gcongr
    apply le_max_left
  · rw [outside _ _ _ _ g,mul_zero]
    have nn := le_max_right (coord snd (x n)/Real.sqrt n) 0
    positivity

theorem all_endpoints (X Y : ℝ × ℝ) (x y : ℕ → Point) (cx : scales x X) (cy : scales y Y)
    (per : ∀ᶠ n in atTop, compatible (y n-x n)) :
    Tendsto (fun n : ℕ => (n:ℝ)*transition false (x n) (y n) (4*n)) atTop (𝓝 (density X Y)) := by
  by_cases p : positive X ∧ positive Y
  · exact local_limit p.1 p.2 _ _ cx cy per
  · rw [density,dif_neg p]
    by_cases bad : positive X
    · have ny : ¬ positive Y := fun h => p ⟨bad,h⟩
      have one : ∃ b, pick b Y ≤ 0 := by
        by_cases h : 0 < Y.1
        · exact ⟨true,le_of_not_gt (fun z => ny ⟨h,z⟩)⟩
        · exact ⟨false,le_of_not_gt h⟩
      obtain ⟨b,hb⟩ := one
      simpa only [dual] using wall_limit y x cy true b hb
    · by_cases u : 0 < X.1
      · exact wall_limit x y cx false true (le_of_not_gt (fun z => bad ⟨u,z⟩))
      · exact wall_limit x y cx false false (le_of_not_gt u)

theorem positive_iff (X Y : ℝ × ℝ) : 0 < density X Y ↔ positive X ∧ positive Y := by
  constructor
  · contrapose!; intro h
    rw [density,dif_neg (by tauto)]
  · rintro ⟨x,y⟩; exact LatticeInteriorPositive.positive_density x y
end LatticeQuadrantClosure
end

section
namespace LatticeQuadrantRegularity
open Real Filter Set LatticeWordSlacks LatticeDualKernel LatticeUniformGaussian LatticeRectangleIntegral
open LatticeQuadrantLocalLimit LatticeInteriorSequences LatticeInteriorUniform LatticeQuadrantClosure LatticeQuadrantContinuity
open scoped Topology
theorem envelope (X Y : ℝ × ℝ) : 0 ≤ density X Y ∧ density X Y ≤ LatticeFreeLocalLimit.density (Y.1-X.1) (Y.2-X.2) := by
  have x := sample_converges X; have y := sample_converges Y
  have per := x.1.and y.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2)
  have limit := all_endpoints X Y _ _ x.2 y.2 per
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds limit (Eventually.of_forall (fun n => mul_nonneg (Nat.cast_nonneg n) (LatticeKernelEndpointGradient.bounds false n _ _).1)),
    le_of_tendsto_of_tendsto limit (LatticeGaussianSkeleton.displacement x y) (Eventually.of_forall (fun n =>
      mul_le_mul_of_nonneg_left (LatticeGaussianInterior.dominated n _ _) (Nat.cast_nonneg n)))⟩

theorem continuous_density : Continuous K := by
  apply continuous_iff_continuousAt.mpr
  intro P
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  obtain ⟨d,dp,hu⟩ := neighborhood_of_limit (all_endpoints P.1 P.2) (show 0 < ε/2 by linarith)
  refine ⟨d,dp,?_⟩
  intro Q close
  rw [Prod.dist_eq,max_lt_iff] at close
  have x := sample_converges Q.1
  have y := sample_converges Q.2
  have per := x.1.and y.1 |>.mono (fun _ h => LatticeInteriorGlue.diff_per h.1 h.2)
  have endp := all_endpoints Q.1 Q.2 _ _ x.2 y.2 per
  have f := (scaled_converges.mp x.2).dist (tendsto_const_nhds (x:=P.1))
  have g := (scaled_converges.mp y.2).dist (tendsto_const_nhds (x:=P.2))
  have bound : |K Q-K P| ≤ ε/2 := by
    apply le_of_tendsto_of_tendsto ((endp.sub_const (K P)).abs) tendsto_const_nhds
    filter_upwards [hu,per,f.eventually_lt_const close.1,g.eventually_lt_const close.2] with n hn a c d'
    exact (hn _ _ a c d').le
  rw [Real.dist_eq]; linarith only [bound,ep]

theorem uniform (C : Set Pair) (compact : IsCompact C) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Point, compatible (y-x) → (scaled n x,scaled n y) ∈ C →
      |(n:ℝ)*transition false x y (4*n)-density (scaled n x) (scaled n y)| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ x y : Point, compatible (y-x) ∧ (scaled n x,scaled n y) ∈ C ∧
      ε ≤ |(n:ℝ)*transition false x y (4*n)-density (scaled n x) (scaled n y)| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop bad
  choose x y per loc gap using w
  obtain ⟨P,_,ψ,hψ,lim⟩ := compact.tendsto_subseq loc
  have cx : Tendsto (fun k => scaled (φ (ψ k)) (x (ψ k))) atTop (𝓝 P.1) := continuous_fst.continuousAt.tendsto.comp lim
  have cy : Tendsto (fun k => scaled (φ (ψ k)) (y (ψ k))) atTop (𝓝 P.2) := continuous_snd.continuousAt.tendsto.comp lim
  have l := along_of_limit (hφ.comp hψ) (all_endpoints P.1 P.2) _ _ cx cy (Eventually.of_forall (fun k => per (ψ k)))
  have z := l.sub (continuous_density.continuousAt.tendsto.comp lim)
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp z ε ep).exists
  exact (not_lt_of_ge (gap (ψ k))) (by simpa [Real.dist_eq,Function.comp_def,K] using h)
end LatticeQuadrantRegularity
end

section
namespace LatticeMeshReversal
open Real Filter LatticeWordSlacks LatticeFreeLocalLower LatticeRectangleIntegral LatticeGaussianSkeleton
open LatticeUniformGaussian LatticeInteriorSequences
open scoped Topology
noncomputable def reverseKernel (n : ℕ) (B : Box) : ℕ → Point → Point → ℝ
  | 0,x,y => atom (4*n) (x-y)
  | q+1,x,y => ∑ z ∈ B.grid n, atom (4*n) (x-z)*reverseKernel n B q z y
lemma tail (n q : ℕ) (B : Box) (x y : Point) :
    kernel n (List.replicate (q+1) B) x y =
      ∑ z ∈ B.grid n, kernel n (List.replicate q B) x z * atom (4*n) (y-z) := by
  induction q generalizing x y with
  | zero => simp [kernel]
  | succ q ih =>
    rw [List.replicate_succ,kernel]
    conv_lhs => simp only [ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [List.replicate_succ,kernel,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w _; ring
lemma reverse_eq (n q : ℕ) (B : Box) (x y : Point) :
    reverseKernel n B q x y=kernel n (List.replicate q B) y x := by
  induction q generalizing x y with
  | zero => rfl
  | succ q ih =>
    rw [reverseKernel,tail]
    simp_rw [ih]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem stability (n q : ℕ) (B : Box) (x y : Point) (S : Set Point)
    (hx : x ∈ S) (hy : y ∈ S) (grid : ∀ z ∈ B.grid n, z ∈ S) {δ : ℝ} (nnδ : 0 ≤ δ)
    (leg : ∀ a ∈ S, ∀ b ∈ S, |(n:ℝ)*(atom (4*n) (b-a)-atom (4*n) (a-b))| ≤ δ) :
    |(n:ℝ)*(kernel n (List.replicate q B) x y-reverseKernel n B q x y)| ≤ (q+1:ℕ)*δ := by
  induction q generalizing x with
  | zero => simpa [kernel,reverseKernel] using leg x hx y hy
  | succ q ih =>
    let g (z : Point) := kernel n (List.replicate q B) z y
    let h (z : Point) := reverseKernel n B q z y
    let c := ((q+1:ℕ):ℝ)*δ
    have cp : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) nnδ
    have cost (z : Point) (hz : z ∈ B.grid n) :
        |(n:ℝ)*(atom (4*n) (z-x)*g z-atom (4*n) (x-z)*h z)| ≤ δ*g z+atom (4*n) (x-z)*c := by
      rw [show (n:ℝ)*(atom (4*n) (z-x)*g z-atom (4*n) (x-z)*h z) =
          ((n:ℝ)*(atom (4*n) (z-x)-atom (4*n) (x-z)))*g z+atom (4*n) (x-z)*((n:ℝ)*(g z-h z)) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul _ (g z),abs_of_nonneg (show 0 ≤ g z from nn ..),abs_mul (atom (4*n) (x-z)),abs_of_nonneg (atom_nn ..)]
      exact add_le_add (mul_le_mul_of_nonneg_right (leg x hx z (grid z hz)) (nn ..))
        (mul_le_mul_of_nonneg_left (ih z (grid z hz)) (atom_nn ..))
    rw [List.replicate_succ,kernel,reverseKernel,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum cost).trans
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    have a := mul_le_mul_of_nonneg_left (LatticeSkeletonWallError.column n (List.replicate q B) y (B.grid n)) nnδ
    have b := mul_le_mul_of_nonneg_right (LatticeSkeletonWallError.atom_column (4*n) x (B.grid n)) cp
    dsimp only [g,c] at *
    push_cast at *
    linarith only [a,b]

lemma even (u v : ℝ) : LatticeFreeLocalLimit.density (-u) (-v)=LatticeFreeLocalLimit.density u v := by
  unfold LatticeFreeLocalLimit.density; ring_nf

theorem symmetric_leg {R : ℝ} (R0 : 0 ≤ R) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Point, compatible z → |(scaled n z).1| ≤ R → |(scaled n z).2| ≤ R →
      |(n:ℝ)*(atom (4*n) z-atom (4*n) (-z))| ≤ δ := by
  filter_upwards [compact_box R (δ/2) (by linarith)] with n h
  intro z p a b
  have neg : scaled n (-z)= -(scaled n z) := by ext <;> simp [scaled,neg_div]
  have per : compatible (-z) := by dsimp [compatible] at *; omega
  have direct := h z p ⟨abs_le.mp a,abs_le.mp b⟩
  have other := h (-z) per (by rw [neg]; exact ⟨abs_le.mp (by simpa using a),abs_le.mp (by simpa using b)⟩)
  rw [neg] at other
  simp only [Prod.fst_neg,Prod.snd_neg,even] at other
  rw [abs_le]; constructor <;> linarith only [(abs_lt.mp direct).1,(abs_lt.mp direct).2,(abs_lt.mp other).1,(abs_lt.mp other).2]
end LatticeMeshReversal
end

section
namespace LatticeQuadrantSymmetry
open Real Filter LatticeWordSlacks LatticeRectangleIntegral LatticeInteriorSequences LatticeMeshReversal
open LatticeGaussianSkeleton LatticeUniformGaussian LatticeQuadrantLocalLimit LatticeInteriorApprox
open scoped Topology
theorem gaussian_symmetric (q : ℕ) {M : ℝ} (mp : 0 < M) (X Y : ℝ × ℝ) :
    gaussianKernel (List.replicate q (LatticeMeshUpper.box M mp)) X Y =
      gaussianKernel (List.replicate q (LatticeMeshUpper.box M mp)) Y X := by
  let B := LatticeMeshUpper.box M mp
  let bs := List.replicate q B
  let R := 1+max (max |X.1| |X.2|) (max (max |Y.1| |Y.2|) M)
  have r1 : max |X.1| |X.2| < R := by dsimp [R]; linarith only [le_max_left (max |X.1| |X.2|) (max (max |Y.1| |Y.2|) M)]
  have r2 : max (max |Y.1| |Y.2|) M < R := by dsimp [R]; linarith only [le_max_right (max |X.1| |X.2|) (max (max |Y.1| |Y.2|) M)]
  have r0 : 0 ≤ R := (mp.trans ((le_max_right ..).trans_lt r2)).le
  let x := sample X
  let y := sample Y
  have cx := sample_converges X
  have cy := sample_converges Y
  let S (n : ℕ) := {z : Point | compatible z ∧ |(scaled n z).1| ≤ R ∧ |(scaled n z).2| ≤ R}
  have member (Z : ℝ × ℝ) (hz : max |Z.1| |Z.2| < R) : ∀ᶠ n in atTop,sample Z n ∈ S n := by
    have c := sample_converges Z
    filter_upwards [c.1,c.2.1.abs.eventually_lt_const ((le_max_left ..).trans_lt hz),
      c.2.2.abs.eventually_lt_const ((le_max_right ..).trans_lt hz)] with n p a b
    exact ⟨p,a.le,b.le⟩
  have diff : Tendsto (fun n : ℕ => (n:ℝ)*(kernel n bs (x n) (y n)-kernel n bs (y n) (x n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let δ := ε/(2*((q:ℝ)+1))
    have dp : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [member X r1,member Y ((le_max_left ..).trans_lt r2),symmetric_leg (R:=2*R) (by positivity) dp,eventually_ge_atTop 1] with n a b h hn
    have grid (z : Point) (hz : z ∈ B.grid n) : z ∈ S n := by
      obtain ⟨⟨c,d⟩,p⟩ := (LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z).mp hz
      have mm : M ≤ R := ((le_max_right ..).trans_lt r2).le
      change (z.1:ℝ)/Real.sqrt n ∈ Set.Ico 0 M at c
      change (z.2:ℝ)/Real.sqrt n ∈ Set.Ico 0 M at d
      exact ⟨p,by rw [abs_of_nonneg (show 0 ≤ (scaled n z).1 from c.1)]; exact c.2.le.trans mm,
        by rw [abs_of_nonneg (show 0 ≤ (scaled n z).2 from d.1)]; exact d.2.le.trans mm⟩
    have leg (z : Point) (hz : z ∈ S n) (w : Point) (hw : w ∈ S n) :
        |(n:ℝ)*(LatticeFreeLocalLower.atom (4*n) (w-z)-LatticeFreeLocalLower.atom (4*n) (z-w))| ≤ δ := by
      rw [show z-w= -(w-z) by abel]
      apply h _ (LatticeInteriorGlue.diff_per hz.1 hw.1)
      all_goals
        obtain ⟨_,u,v⟩ := hz
        obtain ⟨_,s,t⟩ := hw
        simp only [scaled,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,sub_div] at *
        rw [abs_le]; constructor <;> linarith only [(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp s).1,(abs_le.mp s).2,(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp v).1,(abs_le.mp v).2]
    have v := stability n q B (x n) (y n) (S n) a b grid dp.le leg
    rw [reverse_eq] at v
    rw [Real.dist_eq,sub_zero]
    apply lt_of_le_of_lt v
    dsimp [δ]; push_cast; field_simp; nlinarith only [ep,mul_pos ep (show (0:ℝ)<(q:ℝ)+1 by positivity)]
  have l := (finite_mesh bs x y X Y cx cy).sub (finite_mesh bs y x Y X cy cx)
  have eq := tendsto_nhds_unique (by simpa only [mul_sub] using diff) l
  linarith
theorem symmetric (X Y : ℝ × ℝ) : density X Y=density Y X := by
  by_cases h : positive X ∧ positive Y
  · have f : ∀ p : ℕ, approx p X Y=approx p Y X := by
      intro p; unfold approx; split
      · unfold LatticeMeshScales.squares
        rw [gaussian_symmetric]
      · rfl
    have a := (approximants X Y h.1 h.2).choose_spec
    have b := (approximants Y X h.2 h.1).choose_spec
    simp only [density,dif_pos h,dif_pos (And.intro h.2 h.1)]
    exact tendsto_nhds_unique (a.congr f) b
  · simp [density,h,show ¬(positive Y ∧ positive X) from fun g => h ⟨g.2,g.1⟩]
end LatticeQuadrantSymmetry
end

#print axioms LatticeInteriorPositive.positive_density

#print axioms LatticeSingleWallSurvival.boundary

#print axioms LatticeBoundaryKernel.product

#print axioms LatticeQuadrantClosure.all_endpoints

#print axioms LatticeQuadrantClosure.positive_iff

#print axioms LatticeQuadrantRegularity.continuous_density

#print axioms LatticeQuadrantRegularity.uniform

#print axioms LatticeQuadrantSymmetry.symmetric
