import A361190CriticalKernel

import A361190TemporalRatios

section
namespace LatticePolarReconstruction
open Real Filter LatticeWalkGreen LatticeHarmonicProfile LatticeBothMovingProfiles
open LatticeNormalizedKernel (lattice)
open LatticeUniformGaussian (scaled)
open scoped Topology
noncomputable def stats (r : Bool) (n : ℕ) (x : Site) : ℝ × ℝ :=
  (Complex.normSq (coord r x)/(4*n:ℕ), (coord r x).arg*order)
noncomputable def first (s a : ℝ) := 4*sqrt s*sin (a/order)/sqrt 2
noncomputable def position (P : ℝ × ℝ) : ℝ × ℝ :=
  (first P.1 P.2,4*sqrt P.1*cos (P.2/order)-first P.1 P.2)
theorem continuous_position : Continuous position := by unfold position first; fun_prop

theorem exact_coords (r : Bool) (n : ℕ) (np : 0 < n) (x : Site) :
    position (stats r n x)=((((x.1:ℝ)+1)/sqrt n),height r x.2/sqrt n) := by
  let z := coord r x
  have sr : sqrt ((4*n:ℕ):ℝ)=2*sqrt n := by push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have s : sqrt ((stats r n x).1)=‖z‖/(2*sqrt n) := by
    change sqrt (Complex.normSq z/_)=_; rw [Real.sqrt_div (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),sr]
  have a : (stats r n x).2/order=z.arg := by change z.arg*order/order=_; field_simp [order_pos.ne']
  have i := Complex.norm_mul_sin_arg z
  have j := Complex.norm_mul_cos_arg z
  change ‖z‖*sin z.arg=sqrt 2*((x.1:ℝ)+1)/2 at i
  change ‖z‖*cos z.arg=(((x.1:ℝ)+1)+height r x.2)/2 at j
  have np' : sqrt (n:ℝ) ≠ 0 := by positivity
  have tw : sqrt (2:ℝ) ≠ 0 := by positivity
  unfold position first; rw [s,a]; ext
  · field_simp; linarith only [i]
  · field_simp; linear_combination 4*sqrt 2*j - 4*i

theorem interior {P : ℝ × ℝ} (sp : 0 < P.1) (ap : 0 < P.2) (ahi : P.2 < π) :
    LatticeInteriorSequences.positive (position P) := by
  let t := P.2/order
  have t0 : 0 < t := div_pos ap order_pos
  have tθ : t < theta := (div_lt_iff₀ order_pos).2 (by linarith only [ahi,order_angle])
  have hθ : theta < π/2 := Real.arctan_lt_pi_div_two _
  have si := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have co := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
  have mt := Real.strictMonoOn_tan (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
    (show theta ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [theta_pos,Real.pi_pos],hθ⟩) tθ
  rw [theta,Real.tan_arctan,Real.tan_eq_sin_div_cos,div_lt_iff₀ co] at mt
  change 0 < 4*sqrt P.1*sin t/sqrt 2 ∧ 0 < 4*sqrt P.1*cos t-4*sqrt P.1*sin t/sqrt 2
  constructor
  · positivity
  · apply sub_pos.mpr; apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [mul_lt_mul_of_pos_left mt (show 0 < 4*sqrt P.1 by positivity)]

theorem scales {φ : ℕ → ℕ} (inc : StrictMono φ) (r : Bool) (x : ℕ → Site) {P : ℝ × ℝ}
    (h : Tendsto (fun k => stats r (φ k) (x k)) atTop (𝓝 P)) :
    Tendsto (fun k => scaled (φ k) (lattice (x k))) atTop (𝓝 (position P)) := by
  have c := (continuous_position.tendsto P).comp h
  let s (k : ℕ) := sqrt (φ k)
  have grow : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop)
  have one : Tendsto (fun k => 1/s k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have two : Tendsto (fun k => 2/s k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have z : Tendsto (fun k => (height r (x k).2-((x k).2:ℝ))/s k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' one two <;> filter_upwards [grow.eventually_gt_atTop 0] with k kp
    · apply div_le_div_of_nonneg_right _ kp.le; linarith [(height_bounds r (x k).2).1]
    · apply div_le_div_of_nonneg_right _ kp.le; linarith [(height_bounds r (x k).2).2]
  have f := ((continuous_fst.tendsto (position P)).comp c).sub one
  have g := ((continuous_snd.tendsto (position P)).comp c).sub z
  simp only [sub_zero] at f g
  apply (f.prodMk_nhds g).congr'
  filter_upwards [inc.tendsto_atTop.eventually_gt_atTop 0] with k kp
  simp only [Function.comp_def,exact_coords r _ kp,scaled,LatticeNormalizedKernel.lattice,s,Int.cast_natCast,add_div,sub_div]
  ext <;> dsimp <;> ring
end LatticePolarReconstruction
end

section
namespace LatticePolarKernel
open Real Filter Set LatticeWalkGreen LatticePolarReconstruction LatticeNormalizedKernel
open LatticeCanonicalHarmonics (normalized)
open LatticeRectangleIntegral (compatible)
open LatticeCompactKernel (Pair)
open scoped Topology
def inside (P : ℝ × ℝ) := 0 < P.1 ∧ 0 < P.2 ∧ P.2 < π
noncomputable def value (P : Pair) := limit (position P.1) (position P.2)
lemma cont {P : Pair} (u : inside P.1) (v : inside P.2) : ContinuousAt value P := by
  have c : Continuous (fun p : Pair => (position p.1,position p.2)) := (continuous_position.comp continuous_fst).prodMk (continuous_position.comp continuous_snd)
  have t := (continuous_limit (interior u.1 u.2.1 u.2.2) (interior v.1 v.2.1 v.2.2)).tendsto.comp (c.tendsto P)
  exact t
lemma pos {P : Pair} (u : inside P.1) (v : inside P.2) : 0 < value P := by
  have a := interior u.1 u.2.1 u.2.2
  have b := interior v.1 v.2.1 v.2.2
  exact div_pos (LatticeInteriorPositive.positive_density a b) (mul_pos (LatticeHarmonicProfile.positive_inside a.1 a.2) (LatticeHarmonicProfile.positive_inside b.1 b.2))

theorem uniform {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    (C : Set Pair) (hc : IsCompact C) (dom : ∀ P ∈ C,inside P.1 ∧ inside P.2) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Site, compatible (lattice y-lattice x) → (stats false n x,stats true n y) ∈ C →
      |kernel F G n x y-value (stats false n x,stats true n y)| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ x y : Site, compatible (lattice y-lattice x) ∧
      (stats false n x,stats true n y) ∈ C ∧ ε ≤ |kernel F G n x y-value (stats false n x,stats true n y)| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop bad
  choose x y per loc gap using w
  obtain ⟨P,hP,ψ,hψ,cv⟩ := hc.tendsto_subseq loc
  have cx := (continuous_fst.tendsto P).comp cv
  have cy := (continuous_snd.tendsto P).comp cv
  obtain ⟨a,b⟩ := dom P hP
  have h := along hf hg (interior a.1 a.2.1 a.2.2) (interior b.1 b.2.1 b.2.2) (hφ.comp hψ)
    (fun k => x (ψ k)) (fun k => y (ψ k)) (scales (hφ.comp hψ) false _ cx) (scales (hφ.comp hψ) true _ cy) (Eventually.of_forall (fun k => per (ψ k)))
  have z := h.sub ((cont a b).tendsto.comp cv)
  obtain ⟨k,small⟩ := (Metric.tendsto_nhds.mp z ε ep).exists
  exact (not_lt_of_ge (gap (ψ k))) (by simpa only [value,Real.dist_eq,sub_self,sub_zero,Function.comp_def] using small)
end LatticePolarKernel
end

section
namespace LatticePairedExpectation
open Filter MeasureTheory LatticeWalkGreen LatticeWordKernel LatticeWordExpectation LatticeWordSurvival
open LatticeHarmonicJoin (natSite)
open LatticeNormalizedKernel (lattice)
open LatticeRectangleIntegral (compatible)
open LatticePolarReconstruction (stats)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology BoundedContinuousFunction Classical
abbrev Field := LatticeWalkGreen.Field
abbrev Test := Site → Site → ℝ
noncomputable def E (F G : Field) (n : ℕ) (f : Test) := LatticeHarmonicJoin.expect F G n (0,0) (0,0) f
lemma add (F G : Field) (n : ℕ) (f g : Test) :
    E F G n (fun u v => f u v+g u v)=E F G n f+E F G n g := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.additive,LatticeAngularWeightedLaw.additive]
lemma scale (F G : Field) (n : ℕ) (c : ℝ) (f : Test) : E F G n (fun u v => c*f u v)=c*E F G n f := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.scale,LatticeAngularWeightedLaw.scale]
lemma unit {F G : Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (n : ℕ) : E F G n (fun _ _ => 1)=1 := by
  unfold E LatticeHarmonicJoin.expect; simp_rw [LatticeReverseAngularWeightedLaw.unit gp hg.1,LatticeAngularWeightedLaw.unit fp hf.1]
lemma separable (F G : Field) (n : ℕ) (f g : Site → ℝ) :
    E F G n (fun u v => f u*g v)=LatticeAngularWeightedLaw.expect F (0,0) (4*n) f*
      LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g := by
  unfold E LatticeHarmonicJoin.expect
  simp_rw [LatticeReverseAngularWeightedLaw.scale]
  rw [show (fun u => f u*LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g)=
    (fun u => LatticeReverseAngularWeightedLaw.expect G (0,0) (4*n) g*f u) by funext u; ring,
    LatticeAngularWeightedLaw.scale,mul_comm]

noncomputable def side (r : Bool) (H : Field) (n : ℕ) (f : Site → ℝ) :=
  if r then LatticeReverseAngularWeightedLaw.expect H (0,0) (4*n) f else LatticeAngularWeightedLaw.expect H (0,0) (4*n) f
lemma side_mono (r : Bool) {H : Field} (hp : ∀ y,0 < H y) (n : ℕ) {f g : Site → ℝ}
    (le : ∀ u, compatible (lattice u) → f u ≤ g u) : side r H n f ≤ side r H n g := by
  let A (v : Site → ℝ) (z : LatticeWordSlacks.Point) := H (natSite z)*v (natSite z)
  have repr (v) : side r H n v=evolve r (4*n) (A v) 0/H (0,0) := by
    change _=evolve r (4*n) (A v) (lattice (0,0))/_
    rw [LatticeHarmonicJoin.at_site]; cases r <;> simp [side,LatticeReverseAngularWeightedLaw.expect,LatticeAngularWeightedLaw.expect,A,natSite,lattice]
  rw [repr,repr]; apply div_le_div_of_nonneg_right _ (hp _).le
  unfold evolve; apply LatticeWordExpectation.mono; intro w hw
  by_cases e : admits r 0 w
  · rw [if_pos e,if_pos e]
    have z := LatticeHarmonicJoin.end_good e
    have p := LatticeEntranceTransfer.residue r n w hw
    let v := walkEnd r 0 w
    have id : lattice (natSite v)=v := by
      apply Prod.ext <;> dsimp [lattice,natSite]; exacts [Int.toNat_of_nonneg z.1,Int.toNat_of_nonneg z.2]
    exact mul_le_mul_of_nonneg_left (le _ (id ▸ p)) (hp _).le
  · simp [e]
lemma monotone {F G : Field} (fp : ∀ x,0 < F x) (gp : ∀ x,0 < G x) (n : ℕ) {f g : Test}
    (le : ∀ u v, compatible (lattice u) → compatible (lattice v) → f u v ≤ g u v) : E F G n f ≤ E F G n g := by
  apply side_mono false fp n; intro u hu
  exact side_mono true gp n (fun v hv => le u v hu hv)

noncomputable def observation (f g : ℝ →ᵇ ℝ) (r : Bool) (n : ℕ) (u : Site) :=
  g (stats r n u).2*f (stats r n u).1
noncomputable def average (f g : ℝ →ᵇ ℝ) := (∫ a,g a ∂LatticeAngularDensity.law)*(∫ s,f s ∂LatticeRadialSupport.target)
theorem product_limit {F G : Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (f g h k : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => E F G n (fun u v => observation f g false n u*observation h k true n v)) atTop
      (𝓝 (average f g*average h k)) := by
  have times : Tendsto (fun n : ℕ => 4*n) atTop atTop := by
    apply tendsto_atTop.mpr; intro b; filter_upwards [eventually_ge_atTop b] with n hn; omega
  have l := ((LatticeJointTests.factor fp hf (0,0) f g).comp times).mul ((LatticeReverseJointTests.factor gp hg (0,0) h k).comp times)
  simp_rw [separable]
  exact l
end LatticePairedExpectation
end

section
namespace LatticeProductApproximation
open Real Set ContinuousMap MvPolynomial
/-- Coordinate polynomials approximate any continuous function on a compact set of observations. -/
theorem polynomial {ι : Type*} (K : Set (ι → ℝ)) (hc : IsCompact K) (f : C(K,ℝ)) {ε : ℝ} (ep : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ x : K, |MvPolynomial.eval x.val p-f x| < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let coord (i : ι) : C(K,ℝ) := ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] C(K,ℝ) := aeval coord
  have sep : φ.range.SeparatesPoints := by
    intro x y ne
    obtain ⟨i,hi⟩ : ∃ i : ι, x.val i ≠ y.val i := by
      by_contra! eq; exact ne (Subtype.ext (funext eq))
    refine ⟨(coord i : K → ℝ),⟨coord i,⟨X i,?_⟩,rfl⟩,hi⟩
    exact aeval_X ..
  obtain ⟨g,near⟩ := exists_mem_subalgebra_near_continuousMap_of_separatesPoints φ.range sep f ε ep
  obtain ⟨p,hp⟩ := g.prop
  refine ⟨p,?_⟩; intro x
  have e := MvPolynomial.comp_aeval_apply (f:=coord) (ContinuousMap.evalAlgHom ℝ ℝ x) p
  change φ p x=MvPolynomial.eval x.val p at e
  have b := ((g.val-f).norm_coe_le_norm x).trans_lt near
  rw [←e,show φ p=g.val from hp]
  exact b
end LatticeProductApproximation
end

section
namespace LatticeGatedPolynomials
open Real Filter MvPolynomial LatticePairedExpectation LatticeWalkGreen
open LatticeCanonicalHarmonics (normalized)
open LatticePolarReconstruction (stats)
open scoped Topology BoundedContinuousFunction
abbrev Point4 := Fin 4 → ℝ
def pack (x y : ℝ × ℝ) : Point4 := ![x.1,x.2,y.1,y.2]
noncomputable def sample (n : ℕ) (u v : Site) := pack (stats false n u) (stats true n v)
noncomputable def gate (w : Fin 4 → ℝ →ᵇ ℝ) (z : Point4) := ∏ i,w i (z i)
theorem products {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (w : Fin 4 → ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => E F G n (fun u v => gate w (sample n u v))) atTop
      (𝓝 (average (w 0) (w 1)*average (w 2) (w 3))) := by
  apply (product_limit fp hf gp hg (w 0) (w 1) (w 2) (w 3)).congr; intro n
  congr 1; funext u v
  simp [gate,Fin.prod_univ_four,sample,pack,observation]; ring

theorem polynomial {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F) (gp : ∀ x,0 < G x) (hg : normalized true G)
    (w coord : Fin 4 → ℝ →ᵇ ℝ) (p : MvPolynomial (Fin 4) ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => E F G n (fun u v => gate w (sample n u v)*
      MvPolynomial.eval (fun i => coord i (sample n u v i)) p)) atTop (𝓝 L) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    let b (i : Fin 4) : ℝ →ᵇ ℝ := w i*(coord i)^(d i)
    refine ⟨_,((products fp hf gp hg b).const_mul c).congr ?_⟩; intro n
    rw [←LatticePairedExpectation.scale]; congr 1; funext u v
    let z := sample n u v
    change c*gate b z=gate w z*MvPolynomial.eval (fun i => coord i (z i)) (MvPolynomial.monomial d c)
    rw [MvPolynomial.eval_monomial,d.prod_fintype _ (fun i => pow_zero _)]
    simp only [gate,b,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.pow_apply,Finset.prod_mul_distrib]; ring
  | add p q a b =>
    obtain ⟨A,ha⟩ := a; obtain ⟨B,hb⟩ := b
    refine ⟨A+B,(ha.add hb).congr ?_⟩; intro n
    simp_rw [map_add,mul_add,LatticePairedExpectation.add]
end LatticeGatedPolynomials
end

section
namespace LatticeEntranceCutoffs
open Real Filter MeasureTheory Set LatticeWalkGreen LatticeGatedPolynomials LatticePairedExpectation
open LatticeRadialSupport (target)
open scoped Topology BoundedContinuousFunction
def clip (x : ℝ) := max 0 (min 1 x)
lemma clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
lemma clip_one {x : ℝ} (h : 1 ≤ x) : clip x=1 := by simp [clip,min_eq_left h]
lemma clip_zero {x : ℝ} (h : x≤0) : clip x=0 := by unfold clip; apply max_eq_left; exact (min_le_right ..).trans h
noncomputable def cut (angular : Bool) (m : ℕ) : ℝ →ᵇ ℝ := by
  let b (x : ℝ) := if angular then (m:ℝ)*(π-x)-1 else (m:ℝ)-x
  let f (x : ℝ) := clip (min ((m:ℝ)*x-1) (b x))
  exact BoundedContinuousFunction.ofNormedAddCommGroup f (by cases angular <;> dsimp [f,b,clip] <;> fun_prop) 1
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (clip_bounds _).1]; exact (clip_bounds _).2)
lemma bounds (a : Bool) (m : ℕ) (x : ℝ) : 0 ≤ cut a m x ∧ cut a m x ≤ 1 := clip_bounds _
lemma eventual (a : Bool) {x : ℝ} (xp : 0 < x) (hi : a=true → x<π) :
    ∀ᶠ m : ℕ in atTop,cut a m x=1 := by
  have lo := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const xp).eventually_ge_atTop 2
  cases a
  · filter_upwards [lo,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (x+1)] with m h k
    apply clip_one; apply le_min
    · change 1 ≤ (m:ℝ)*x-1; linarith only [h]
    · dsimp; linarith only [k]
  · have q := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr (hi rfl))).eventually_ge_atTop 2
    filter_upwards [lo,q] with m h k
    apply clip_one; apply le_min
    · change 1 ≤ (m:ℝ)*x-1; linarith only [h]
    · dsimp; linarith only [k]

lemma integral_limit (a : Bool) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supp : ∀ᵐ x ∂μ, 0 < x ∧ (a=true → x < π)) :
    Tendsto (fun m : ℕ => ∫ x,cut a m x ∂μ) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n x => cut a n x) (f:=fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun m => (cut a m).continuous.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bounds ..).1]; exact (bounds ..).2))
    (supp.mono fun x hx => tendsto_const_nhds.congr' ((eventual a hx.1 hx.2).mono (fun _ e => e.symm)))
  simpa using h

theorem full : Tendsto (fun m : ℕ => average (cut false m) (cut true m)) atTop (𝓝 1) := by
  letI : IsProbabilityMeasure target := LatticeRadialWeakLimit.gamma.prop
  have rad : ∀ᵐ x ∂target, 0 < x := by
    have a := LatticeGammaOrigin.at_zero
    exact (ae_iff.mpr (by simpa only [not_lt,Set.Iic] using a))
  have ang : ∀ᵐ x ∂LatticeAngularDensity.law, x ∈ Ioo 0 π := by
    have single : LatticeAngularDensity.law {π}=0 := withDensity_absolutelyContinuous _ _ ((Measure.restrict_le_self (μ:=volume)).absolutelyContinuous (measure_singleton π))
    have nn : ∀ᵐ x ∂LatticeAngularDensity.law,x≠π := ae_iff.mpr (by simpa using single)
    have pos : ∀ᵐ x ∂LatticeAngularDensity.law,x ∈ Ioc 0 π := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [pos,nn] with x h ne; exact ⟨h.1,lt_of_le_of_ne h.2 ne⟩
  have r := integral_limit false target (rad.mono (fun _ h => ⟨h,by simp⟩))
  have b := integral_limit true LatticeAngularDensity.law (ang.mono (fun _ h => ⟨h.1,fun _ => h.2⟩))
  simpa only [LatticePairedExpectation.average,mul_one] using b.mul r
end LatticeEntranceCutoffs
end

section
namespace LatticePolarBoxes
open Set Real LatticeEntranceCutoffs LatticeGatedPolynomials LatticeWalkGreen
open LatticeCompactKernel (Pair)
open LatticePolarKernel (inside)
open scoped BoundedContinuousFunction
def unpack (z : Point4) : Pair := ((z 0,z 1),(z 2,z 3))
lemma unpack_pack (x y : ℝ×ℝ) : unpack (pack x y)=(x,y) := rfl
def angular (i : Fin 4) : Bool := decide (i=1 ∨ i=3)
noncomputable def windows (m : ℕ) (i : Fin 4) := cut (angular i) m
noncomputable def top (m : ℕ) (i : Fin 4) : ℝ := if angular i then π-1/(m:ℝ) else (m:ℝ)
noncomputable def box (m : ℕ) : Set Point4 := univ.pi (fun i => Icc (1/(m:ℝ)) (top m i))
lemma compact_box (m : ℕ) : IsCompact (box m) := isCompact_univ_pi (fun _ => isCompact_Icc)
lemma mem_box {m : ℕ} {z : Point4} : z ∈ box m ↔ ∀ i, z i ∈ Icc (1/(m:ℝ)) (top m i) := by
  change (∀ i ∈ (univ : Set (Fin 4)), z i ∈ _) ↔ _
  exact ⟨fun h i => h i (mem_univ i),fun h i _ => h i⟩
lemma allowed {m : ℕ} (mp : 0 < m) {z : Point4} (hz : z ∈ box m) :
    inside (unpack z).1 ∧ inside (unpack z).2 := by
  have h := mem_box.mp hz
  have ip : 0 < 1/(m:ℝ) := by positivity
  have a : z 1 ≤ π-1/(m:ℝ) := (h 1).2
  have b : z 3 ≤ π-1/(m:ℝ) := (h 3).2
  exact ⟨⟨ip.trans_le (h 0).1,ip.trans_le (h 1).1,by dsimp [unpack]; linarith⟩,
    ⟨ip.trans_le (h 2).1,ip.trans_le (h 3).1,by dsimp [unpack]; linarith⟩⟩
lemma gate_bounds (m : ℕ) (z : Point4) : 0 ≤ gate (windows m) z ∧ gate (windows m) z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (bounds (angular i) m (z i)).1)
  · exact Finset.prod_le_one (fun i _ => (bounds (angular i) m (z i)).1) (fun i _ => (bounds (angular i) m (z i)).2)
lemma support {m : ℕ} (mp : 0 < m) {z : Point4} (nz : gate (windows m) z ≠ 0) : z ∈ box m := by
  apply mem_box.mpr; intro i
  have h : windows m i (z i) ≠ 0 := by
    intro e; exact nz (Finset.prod_eq_zero (Finset.mem_univ i) e)
  have pos : 0 < (m:ℝ) := by exact_mod_cast mp
  have low : 1/(m:ℝ) ≤ z i := by
    by_contra! hi
    apply h; apply clip_zero; apply (min_le_left ..).trans
    nlinarith only [(lt_div_iff₀ pos).mp hi]
  refine ⟨low,?_⟩; by_contra! hi; apply h; apply clip_zero; apply (min_le_right ..).trans
  by_cases a : angular i=true
  · simp only [top,a,if_true] at hi ⊢
    have e := (lt_div_iff₀ pos).mp (show π-z i < 1/(m:ℝ) by linarith)
    linarith only [e]
  · simp [top,a] at hi ⊢; linarith

noncomputable def clamp (m : ℕ) : ℝ →ᵇ ℝ := by
  let B : ℝ := m+4
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun s => max (-B) (min B s)) (by fun_prop) B (fun s => by
    rw [Real.norm_eq_abs,abs_le]; exact ⟨le_max_left ..,max_le (by dsimp [B]; linarith [Nat.cast_nonneg m (α:=ℝ)]) (min_le_left ..)⟩)
lemma clamp_eq {m : ℕ} {z : Point4} (h : z ∈ box m) (i : Fin 4) : clamp m (z i)=z i := by
  have a := (mem_box.mp h i).1
  have b := (mem_box.mp h i).2
  have q : 0 ≤ 1/(m:ℝ) := by positivity
  change max (-((m:ℝ)+4)) (min ((m:ℝ)+4) (z i))=_
  have u : z i ≤ (m:ℝ)+4 := by
    unfold top at b; split at b <;> linarith [Real.pi_lt_four,Nat.cast_nonneg m (α:=ℝ)]
  rw [min_eq_right u,max_eq_right (by linarith [Nat.cast_nonneg m (α:=ℝ)])]

end LatticePolarBoxes
end

section
namespace LatticeExpectationErrors
open Real Filter LatticeWalkGreen LatticePairedExpectation
open LatticeNormalizedKernel (lattice)
open LatticeRectangleIntegral (compatible)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology
lemma sub (F G : LatticeWalkGreen.Field) (n : ℕ) (f g : Test) :
    E F G n (fun u v => f u v-g u v)=E F G n f-E F G n g := by
  have eq : (fun u v => f u v-g u v)=(fun u v => f u v+(-1)*g u v) := by funext u v; ring
  rw [eq,LatticePairedExpectation.add,LatticePairedExpectation.scale]; ring
lemma abs_difference {F G : LatticeWalkGreen.Field} (fp : ∀ y,0<F y) (gp : ∀ y,0<G y) (n : ℕ) (f g b : Test)
    (h : ∀ u v, compatible (lattice u) → compatible (lattice v) → |f u v-g u v| ≤ b u v) :
    |E F G n f-E F G n g| ≤ E F G n b := by
  have a := monotone fp gp n (f:=fun u v => (-1)*b u v) (g:=fun u v => f u v-g u v)
    (fun u v hu hv => by linarith only [(abs_le.mp (h u v hu hv)).1])
  have t := monotone fp gp n (f:=fun u v => f u v-g u v) (g:=b) (fun u v hu hv => (abs_le.mp (h u v hu hv)).2)
  rw [sub] at t; rw [sub,LatticePairedExpectation.scale] at a
  exact abs_le.mpr ⟨by linarith,t⟩
lemma constant {F G : LatticeWalkGreen.Field} (fp : ∀ y,0 < F y) (hf : normalized false F)
    (gp : ∀ y,0 < G y) (hg : normalized true G) (n : ℕ) (b : ℝ) : E F G n (fun _ _ => b)=b := by
  simpa [unit fp hf gp hg] using LatticePairedExpectation.scale F G n b (fun _ _ => 1)
lemma approx {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0<ε → ∃ g : ℕ → ℝ, CauchySeq g ∧ ∀ᶠ n in atTop,|f n-g n| ≤ ε) :
    ∃ L : ℝ,Tendsto f atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr; intro ε ep
  obtain ⟨g,hg,hb⟩ := h (ε/4) (by positivity)
  obtain ⟨N,b⟩ := eventually_atTop.mp hb
  obtain ⟨M,c⟩ := Metric.cauchySeq_iff.mp hg (ε/4) (by positivity)
  refine ⟨max N M,?_⟩; intro j hj k hk
  have a := b j ((le_max_left ..).trans hj)
  have d := b k ((le_max_left ..).trans hk)
  have u := c j ((le_max_right ..).trans hj) k ((le_max_right ..).trans hk)
  rw [Real.dist_eq] at u ⊢
  rw [abs_sub_comm (f k)] at d
  linarith only [a,d,u,abs_sub_le (f j) (g j) (f k),abs_sub_le (g j) (g k) (f k),ep]
end LatticeExpectationErrors
end

section
namespace LatticeGatedKernelLimit
open Filter Set LatticeWalkGreen LatticePairedExpectation LatticePolarBoxes LatticeGatedPolynomials
open LatticeNormalizedKernel (kernel lattice)
open LatticeRectangleIntegral (compatible)
open LatticeCanonicalHarmonics (normalized)
open scoped Topology
lemma continuous_unpack : Continuous unpack := by unfold unpack; fun_prop
noncomputable def onBox {m : ℕ} (mp : 0 < m) : C(box m,ℝ) :=
  ⟨fun z => LatticePolarKernel.value (unpack z.val),continuous_iff_continuousAt.mpr (fun z =>
    (LatticePolarKernel.cont (allowed mp z.prop).1 (allowed mp z.prop).2).comp (f:=fun t : box m => unpack t.val)
      (continuous_unpack.comp continuous_subtype_val).continuousAt)⟩
lemma uniform {F G : LatticeWalkGreen.Field} (hf : normalized false F) (hg : normalized true G)
    {m : ℕ} (mp : 0 < m) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : Site, compatible (lattice u) → compatible (lattice v) → sample n u v ∈ box m →
      |kernel F G n u v-LatticePolarKernel.value (unpack (sample n u v))| < ε := by
  have h := LatticePolarKernel.uniform hf hg (unpack '' box m) ((compact_box m).image continuous_unpack)
    (fun _ ⟨z,hz,e⟩ => e ▸ allowed mp hz) ep
  filter_upwards [h] with n hn
  intro u v hu hv hz
  exact hn u v (LatticeInteriorGlue.diff_per hu hv) ⟨_,hz,rfl⟩
noncomputable def weight (m n : ℕ) (u v : Site) := gate (windows m) (sample n u v)
theorem converges {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) {m : ℕ} (mp : 0 < m) :
    ∃ L : ℝ,Tendsto (fun n => E F G n (fun u v => weight m n u v*kernel F G n u v)) atTop (𝓝 L) := by
  apply LatticeExpectationErrors.approx; intro ε ep
  have half : 0 < ε/2 := by positivity
  obtain ⟨p,near⟩ := LatticeProductApproximation.polynomial (box m) (compact_box m) (onBox mp) half
  let test (n : ℕ) (u v : Site) := weight m n u v*MvPolynomial.eval (fun i => clamp m (sample n u v i)) p
  obtain ⟨L,lim⟩ := LatticeGatedPolynomials.polynomial fp hf gp hg (windows m) (fun _ => clamp m) p
  refine ⟨fun n => E F G n (test n),lim.cauchySeq,?_⟩
  filter_upwards [uniform hf hg mp half] with n hn
  apply (LatticeExpectationErrors.abs_difference fp gp n _ _ (fun _ _ => ε) ?_).trans
  · exact (LatticeExpectationErrors.constant fp hf gp hg n ε).le
  intro u v hu hv
  by_cases zero : weight m n u v=0
  · simp [test,zero,ep.le]
  have hz := support mp zero
  have cl : (fun i => clamp m (sample n u v i))=sample n u v := funext (clamp_eq hz)
  have a := hn u v hu hv hz
  have b := near ⟨_,hz⟩
  change |MvPolynomial.eval (sample n u v) p-LatticePolarKernel.value (unpack (sample n u v))| < ε/2 at b
  rw [abs_sub_comm] at b
  have d := abs_sub_le (kernel F G n u v) (LatticePolarKernel.value (unpack (sample n u v))) (MvPolynomial.eval (sample n u v) p)
  dsimp only [test]; rw [cl,←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight m n u v from (gate_bounds m _).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_bounds m _).2).trans (by linarith only [a,b,d])
end LatticeGatedKernelLimit
end

section
namespace LatticeIntegratedKernel
open Filter LatticeWalkGreen LatticePairedExpectation LatticeGatedPolynomials LatticePolarBoxes LatticeGatedKernelLimit
open LatticeEntranceCutoffs (cut)
open LatticeCanonicalHarmonics (normalized)
open LatticeNormalizedKernel (kernel)
open scoped Topology
noncomputable def mass (m : ℕ) := average (cut false m) (cut true m)*average (cut false m) (cut true m)
lemma mass_one : Tendsto mass atTop (𝓝 1) := by
  unfold mass
  simpa only [one_mul] using LatticeEntranceCutoffs.full.mul LatticeEntranceCutoffs.full
lemma weight_limit {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) (m : ℕ) :
    Tendsto (fun n => E F G n (weight m n)) atTop (𝓝 (mass m)) := products fp hf gp hg (windows m)
theorem converges {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) :
    ∃ L : ℝ,Tendsto (fun n => E F G n (kernel F G n)) atTop (𝓝 L) := by
  obtain ⟨M,mp,bound⟩ := LatticeNormalizedKernel.bounded fp hf gp hg
  apply LatticeExpectationErrors.approx; intro ε ep
  have d : Tendsto (fun m => M*(1-mass m)) atTop (𝓝 0) := by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub mass_one).const_mul M
  obtain ⟨m,hε,hm⟩ := ((d.eventually_lt_const ep).and (eventually_ge_atTop 1)).exists
  obtain ⟨L,lim⟩ := LatticeGatedKernelLimit.converges fp hf gp hg hm
  refine ⟨_,lim.cauchySeq,?_⟩
  have w := ((tendsto_const_nhds (x:=(1:ℝ))).sub (weight_limit fp hf gp hg m)).const_mul M
  filter_upwards [w.eventually_lt_const hε,eventually_ge_atTop 2] with n hn n2
  have err := LatticeExpectationErrors.abs_difference fp gp n (kernel F G n) (fun u v => weight m n u v*kernel F G n u v)
    (fun u v => M*(1-weight m n u v)) (fun u v _ _ => by
      have le := (gate_bounds m (sample n u v)).2
      change weight m n u v ≤ 1 at le
      rw [←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr le),mul_comm]
      exact mul_le_mul_of_nonneg_right (bound n n2 u v) (sub_nonneg.mpr le))
  rw [LatticePairedExpectation.scale,LatticeExpectationErrors.sub,unit fp hf gp hg] at err
  exact err.trans hn.le
end LatticeIntegratedKernel
end

section
namespace LatticePositiveReturnLimit
open Filter Set LatticeWalkGreen LatticePairedExpectation LatticeGatedPolynomials LatticePolarBoxes LatticeGatedKernelLimit LatticeIntegratedKernel
open LatticeCanonicalHarmonics (normalized)
open LatticeNormalizedKernel (kernel lattice)
open scoped Topology
lemma minimum {m : ℕ} (mp : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ box m,c ≤ LatticePolarKernel.value (unpack z) := by
  by_cases ne : (box m).Nonempty
  · have h : ContinuousOn (fun z => LatticePolarKernel.value (unpack z)) (box m) := fun z hz =>
      ((LatticePolarKernel.cont (allowed mp hz).1 (allowed mp hz).2).comp continuous_unpack.continuousAt).continuousWithinAt
    obtain ⟨z,hz,low⟩ := (compact_box m).exists_isMinOn ne h
    exact ⟨_,LatticePolarKernel.pos (allowed mp hz).1 (allowed mp hz).2,fun _ hy => low hy⟩
  · exact ⟨1,one_pos,fun z hz => False.elim (ne ⟨z,hz⟩)⟩
theorem positive {F G : LatticeWalkGreen.Field} (fp : ∀ x,0 < F x) (hf : normalized false F)
    (gp : ∀ x,0 < G x) (hg : normalized true G) :
    ∃ L : ℝ,0 < L ∧ Tendsto (fun n => E F G n (kernel F G n)) atTop (𝓝 L) := by
  obtain ⟨L,lim⟩ := LatticeIntegratedKernel.converges fp hf gp hg
  obtain ⟨m,hm,mp⟩ := ((mass_one.eventually_const_lt zero_lt_one).and (eventually_ge_atTop 1)).exists
  obtain ⟨c,cp,minimal⟩ := minimum mp
  have half : 0 < c/2 := by positivity
  have lo : ∀ᶠ n : ℕ in atTop,(c/2)*E F G n (weight m n) ≤ E F G n (kernel F G n) := by
    filter_upwards [uniform hf hg mp half] with n hn
    rw [←LatticePairedExpectation.scale]
    apply monotone fp gp; intro u v hu hv
    by_cases zero : weight m n u v=0
    · rw [zero,mul_zero]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (LatticeKernelEndpointGradient.bounds false n (lattice u) (lattice v)).1) (mul_pos (fp _) (gp _)).le
    have hz := support mp zero
    have h := (abs_lt.mp (hn u v hu hv hz)).1
    have q := minimal _ hz
    exact (mul_le_of_le_one_right half.le (gate_bounds m _).2).trans (by linarith only [h,q])
  have order := le_of_tendsto_of_tendsto ((weight_limit fp hf gp hg m).const_mul (c/2)) lim lo
  exact ⟨L,(mul_pos half hm).trans_le order,lim⟩
end LatticePositiveReturnLimit
end

section
namespace LatticeTripleInterpolation
open Filter Real LatticeHarmonicProfile LatticeMarkedBlocks
open scoped Topology
noncomputable def Q (n : ℕ) := (n:ℝ)^(1+order)*P n
lemma backward : Tendsto (fun n => Q n/Q (n+1)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const (p:=1+order) (Or.inl one_ne_zero)
  have lim := h.mul LatticeTemporalRate.backward_ratio
  simpa only [Q,Nat.cast_add,Nat.cast_one,mul_div_mul_comm,←Real.div_rpow (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (_:ℕ)+1),Real.one_rpow,one_mul] using lim
lemma positive : ∀ᶠ n in atTop,0 < Q n := by
  filter_upwards [LatticeTemporalRate.size,eventually_ge_atTop 1] with n hn h
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) hn.1
lemma next {φ : ℕ → ℕ} (go : Tendsto φ atTop atTop) {L : ℝ} (lim : Tendsto (fun n => Q (φ n)) atTop (𝓝 L)) :
    Tendsto (fun n => Q (φ n+1)) atTop (𝓝 L) := by
  have a := lim.div (backward.comp go) one_ne_zero
  apply (show Tendsto (fun n => Q (φ n)/(Q (φ n)/Q (φ n+1))) atTop (𝓝 L) by simpa only [Pi.div_apply,Function.comp_apply,div_one,Pi.div_def,Function.comp_def] using a).congr'
  filter_upwards [go.eventually positive] with n hn
  field_simp [hn.ne']
theorem all_indices {L : ℝ} (lim : Tendsto (fun n : ℕ => Q (3*n)) atTop (𝓝 L)) :
    Tendsto Q atTop (𝓝 L) := by
  have a : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega))
  have b : Tendsto (fun n : ℕ => 3*n+1) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n h => by omega))
  have l1 := next a lim
  have l2 := next b l1
  apply Metric.tendsto_nhds.mpr; intro ε ep
  obtain ⟨N,h⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp lim ε ep).and (Metric.tendsto_nhds.mp l1 ε ep)).and (Metric.tendsto_nhds.mp l2 ε ep))
  filter_upwards [eventually_ge_atTop (3*N)] with n hn
  obtain ⟨⟨h0,h1⟩,h2⟩ := h (n/3) (by omega)
  rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+1+1 by omega) with e|e|e
  · simpa only [←e] using h0
  · simpa only [←e] using h1
  · simpa only [←e] using h2
end LatticeTripleInterpolation
end

section
namespace LatticeExactA361190
open Real Filter LatticeWalkGreen LatticeHarmonicProfile LatticeTripleInterpolation LatticeMarkedBlocks
open OMA.S_oeis_a361190
open scoped Topology
theorem normalized_limit : ∃ c : ℝ,0 < c ∧ Tendsto Q atTop (𝓝 c) := by
  obtain ⟨F,fp,hf,_⟩ := LatticeFixedSiteMoments.entrance
  obtain ⟨G,gp,gg,bd,_⟩ := LatticeDualPositive.positive_reverse
  obtain ⟨L,lp,lim⟩ := LatticePositiveReturnLimit.positive fp hf gp ⟨gg,bd⟩
  let d := (3:ℝ)^(1+order)*(F (0,0)*G (0,0))
  have dp : 0 < d := by dsimp [d]; positivity [fp (0,0),gp (0,0)]
  refine ⟨d*L,mul_pos dp lp,all_indices ((lim.const_mul d).congr ?_)⟩
  intro n; unfold LatticePairedExpectation.E
  rw [LatticeHarmonicJoin.identity fp gp]
  change d*((n:ℝ)^(1+order)*LatticeDualKernel.transition false 0 0 (12*n)/(F (0,0)*G (0,0)))=Q (3*n)
  rw [show 12*n=4*(3*n) by omega,LatticeFiniteReturn.registered]
  simp only [Q,P,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _),d]
  field_simp [(fp (0,0)).ne',(gp (0,0)).ne']
theorem solution : ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))) := by
  obtain ⟨c,cp,h⟩ := normalized_limit
  refine ⟨c,?_⟩; change Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => c*2^(6*n)/(n:ℝ)^(1+order))
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · apply (show Tendsto (fun n => Q n/c) atTop (𝓝 1) by simpa [cp.ne'] using h.div_const c).congr
    intro n; dsimp [Q,P]; rw [pow_mul,show (2:ℝ)^6=64 by norm_num]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (div_pos (mul_pos cp (by positivity)) (Real.rpow_pos_of_pos np _)).ne'
end LatticeExactA361190
end

theorem OMA.solution : type_of% @OMA.S_oeis_a361190.main := LatticeExactA361190.solution

#print axioms LatticeExactA361190.normalized_limit

#print axioms OMA.solution
