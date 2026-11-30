import A361190GaussianLimits

import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace LatticeLatticeSampling
open Real Filter Set
open scoped Topology

noncomputable def rounded (u : ℝ) (n : ℕ) : ℤ := 4*⌊u*Real.sqrt n/4⌋

theorem rounded_limit (u : ℝ) : Tendsto (fun n : ℕ => (rounded u n:ℝ)/Real.sqrt n) atTop (𝓝 u) := by
  have sr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have z : Tendsto (fun n : ℕ => 4/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sr
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [z.eventually_lt_const ep,eventually_ge_atTop 1] with n tiny np
  have rp : 0 < Real.sqrt n := by positivity
  have a := Int.floor_le (u*Real.sqrt n/4)
  have b := Int.lt_floor_add_one (u*Real.sqrt n/4)
  change dist ((rounded u n:ℝ)/Real.sqrt n) u < ε
  rw [Real.dist_eq,abs_lt]
  unfold rounded; push_cast
  constructor
  · have e := (div_lt_iff₀ rp).mp tiny
    have q : (u-ε)*Real.sqrt n < 4*⌊u*Real.sqrt n/4⌋ := by linarith
    have w := (lt_div_iff₀ rp).mpr q
    linarith
  · have w : (4*(⌊u*Real.sqrt n/4⌋:ℤ):ℝ)/Real.sqrt n ≤ u := (div_le_iff₀ rp).mpr (by linarith)
    linarith

noncomputable def fill {α : Type*} (φ : ℕ → ℕ) (chosen base : ℕ → α) (n : ℕ) : α := by
  classical exact if h : ∃ k,φ k=n then chosen h.choose else base n

theorem on_indices {α : Type*} {φ : ℕ → ℕ} (mono : StrictMono φ) (chosen base : ℕ → α) (k : ℕ) :
    fill φ chosen base (φ k)=chosen k := by
  classical
  have yes : ∃ j,φ j=φ k := ⟨k,rfl⟩
  unfold fill; rw [dif_pos yes,mono.injective yes.choose_spec]

theorem transfer {α : Type*} {φ : ℕ → ℕ} (mono : StrictMono φ) (chosen base : ℕ → α)
    (Q : ℕ → α → Prop) (ordinary : ∀ᶠ n in atTop,Q n (base n))
    (special : ∀ᶠ k in atTop,Q (φ k) (chosen k)) :
    ∀ᶠ n in atTop,Q n (fill φ chosen base n) := by
  classical
  obtain ⟨a,ha⟩ := eventually_atTop.mp ordinary
  obtain ⟨b,hb⟩ := eventually_atTop.mp special
  filter_upwards [eventually_ge_atTop (max a (φ b))] with n h
  by_cases ex : ∃ k,φ k=n
  · obtain ⟨k,rfl⟩ := ex
    rw [on_indices mono]
    exact hb k (mono.le_iff_le.mp (by omega))
  · simpa [fill,ex] using ha n (by omega)

theorem along {φ : ℕ → ℕ} (mono : StrictMono φ) (x y : ℕ → ℤ)
    {u v : ℝ} (per : ∀ᶠ k in atTop,4 ∣ y k-x k)
    (hx : Tendsto (fun k => (x k:ℝ)/Real.sqrt (φ k)) atTop (𝓝 u))
    (hy : Tendsto (fun k => (y k:ℝ)/Real.sqrt (φ k)) atTop (𝓝 v)) :
    Tendsto (fun k => (φ k:ℝ)*LatticeFreeLocalLower.atom (4*φ k) (x k,y k)) atTop
      (𝓝 (LatticeFreeLocalLimit.density u v)) := by
  let X := fill φ (fun k => (x k,y k)) (fun n => (rounded u n,rounded v n))
  have lim (proj : ℤ × ℤ → ℤ) (a : ℝ)
      (base : Tendsto (fun n : ℕ => (proj (rounded u n,rounded v n):ℝ)/Real.sqrt n) atTop (𝓝 a))
      (sel : Tendsto (fun k => (proj (x k,y k):ℝ)/Real.sqrt (φ k)) atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => (proj (X n):ℝ)/Real.sqrt n) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro e ep
    exact transfer mono _ _ (fun n z => dist ((proj z:ℝ)/Real.sqrt n) a < e)
      (Metric.tendsto_nhds.mp base _ ep) (Metric.tendsto_nhds.mp sel _ ep)
  have pass : ∀ᶠ n in atTop, 4 ∣ (X n).2-(X n).1 := by
    apply transfer mono (fun k => (x k,y k)) (fun n => (rounded u n, rounded v n)) (fun _ (z : ℤ × ℤ) => 4 ∣ z.2-z.1) _ per
    exact Eventually.of_forall (fun n => dvd_sub (dvd_mul_right ..) (dvd_mul_right ..))
  have h := LatticeFreeLocalLimit.gaussian pass (lim Prod.fst u (rounded_limit u) hx) (lim Prod.snd v (rounded_limit v) hy)
  simpa [Function.comp_def,X,on_indices mono] using h.comp mono.tendsto_atTop
end LatticeLatticeSampling

namespace LatticeUniformGaussian
open Filter Real Set
open scoped Topology
open LatticeFreeLocalLimit LatticeFreeLocalLower
noncomputable def scaled (n : ℕ) (z : ℤ × ℤ) : ℝ × ℝ := (z.1/Real.sqrt n,z.2/Real.sqrt n)

theorem compact_box (R ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, 4 ∣ z.2-z.1 →
      scaled n z ∈ Icc (-R) R ×ˢ Icc (-R) R →
      |(n:ℝ)*atom (4*n) z-density (scaled n z).1 (scaled n z).2| < ε := by
  classical
  by_contra hn
  have bad : ∃ᶠ n : ℕ in atTop, ∃ z : ℤ × ℤ, 4 ∣ z.2-z.1 ∧
      scaled n z ∈ Icc (-R) R ×ˢ Icc (-R) R ∧
      ε ≤ |(n:ℝ)*atom (4*n) z-density (scaled n z).1 (scaled n z).2| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using hn
  obtain ⟨φ,mono,witness⟩ := extraction_of_frequently_atTop bad
  choose z hp hz gap using witness
  obtain ⟨p,_,ψ,inc,lim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz
  have joint : Tendsto (fun k => scaled (φ (ψ k)) (z (ψ k))) atTop (𝓝 p) := lim
  have hx : Tendsto (fun k => ((z (ψ k)).1:ℝ)/Real.sqrt (φ (ψ k))) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp joint
  have hy : Tendsto (fun k => ((z (ψ k)).2:ℝ)/Real.sqrt (φ (ψ k))) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp joint
  have K := LatticeLatticeSampling.along (mono.comp inc) (fun k => (z (ψ k)).1)
    (fun k => (z (ψ k)).2) (Eventually.of_forall (fun k => hp (ψ k))) hx hy
  have D : Continuous (fun q : ℝ × ℝ => density q.1 q.2) := by unfold density; fun_prop
  have zero := K.sub (D.continuousAt.tendsto.comp lim)
  have tiny := (Metric.tendsto_nhds.mp zero ε ep).exists
  obtain ⟨k,h⟩ := tiny
  exact (not_lt_of_ge (gap (ψ k))) (by simpa [Real.dist_eq,Function.comp_def] using h)
end LatticeUniformGaussian

namespace LatticeWallChernoff
open Real
open LatticeWordSlacks (Word Point shift)
open LatticeWordExpectation LatticeWallExit LatticeWordSurvival LatticeTiltBarrier

noncomputable def barrier (t : ℝ) (x : Point) := Real.exp (-t*(x.1:ℝ))+Real.exp (-t*(x.2:ℝ))

private theorem scalar {z : ℝ} (h : |z| ≤ 1) : Real.exp z ≤ 1+z+z^2 := by
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2]

theorem free_bound (r : Bool) (x : Point) {t : ℝ} (t0 : 0 ≤ t) (small : t ≤ 1/2) :
    free r (barrier t) x ≤ Real.exp (4*t^2)*barrier t x := by
  have one (d : ℝ) (h : |d| ≤ 2) :
      Real.exp (t*d) ≤ 1+t*d+(t*d)^2 := scalar (by
        rw [abs_mul,abs_of_nonneg t0]; nlinarith only [mul_le_mul_of_nonneg_left h t0,small])
  have pos := Real.add_one_le_exp (4*t^2)
  have bound (s : ℝ) (hs : |s|=1) :
      Real.exp (-t*s)/4+Real.exp (t*s)/4+1/2 ≤ Real.exp (4*t^2) ∧
      1/4+Real.exp (-2*t*s)/4+Real.exp (t*s)/2 ≤ Real.exp (4*t^2) := by
    have sq : s^2=1 := by rw [←sq_abs,hs]; norm_num
    have a := one s (by rw [hs]; norm_num)
    have b := one (-s) (by rw [abs_neg,hs]; norm_num)
    have c := one (-2*s) (by rw [abs_mul,hs]; norm_num)
    rw [show t*(-s)= -t*s by ring] at b
    rw [show t*(-2*s)= -2*t*s by ring] at c
    constructor <;> nlinarith [show t^2*s^2=t^2 by rw [sq,mul_one],sq_nonneg t]
  let s := LatticeTiltBarrier.sign r
  have hs : |(s:ℝ)|=1 := by cases r <;> norm_num [s,LatticeTiltBarrier.sign]
  obtain ⟨u,v⟩ := bound (s:ℝ) hs
  have p := mul_le_mul_of_nonneg_right u (Real.exp_pos (-t*x.1)).le
  have q := mul_le_mul_of_nonneg_right v (Real.exp_pos (-t*x.2)).le
  unfold free barrier; push_cast
  change _ ≤ Real.exp (4*t^2)*(Real.exp (-t*x.1)+Real.exp (-t*x.2))
  simp only [mul_add,mul_sub,Real.exp_add,Real.exp_sub,←Real.exp_neg]
  dsimp [s] at p q
  have e1 : (Real.exp (-t*(LatticeTiltBarrier.sign r:ℝ)))⁻¹=Real.exp (t*(LatticeTiltBarrier.sign r:ℝ)) := by rw [←Real.exp_neg]; ring_nf
  have e2 : Real.exp (-t*(2*(LatticeTiltBarrier.sign r:ℝ)))=Real.exp (-2*t*(LatticeTiltBarrier.sign r:ℝ)) := by congr 1; ring
  simp only [div_eq_mul_inv,e1,e2]
  linarith only [p,q]

theorem maximal (r : Bool) (n : ℕ) (x : Point) {t : ℝ} (t0 : 0 ≤ t) (tiny : t ≤ 1/2) :
    avg n (loss r x) ≤ Real.exp (4*t^2*(n:ℝ))*barrier t x := by
  classical
  have off (x : Point) (g : ¬good x) : 1 ≤ barrier t x := by
    unfold good at g; push Not at g
    by_cases h : x.1 < 0
    · have q : (x.1:ℝ) ≤ 0 := by exact_mod_cast h.le
      have e := Real.one_le_exp (show 0 ≤ -t*(x.1:ℝ) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos t0 q])
      unfold barrier; linarith [Real.exp_pos (-t*x.2)]
    · have q : (x.2:ℝ) ≤ 0 := by exact_mod_cast (g (by omega)).le
      have e := Real.one_le_exp (show 0 ≤ -t*(x.2:ℝ) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos t0 q])
      unfold barrier; linarith [Real.exp_pos (-t*x.1)]
  induction n generalizing x with
  | zero =>
    have nil : shift []=0 := by decide
    have ok : admits r x [] ↔ good x := by simp [admits,walkEnd,nil]
    simp only [avg,loss,ok,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]; split
    · unfold barrier; positivity
    · exact off _ (by assumption)
  | succ n ih =>
    by_cases g : good x
    · have fold (i : Fin 3) (w : Word) : loss r x (i::w)=loss r (walkEnd r x [i]) w := by simp [loss,cons,g]
      have b := free_bound r x t0 tiny
      have e : free r (barrier t) x=barrier t (walkEnd r x [0])/4+barrier t (walkEnd r x [1])/4+barrier t (walkEnd r x [2])/2 := by
        rcases x with ⟨a,b⟩; cases r <;> simp [free,LatticeTiltBarrier.sign,walkEnd,shift,Prod.mk_add_mk,Prod.mk_sub_mk,sub_eq_add_neg] <;> ring_nf
      rw [e] at b
      simp only [avg,fold,Nat.cast_succ,mul_add,mul_one,Real.exp_add]
      linarith only [ih (walkEnd r x [0]),ih (walkEnd r x [1]),ih (walkEnd r x [2]),
        mul_le_mul_of_nonneg_left b (Real.exp_pos (4*t^2*n)).le]
    · have all (i : Fin 3) (w : Word) : loss r x (i::w)=1 := by simp [loss,cons,g]
      simp only [avg,all,constant]
      have e := Real.one_le_exp (show 0 ≤ 4*t^2*((n+1:ℕ):ℝ) by positivity)
      exact le_trans (by norm_num : 1/4+1/4+1/2 ≤ (1:ℝ)) (one_le_mul_of_one_le_of_one_le e (off _ g))
end LatticeWallChernoff

namespace LatticeBridgeExitTail
open Real LatticeWallChernoff LatticeWordExpectation LatticeWallExit LatticeBridgeSplit LatticeDualKernel
open LatticeWordSlacks (Point)
open LatticeFreeLocalLower

theorem exit (r : Bool) (n : ℕ) (x : Point) {s : ℝ} (p : 0 ≤ s) (bound : s ≤ 4*n)
    (np : 0 < n) (hi : s ≤ (x.1:ℝ)) (hj : s ≤ (x.2:ℝ)) :
    avg n (loss r x) ≤ 2*Real.exp (-s^2/(16*n)) := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  let t := s/(8*n)
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have small : t ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have er := maximal r n x tp small
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (by linarith : -t ≤ 0))
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj (by linarith : -t ≤ 0))
  have b : barrier t x ≤ 2*Real.exp (-t*s) := by unfold barrier; linarith only [h1,h2]
  apply er.trans (le_trans (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le) _)
  rw [show Real.exp (4*t^2*n)*(2*Real.exp (-t*s))=2*Real.exp (4*t^2*n+-t*s) by rw [Real.exp_add]; ring]
  have id : 4*t^2*n+-t*s= -s^2/(16*n) := by dsimp [t]; field_simp; ring
  rw [id]

theorem bridge {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (sp : 0 ≤ s) (small : s ≤ 4*m)
    (x y : Point) (x1 : s ≤ (x.1:ℝ)) (x2 : s ≤ (x.2:ℝ)) (y1 : s ≤ (y.1:ℝ)) (y2 : s ≤ (y.2:ℝ)) :
    (m:ℝ)*(atom (4*m) (y-x)-transition false x y (4*m)) ≤ 4*Real.exp (-s^2/(64*m)) := by
  let a := m/2
  let b := m-a
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [a,b]; omega
  have sum : a+b=m := by dsimp [a,b]; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have step {k j : ℕ} (hk : 0 < k) (upper : k ≤ m) (mid : m ≤ 4*k) (den : m ≤ 3*j+1)
      (r : Bool) (z : Point) (h : s ≤ (z.1:ℝ)) (h' : s ≤ (z.2:ℝ)) :
      avg (4*k) (loss r z)/(3*j+1) ≤ 2*Real.exp (-s^2/(64*m))/m := by
    have denR : (m:ℝ) ≤ 3*j+1 := by exact_mod_cast den
    have lim : s ≤ 4*(4*k:ℕ) := by push_cast; linarith [show (m:ℝ) ≤ 4*k by exact_mod_cast mid]
    have e := exit r (4*k) z sp lim (by omega) h h'
    push_cast at e
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    have kr : (k:ℝ) ≤ m := by exact_mod_cast upper
    have powle : -s^2/(16*(4*(k:ℝ))) ≤ -s^2/(64*m) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right kr (sq_nonneg s)]
    apply (div_le_div_iff₀ (by positivity) mp).2
    have b := Real.exp_le_exp.mpr powle
    linarith only [mul_le_mul_of_nonneg_right e mp.le,mul_le_mul_of_nonneg_right b mp.le,
      mul_le_mul_of_nonneg_left denR (Real.exp_pos (-s^2/(64*m))).le]
  have e := LatticeBridgeSplit.split a b ha hb x y
  rw [sum] at e
  have wa := step (j:=b) ha (by omega) (by dsimp [a]; omega) (by dsimp [a,b]; omega) false x x1 x2
  have wb := step (j:=a) hb (by omega) (by dsimp [a,b]; omega) (by dsimp [a]; omega) true y y1 y2
  rw [forward]
  have ub : atom (4*m) (y-x)-avg (4*m) (kept x (y-x)) ≤ 4*Real.exp (-s^2/(64*m))/m := by
    linarith only [e,wa,wb,show 4*Real.exp (-s^2/(64*m))/m=2*(2*Real.exp (-s^2/(64*m))/m) by ring]
  exact (le_div_iff₀ mp).mp ub |> (fun q => by linarith only [q])
end LatticeBridgeExitTail

open MeasureTheory Set Finset Filter
open scoped Topology
namespace LatticeUnitGrid
def unitSquare : Set (ℝ × ℝ) := Set.Ico 0 1 ×ˢ Set.Ico 0 1
def interval (m i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/m) (((i:ℝ)+1)/m)
def cell (m l i j : ℕ) := interval m i ×ˢ interval l j

lemma interval_length {m : ℕ} (hm : 0 < m) (i : ℕ) :
    volume.real (interval m i) = 1/(m:ℝ) := by
  unfold interval
  rw [Real.volume_real_Ico_of_le (by gcongr; linarith : (i:ℝ)/m ≤ (i+1)/m)]
  ring
lemma cell_area {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (i j : ℕ) :
    volume.real (cell m l i j) = 1/(m:ℝ)*(1/(l:ℝ)) := by
  rw [cell,Measure.volume_eq_prod,measureReal_prod_prod,interval_length hm,interval_length hl]
lemma inside {m i : ℕ} (hi : i < m) : interval m i ⊆ Set.Ico 0 1 := by
  intro x hx
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
  apply (div_le_iff₀ mp).2
  simpa using (show (i:ℝ)+1 ≤ (m:ℝ) by exact_mod_cast hi)
lemma index_mem {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ⌊x*m⌋₊ < m ∧ x ∈ interval m ⌊x*m⌋₊ := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have nn : 0 ≤ x*m := mul_nonneg hx.1 mp.le
  refine ⟨(Nat.floor_lt nn).2 (by nlinarith [hx.2]),(div_le_iff₀ mp).2 (Nat.floor_le nn),?_⟩
  exact (lt_div_iff₀ mp).2 (Nat.lt_floor_add_one _)
lemma index_unique {m i : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ interval m i) :
    ⌊x*m⌋₊ = i := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have a := (div_le_iff₀ mp).mp hx.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans a)).2 ⟨a,(lt_div_iff₀ mp).mp hx.2⟩

noncomputable def step (m l : ℕ) (w : ℕ → ℕ → ℝ) (p : ℝ × ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range l, (cell m l i j).indicator (fun _ => w i j) p

lemma measurable_step (m l : ℕ) (w : ℕ → ℕ → ℝ) : Measurable (step m l w) := by
  unfold step
  fun_prop (disch := exact measurableSet_Ico.prod measurableSet_Ico)

lemma evaluate {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (w : ℕ → ℕ → ℝ)
    {p : ℝ × ℝ} (h : p ∈ unitSquare) :
    step m l w p = w ⌊p.1*m⌋₊ ⌊p.2*l⌋₊ := by
  classical
  obtain ⟨hi,hx⟩ := index_mem hm h.1
  obtain ⟨hj,hy⟩ := index_mem hl h.2
  unfold step
  rw [sum_eq_single_of_mem _ (mem_range.mpr hi)]
  · rw [sum_eq_single_of_mem _ (mem_range.mpr hj)]
    · exact indicator_of_mem (show p ∈ cell m l ⌊p.1*m⌋₊ ⌊p.2*l⌋₊ from ⟨hx,hy⟩) _
    · intro j _ ne
      exact indicator_of_notMem (fun q => ne (index_unique hl q.2).symm) _
  · intro i _ ne
    apply sum_eq_zero
    intro j _
    exact indicator_of_notMem (fun q => ne (index_unique hm q.1).symm) _

lemma sum_integral {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (w : ℕ → ℕ → ℝ) :
    ∫ p in unitSquare, step m l w p = (1/(m:ℝ)*(1/(l:ℝ))) * ∑ i ∈ range m, ∑ j ∈ range l, w i j := by
  classical
  have it (i j : ℕ) : Integrable (fun p => (cell m l i j).indicator (fun _ => w i j) p)
      (volume.restrict unitSquare) := by
    haveI : IsFiniteMeasure (volume.restrict unitSquare) :=
      ⟨by simp [unitSquare,Measure.volume_eq_prod,Real.volume_Ico]⟩
    exact (integrable_const _).indicator (measurableSet_Ico.prod measurableSet_Ico)
  unfold step
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => it i j)),Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => it i j),Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have mset : MeasurableSet (cell m l i j) := measurableSet_Ico.prod measurableSet_Ico
  have sub : cell m l i j ⊆ unitSquare := Set.prod_mono (inside (mem_range.mp hi)) (inside (mem_range.mp hj))
  rw [integral_indicator_const _ mset,measureReal_restrict_apply mset,inter_eq_left.mpr sub,cell_area hm hl]
  rfl
end LatticeUnitGrid

namespace LatticeGridLimit
open Set MeasureTheory Filter LatticeUnitGrid
open scoped Topology

theorem average {m l : ℕ → ℕ} (hm : ∀ᶠ n in atTop, 0 < m n) (hl : ∀ᶠ n in atTop, 0 < l n)
    (w : ℕ → ℕ → ℕ → ℝ) (f : ℝ × ℝ → ℝ)
    (bounded : ∀ n i j, |w n i j| ≤ 1)
    (pointwise : ∀ p ∈ unitSquare, Tendsto (fun n => w n ⌊p.1*m n⌋₊ ⌊p.2*l n⌋₊) atTop (𝓝 (f p))) :
    Tendsto (fun n => (1/(m n:ℝ)*(1/(l n:ℝ))) *
      ∑ i ∈ Finset.range (m n), ∑ j ∈ Finset.range (l n), w n i j)
      atTop (𝓝 (∫ p in unitSquare, f p)) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  have ms : MeasurableSet unitSquare := measurableSet_Ico.prod measurableSet_Ico
  have inside : ∀ᵐ p ∂μ, p ∈ unitSquare := ae_restrict_mem ms
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,unitSquare,Measure.volume_eq_prod,Real.volume_Ico]⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=atTop) (F:=fun n => step (m n) (l n) (w n))
    (f:=f) (fun _ => (1:ℝ)) (Eventually.of_forall (fun n => (measurable_step ..).aestronglyMeasurable))
    (by
      filter_upwards [hm,hl] with n mp lp
      filter_upwards [inside] with p hp
      simpa only [Real.norm_eq_abs,evaluate mp lp _ hp] using bounded n ⌊p.1*m n⌋₊ ⌊p.2*l n⌋₊)
    (integrable_const _) (by
      filter_upwards [inside] with p hp
      apply (pointwise p hp).congr'
      filter_upwards [hm,hl] with n mp lp
      exact (evaluate mp lp _ hp).symm)
  apply h.congr'
  filter_upwards [hm,hl] with n mp lp
  exact sum_integral mp lp _
end LatticeGridLimit

namespace LatticeRectangleAxis
open Real Filter Set
open scoped Topology

noncomputable def cut (r : ℤ) (a : ℝ) (n : ℕ) : ℤ := ⌈(a*Real.sqrt n-r)/4⌉
noncomputable def count (r : ℤ) (a b : ℝ) (n : ℕ) := (cut r b n-cut r a n).toNat
noncomputable def site (r : ℤ) (a : ℝ) (n i : ℕ) : ℤ := 4*(cut r a n+i)+r
theorem cut_mono {a b : ℝ} (h : a ≤ b) (r : ℤ) (n : ℕ) : cut r a n ≤ cut r b n := by
  unfold cut
  apply Int.ceil_mono
  gcongr
theorem count_cast {a b : ℝ} (h : a ≤ b) (r : ℤ) (n : ℕ) :
    (count r a b n:ℤ) = cut r b n-cut r a n :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (cut_mono h r n))
theorem membership {a b : ℝ} (h : a ≤ b) (r : ℤ) {n : ℕ} (hn : 0 < n) (z : ℤ) :
    ((z:ℝ)/Real.sqrt n ∈ Ico a b ∧ 4 ∣ z-r) ↔ ∃ i < count r a b n, site r a n i = z := by
  have hp : 0 < Real.sqrt n := by positivity
  have equiv (k : ℤ) :
      ((4*k+r:ℤ):ℝ)/Real.sqrt n ∈ Ico a b ↔ cut r a n ≤ k ∧ k < cut r b n := by
    unfold cut
    rw [Int.ceil_le,Int.lt_ceil]
    change (a ≤ _ ∧ _ < b) ↔ _
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    push_cast
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hz,k,hk⟩
    have e : z=4*k+r := by omega
    rw [e] at hz
    obtain ⟨lo,hi⟩ := equiv k |>.mp hz
    have ki := Int.toNat_of_nonneg (sub_nonneg.mpr lo)
    refine ⟨(k-cut r a n).toNat,?_,?_⟩
    · exact_mod_cast (show ((k-cut r a n).toNat:ℤ) < (count r a b n:ℤ) by rw [count_cast h,ki]; omega)
    · unfold site; rw [ki]; omega
  · rintro ⟨i,hi,rfl⟩
    have hi' : (i:ℤ) < (count r a b n:ℤ) := by exact_mod_cast hi
    rw [count_cast h] at hi'
    exact ⟨(equiv _).mpr ⟨by omega,by omega⟩,⟨cut r a n+i,by unfold site; omega⟩⟩

theorem root_grows : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem ceil_error (r : ℤ) (a : ℝ) (n : ℕ) :
    0 ≤ 4*(cut r a n:ℝ)+r-a*Real.sqrt n ∧ 4*(cut r a n:ℝ)+r-a*Real.sqrt n ≤ 4 := by
  unfold cut
  constructor
  · linarith [Int.le_ceil ((a*Real.sqrt n-r)/4)]
  · linarith [Int.ceil_lt_add_one ((a*Real.sqrt n-r)/4)]

theorem cut_limit (r : ℤ) (a : ℝ) :
    Tendsto (fun n : ℕ => (cut r a n:ℝ)/Real.sqrt n) atTop (𝓝 (a/4)) := by
  have zero : Tendsto (fun n : ℕ => (4+|(r:ℝ)|)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [zero.eventually_lt_const ep,eventually_ge_atTop 1] with n small hn
  have hp : 0 < Real.sqrt n := by positivity
  have s := (div_lt_iff₀ hp).mp small
  obtain ⟨l,u⟩ := ceil_error r a n
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hp).mpr
    nlinarith only [l,s,le_abs_self (r:ℝ),mul_pos ep hp]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hp).mpr
    nlinarith only [u,s,neg_le_abs (r:ℝ),mul_pos ep hp]

theorem count_limit {a b : ℝ} (h : a ≤ b) (r : ℤ) :
    Tendsto (fun n : ℕ => (count r a b n:ℝ)/Real.sqrt n) atTop (𝓝 ((b-a)/4)) := by
  have eq (n : ℕ) : (count r a b n:ℝ) = (cut r b n:ℝ)-(cut r a n:ℝ) := by exact_mod_cast count_cast h r n
  simpa only [eq,sub_div] using (cut_limit r b).sub (cut_limit r a)

theorem count_pos {a b : ℝ} (h : a < b) (r : ℤ) : ∀ᶠ n in atTop, 0 < count r a b n := by
  filter_upwards [(count_limit h.le r).eventually_const_lt (show 0 < (b-a)/4 by linarith)] with n hn
  by_contra! eq
  simp [Nat.eq_zero_of_le_zero eq] at hn

theorem site_limit {a b : ℝ} (h : a ≤ b) (r : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (site r a n ⌊t*count r a b n⌋₊:ℝ)/Real.sqrt n)
      atTop (𝓝 (a+(b-a)*t)) := by
  have rnd : Tendsto (fun n : ℕ => ((⌊t*count r a b n⌋₊:ℝ)-t*count r a b n)/Real.sqrt n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    have one : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
    intro ε ep
    filter_upwards [one.eventually_lt_const ep,eventually_ge_atTop 1] with n tiny hn
    have hp : 0 < Real.sqrt n := by positivity
    have a1 := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg (count r a b n)))
    have a2 := Nat.lt_floor_add_one (t*(count r a b n:ℝ))
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · apply (lt_div_iff₀ hp).mpr
      linarith [(div_lt_iff₀ hp).mp tiny]
    · apply (div_lt_iff₀ hp).mpr
      linarith [mul_pos ep hp]
  have off : Tendsto (fun n : ℕ => (r:ℝ)/Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_grows
  have main := ((cut_limit r a).add (rnd.add ((count_limit h r).const_mul t))).const_mul 4 |>.add off
  convert main using 1
  · ext n; unfold site; push_cast; ring
  · ring
end LatticeRectangleAxis

namespace LatticeMidpointBox
open Real Set Filter MeasureTheory LatticeRectangleAxis LatticeUnitGrid
open LatticeFreeLocalLower LatticeFreeLocalLimit LatticeWordSlacks
open scoped Topology

noncomputable def mass (n : ℕ) (z : Point) := (n:ℝ)*atom (4*n) z
lemma mass_bounds (n : ℕ) (z : Point) : 0 ≤ mass n z ∧ mass n z ≤ 1 := by
  have nn : 0 ≤ atom (4*n) z := by
    rw [← LatticeWallExit.constant (4*n) 0]
    apply LatticeWordExpectation.mono
    intro w _; split <;> norm_num
  have p : 0 ≤ mass n z := mul_nonneg (by positivity) nn
  refine ⟨p,?_⟩
  obtain rfl|np := Nat.eq_zero_or_pos n
  · simp [mass]
  · have c := LatticeFreeDensity.concentration n np z
    change (3*(n:ℝ)+1)*atom (4*n) z ≤ 1 at c
    unfold mass; nlinarith only [c,nn,mul_nonneg (Nat.cast_nonneg n) nn]

noncomputable def gridSite (r : ℤ) (a c : ℝ) (n i j : ℕ) : Point := (site r a n i,site r c n j)
noncomputable def part (r : ℤ) (a b c d : ℝ) (n : ℕ) (dest : Point) : ℝ :=
  ∑ i ∈ Finset.range (count r a b n), ∑ j ∈ Finset.range (count r c d n),
    atom (4*n) (gridSite r a c n i j) * atom (4*n) (dest-gridSite r a c n i j)

noncomputable def integrand (a b c d U V : ℝ) (p : ℝ × ℝ) :=
  let x := a+(b-a)*p.1
  let y := c+(d-c)*p.2
  density x y*density (U-x) (V-y)

theorem coset (r : ℤ) {a b c d U V : ℝ} (ab : a < b) (cd : c < d) (dest : ℕ → Point)
    (per : ∀ᶠ n in atTop, 4 ∣ (dest n).2-(dest n).1)
    (startX : Tendsto (fun n => ((dest n).1:ℝ)/Real.sqrt n) atTop (𝓝 U))
    (startY : Tendsto (fun n => ((dest n).2:ℝ)/Real.sqrt n) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n:ℝ)*part r a b c d n (dest n)) atTop
      (𝓝 (((b-a)/4)*((d-c)/4)*(∫ p in unitSquare, integrand a b c d U V p))) := by
  let w (n i j : ℕ) := mass n (gridSite r a c n i j)*mass n (dest n-gridSite r a c n i j)
  have wb (n i j) : |w n i j| ≤ 1 := by
    obtain ⟨u,v⟩ := mass_bounds n (gridSite r a c n i j)
    obtain ⟨u',v'⟩ := mass_bounds n (dest n-gridSite r a c n i j)
    dsimp only [w]
    rw [abs_of_nonneg (mul_nonneg u u')]
    simpa using mul_le_mul v v' u' zero_le_one
  have conv (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
      Tendsto (fun n => w n ⌊p.1*count r a b n⌋₊ ⌊p.2*count r c d n⌋₊)
        atTop (𝓝 (integrand a b c d U V p)) := by
    let z (n : ℕ) := gridSite r a c n ⌊p.1*count r a b n⌋₊ ⌊p.2*count r c d n⌋₊
    have zx := site_limit ab.le r hp.1.1
    have zy := site_limit cd.le r hp.2.1
    have compatible (n) : 4 ∣ (z n).2-(z n).1 := by
      dsimp [z,gridSite,site]
      exact ⟨(cut r c n+ (⌊p.2*count r c d n⌋₊:ℤ))-(cut r a n+(⌊p.1*count r a b n⌋₊:ℤ)),by ring⟩
    have first := gaussian (i:=fun n => (z n).1) (j:=fun n => (z n).2)
      (Eventually.of_forall compatible) zx zy
    have other : ∀ᶠ n in atTop, 4 ∣ ((dest n).2-(z n).2)-((dest n).1-(z n).1) := by
      filter_upwards [per] with n h
      rw [show ((dest n).2-(z n).2)-((dest n).1-(z n).1) =
        ((dest n).2-(dest n).1)-((z n).2-(z n).1) by abel]
      exact dvd_sub h (compatible n)
    have second := gaussian other (by simpa only [Int.cast_sub,sub_div,z,gridSite,Prod.fst,Prod.snd] using startX.sub zx)
      (by simpa only [Int.cast_sub,sub_div,z,gridSite,Prod.fst,Prod.snd] using startY.sub zy)
    exact first.mul second
  have avg := LatticeGridLimit.average (count_pos ab r) (count_pos cd r) w _ wb conv
  have result := ((count_limit ab.le r).mul (count_limit cd.le r)).mul avg
  apply result.congr'
  filter_upwards [eventually_ge_atTop 1,count_pos ab r,count_pos cd r] with n pos mpos lpos
  have np : Real.sqrt n ≠ 0 := by positivity
  have mp : (count r a b n:ℝ) ≠ 0 := by positivity
  have lp : (count r c d n:ℝ) ≠ 0 := by positivity
  change ((count r a b n:ℝ)/Real.sqrt n*((count r c d n:ℝ)/Real.sqrt n))*
    ((1/(count r a b n:ℝ)*(1/(count r c d n:ℝ)))*_) = _
  rw [show ∑ i ∈ Finset.range (count r a b n), ∑ j ∈ Finset.range (count r c d n), w n i j =
      (n:ℝ)^2 * part r a b c d n (dest n) by
    unfold part; simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; unfold w mass; ring]
  field_simp
  ring_nf
  simp [Real.sq_sqrt (Nat.cast_nonneg n),mul_comm]
end LatticeMidpointBox

namespace LatticeMidpointSites
open LatticeRectangleAxis Set LatticeWordSlacks
open scoped BigOperators

abbrev Index (a b c d : ℝ) (n : ℕ) := Σ r : Fin 4, Fin (count r.val a b n) × Fin (count r.val c d n)
noncomputable def locate {a b c d : ℝ} {n : ℕ} (k : Index a b c d n) : Point :=
  (site k.1.val a n k.2.1.val,site k.1.val c n k.2.2.val)
noncomputable def sites (a b c d : ℝ) (n : ℕ) : Finset Point :=
  Finset.univ.image (locate (a:=a) (b:=b) (c:=c) (d:=d) (n:=n))
theorem unique {a b c d : ℝ} {n : ℕ} : Function.Injective (locate (a:=a) (b:=b) (c:=c) (d:=d) (n:=n)) := by
  rintro ⟨r,i,j⟩ ⟨s,k,l⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [locate,site] at hx hy
  have rs : r = s := by apply Fin.ext; have := r.isLt; have := s.isLt; omega
  subst s
  have ik : i=k := by apply Fin.ext; omega
  have jl : j=l := by apply Fin.ext; omega
  subst k; subst l; rfl

theorem mem_iff {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) {n : ℕ} (hn : 0 < n) (z : Point) :
    z ∈ sites a b c d n ↔
      ((z.1:ℝ)/Real.sqrt n ∈ Ico a b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico c d) ∧ 4 ∣ z.2-z.1 := by
  classical
  constructor
  · intro h
    obtain ⟨⟨r,i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,dx⟩ := (membership ab (r.val:ℤ) hn _).mpr ⟨i.val,i.isLt,rfl⟩
    obtain ⟨y,dy⟩ := (membership cd (r.val:ℤ) hn _).mpr ⟨j.val,j.isLt,rfl⟩
    refine ⟨⟨x,y⟩,?_⟩
    change 4 ∣ site r.val c n j.val-site r.val a n i.val
    have e : site r.val c n j.val-site r.val a n i.val = (site r.val c n j.val-r.val)-(site r.val a n i.val-r.val) := by ring
    rw [e]; exact dvd_sub dy dx
  · rintro ⟨⟨hx,hy⟩,period⟩
    let r : Fin 4 := ⟨(z.1 % 4).toNat,by omega⟩
    have eq : (r.val:ℤ)=z.1%4 := by dsimp [r]; omega
    have dx : 4 ∣ z.1-r.val := by rw [eq]; omega
    have dy : 4 ∣ z.2-r.val := by
      rw [show z.2-(r.val:ℤ)=(z.2-z.1)+(z.1-r.val) by ring]; exact dvd_add period dx
    obtain ⟨i,hi,ix⟩ := (membership ab _ hn _).mp ⟨hx,dx⟩
    obtain ⟨j,hj,jy⟩ := (membership cd _ hn _).mp ⟨hy,dy⟩
    exact Finset.mem_image.mpr ⟨⟨r,⟨i,hi⟩,⟨j,hj⟩⟩,Finset.mem_univ _,Prod.ext ix jy⟩

theorem sum_sites (a b c d : ℝ) (n : ℕ) (f : Point → ℝ) :
    ∑ z ∈ sites a b c d n, f z =
      ∑ r : Fin 4, ∑ i ∈ Finset.range (count r.val a b n), ∑ j ∈ Finset.range (count r.val c d n),
        f (site r.val a n i,site r.val c n j) := by
  classical
  unfold sites
  rw [Finset.sum_image (fun _ _ _ _ e => unique e)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  rw [Fintype.sum_prod_type]
  simp only [locate,← Fin.sum_univ_eq_sum_range]
end LatticeMidpointSites

namespace LatticeBridgeMidpoint
open Filter Real Set MeasureTheory LatticeWordSlacks LatticeWordExpectation LatticeFreeLocalLower
open LatticeFreeLocalLimit LatticeMidpointBox LatticeMidpointSites LatticeUnitGrid
open scoped Topology

noncomputable def joint (a b c d : ℝ) (n : ℕ) (dest : Point) : ℝ :=
  avg (8*n) (fun w => if (let z := shift (w.take (4*n)); (z.1:ℝ)/Real.sqrt n ∈ Ico a b ∧
    (z.2:ℝ)/Real.sqrt n ∈ Ico c d) ∧ shift w=dest then 1 else 0)
private theorem sum_avg {ι : Type*} (k : ℕ) (S : Finset ι) (f : ι → Word → ℝ) :
    avg k (fun w => ∑ i ∈ S, f i w)=∑ i ∈ S, avg k (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]

theorem joint_sum {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) {n : ℕ} (hn : 0 < n) (dest : Point) :
    joint a b c d n dest = ∑ r : Fin 4, part r.val a b c d n dest := by
  classical
  let S := sites a b c d n
  have core : joint a b c d n dest = ∑ z ∈ S, atom (4*n) z * atom (4*n) (dest-z) := by
    unfold joint
    rw [show 8*n=4*n+4*n by omega,append]
    let f (z : Point) (u : Word) := (if shift u=z then 1 else 0:ℝ)*atom (4*n) (dest-z)
    have formula (z : Point) : avg (4*n) (f z)=atom (4*n) z * atom (4*n) (dest-z) := by
      have eq (u : Word) : f z u = atom (4*n) (dest-z)*(if shift u=z then 1 else 0) := mul_comm ..
      rw [show f z = _ from funext eq,scale]
      exact mul_comm ..
    rw [← Finset.sum_congr rfl (fun z (_ : z ∈ S) => formula z),← sum_avg]
    apply le_antisymm <;> apply mono <;> intro u hu
    all_goals
      have per : 4 ∣ (shift u).2-(shift u).1 := by
        refine ⟨(u.count 1:ℤ)-n,?_⟩; dsimp [shift]; have := length_counts u; omega
      have membership := mem_iff ab cd hn (shift u)
      have proj (v : Word) : (u++v).take (4*n)=u := by rw [←hu,List.take_left]
      simp_rw [proj,shift_append]
      by_cases ok : shift u ∈ S
      · have h := (membership.mp ok).1
        have inner (v : Word) : shift u + shift v=dest ↔ shift v=dest-shift u := by
          constructor
          · intro e; rw [←e]; abel
          · intro e; rw [e]; abel
        simp only [h.1,h.2,true_and,inner]
        simpa [f,ok,Finset.sum_ite_eq,atom] using (le_refl (atom (4*n) (dest-shift u)))
      · have fail : ¬((↑(shift u).1:ℝ)/Real.sqrt n ∈ Ico a b ∧
            (↑(shift u).2:ℝ)/Real.sqrt n ∈ Ico c d) := fun h => ok (membership.mpr ⟨h,per⟩)
        simp only [fail,false_and,if_false,LatticeWallExit.constant]
        simp [f,ok,Finset.sum_ite_eq]
  exact core.trans (sum_sites a b c d n _)
theorem limit {a b c d U V : ℝ} (ab : a < b) (cd : c < d) (dest : ℕ → Point)
    (per : ∀ᶠ n in atTop, 4 ∣ (dest n).2-(dest n).1)
    (hx : Tendsto (fun n => ((dest n).1:ℝ)/Real.sqrt n) atTop (𝓝 U))
    (hy : Tendsto (fun n => ((dest n).2:ℝ)/Real.sqrt n) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n:ℝ)*joint a b c d n (dest n)) atTop
      (𝓝 (((b-a)*(d-c)/4)*(∫ p in unitSquare, integrand a b c d U V p))) := by
  have s := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
    (fun r _ => coset (r.val:ℤ) ab cd dest per hx hy)
  have e : (∑ _r : Fin 4, ((b-a)/4)*((d-c)/4)*(∫ p in unitSquare, integrand a b c d U V p)) =
      ((b-a)*(d-c)/4)*(∫ p in unitSquare, integrand a b c d U V p) := by simp; ring
  rw [e] at s
  apply s.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [joint_sum ab.le cd.le (by omega),Finset.mul_sum]
end LatticeBridgeMidpoint

namespace LatticeConditionalMidpoint
open Real Filter Set MeasureTheory LatticeWordSlacks LatticeFreeLocalLower LatticeFreeLocalLimit
open LatticeBridgeMidpoint LatticeMidpointBox LatticeUnitGrid
open scoped Topology

theorem endpoint {U V : ℝ} (dest : ℕ → Point) (per : ∀ᶠ n in atTop, 4 ∣ (dest n).2-(dest n).1)
    (hx : Tendsto (fun n => ((dest n).1:ℝ)/Real.sqrt n) atTop (𝓝 U))
    (hy : Tendsto (fun n => ((dest n).2:ℝ)/Real.sqrt n) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (8*n) (dest n)) atTop
      (𝓝 (density (U/Real.sqrt 2) (V/Real.sqrt 2)/2)) := by
  let φ (n : ℕ) := 2*n
  have mono : StrictMono φ := by intro i j h; dsimp [φ]; omega
  have rescale (i : ℕ → ℤ) (A : ℝ) (lim : Tendsto (fun n => (i n:ℝ)/Real.sqrt n) atTop (𝓝 A)) :
      Tendsto (fun n => (i n:ℝ)/Real.sqrt (φ n)) atTop (𝓝 (A/Real.sqrt 2)) := by
    convert lim.div_const (Real.sqrt 2) using 1
    ext n; dsimp [φ]; push_cast; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),div_div,mul_comm]
  have l := LatticeLatticeSampling.along mono _ _ per (rescale _ _ hx) (rescale _ _ hy)
  apply (l.div_const 2).congr'
  exact Eventually.of_forall (fun n => by dsimp [φ]; rw [show 4*(2*n)=8*n by omega]; push_cast; ring)

noncomputable def bridgeDensity (U V x y : ℝ) :=
  let i := x-U/2
  let j := y-V/2
  Real.exp (-(3*i^2+2*i*j+j^2)/4)/(2*Real.pi*Real.sqrt 2)
theorem square_identity (U V x y : ℝ) :
    density x y*density (U-x) (V-y) =
      (2*density (U/Real.sqrt 2) (V/Real.sqrt 2))*bridgeDensity U V x y := by
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold density bridgeDensity
  dsimp only
  have ex : -(3*x^2+2*x*y+y^2)/8 + -(3*(U-x)^2+2*(U-x)*(V-y)+(V-y)^2)/8 =
      -(3*(U/Real.sqrt 2)^2+2*(U/Real.sqrt 2)*(V/Real.sqrt 2)+(V/Real.sqrt 2)^2)/8+
      -(3*(x-U/2)^2+2*(x-U/2)*(y-V/2)+(y-V/2)^2)/4 := by
    field_simp
    ring_nf
    simp only [sq]
    ring
  have ep := congrArg Real.exp ex
  simp only [Real.exp_add] at ep
  have algebra (A B C D : ℝ) (h : A*B=C*D) :
      (A/(Real.pi*Real.sqrt 2))*(B/(Real.pi*Real.sqrt 2)) =
      (2*(C/(Real.pi*Real.sqrt 2)))*(D/(2*Real.pi*Real.sqrt 2)) := by
    field_simp; linarith only [h]
  exact algebra _ _ _ _ ep

theorem conditioned {a b c d U V : ℝ} (ab : a < b) (cd : c < d) (dest : ℕ → Point)
    (per : ∀ᶠ n in atTop, 4 ∣ (dest n).2-(dest n).1)
    (hx : Tendsto (fun n => ((dest n).1:ℝ)/Real.sqrt n) atTop (𝓝 U))
    (hy : Tendsto (fun n => ((dest n).2:ℝ)/Real.sqrt n) atTop (𝓝 V)) :
    Tendsto (fun n => joint a b c d n (dest n)/atom (8*n) (dest n)) atTop
      (𝓝 ((b-a)*(d-c)*(∫ p in unitSquare,
        bridgeDensity U V (a+(b-a)*p.1) (c+(d-c)*p.2)))) := by
  have pos : 0 < density (U/Real.sqrt 2) (V/Real.sqrt 2) := by unfold density; positivity
  have den : density (U/Real.sqrt 2) (V/Real.sqrt 2)/2 ≠ 0 := by positivity
  have l := (limit ab cd dest per hx hy).div (endpoint dest per hx hy) den
  have id : (∫ p in unitSquare, integrand a b c d U V p) =
      (2*density (U/Real.sqrt 2) (V/Real.sqrt 2))*
      (∫ p in unitSquare, bridgeDensity U V (a+(b-a)*p.1) (c+(d-c)*p.2)) := by
    unfold integrand
    simp_rw [square_identity]
    rw [integral_const_mul]
  rw [id] at l
  have eq (t : ℝ) : (b-a)*(d-c)/4 * (2*density (U/Real.sqrt 2) (V/Real.sqrt 2)*t)/
      (density (U/Real.sqrt 2) (V/Real.sqrt 2)/2) = (b-a)*(d-c)*t := by field_simp; ring
  rw [eq] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change ((n:ℝ)*_)/((n:ℝ)*_) = _
  rw [mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]
end LatticeConditionalMidpoint

namespace LatticeRectangleIntegral
open Set Filter Real MeasureTheory LatticeWordSlacks LatticeRectangleAxis LatticeMidpointSites
open LatticeMidpointBox LatticeUnitGrid
open scoped Topology

structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d
def Box.area (B : Box) : ℝ := (B.b-B.a)*(B.d-B.c)
def Box.atPoint (B : Box) (p : ℝ × ℝ) := (B.a+(B.b-B.a)*p.1,B.c+(B.d-B.c)*p.2)
noncomputable def Box.grid (B : Box) (n : ℕ) := sites B.a B.b B.c B.d n
def compatible (z : Point) := 4 ∣ z.2-z.1
def converges (z : ℕ → Point) (Z : ℝ × ℝ) :=
  (∀ᶠ n in atTop, compatible (z n)) ∧
    Tendsto (fun n => ((z n).1:ℝ)/Real.sqrt n) atTop (𝓝 Z.1) ∧
    Tendsto (fun n => ((z n).2:ℝ)/Real.sqrt n) atTop (𝓝 Z.2)
theorem integrate (B : Box) (w : ℕ → Point → ℝ) (f : ℝ × ℝ → ℝ)
    (bounded : ∀ n z, |w n z| ≤ 1)
    (seq : ∀ (z : ℕ → Point) (Z : ℝ × ℝ), converges z Z → Tendsto (fun n => w n (z n)) atTop (𝓝 (f Z))) :
    Tendsto (fun n : ℕ => (1/(n:ℝ))*∑ z ∈ B.grid n, w n z) atTop
      (𝓝 ((B.area/4)*(∫ p in unitSquare, f (B.atPoint p)))) := by
  let P (r : ℤ) (n : ℕ) := ∑ i ∈ Finset.range (count r B.a B.b n), ∑ j ∈ Finset.range (count r B.c B.d n),
    w n (gridSite r B.a B.c n i j)
  have each (r : ℤ) : Tendsto (fun n : ℕ => (1/(n:ℝ))*P r n) atTop
      (𝓝 (((B.b-B.a)/4)*((B.d-B.c)/4)*(∫ p in unitSquare, f (B.atPoint p)))) := by
    have avg := LatticeGridLimit.average (count_pos B.ab r) (count_pos B.cd r)
      (fun n i j => w n (gridSite r B.a B.c n i j)) (fun p => f (B.atPoint p))
      (fun n i j => bounded ..) (by
        intro p hp
        apply seq
        refine ⟨Eventually.of_forall (fun n => ?_),site_limit B.ab.le r hp.1.1,site_limit B.cd.le r hp.2.1⟩
        dsimp [compatible,gridSite,site]
        exact ⟨(cut r B.c n+ (⌊p.2*count r B.c B.d n⌋₊:ℤ))-(cut r B.a n+(⌊p.1*count r B.a B.b n⌋₊:ℤ)),by ring⟩)
    apply (((count_limit B.ab.le r).mul (count_limit B.cd.le r)).mul avg).congr'
    filter_upwards [eventually_ge_atTop 1,count_pos B.ab r,count_pos B.cd r] with n hn hp hq
    change ((count r B.a B.b n:ℝ)/Real.sqrt n*((count r B.c B.d n:ℝ)/Real.sqrt n))*
      ((1/(count r B.a B.b n:ℝ)*(1/(count r B.c B.d n:ℝ)))*P r n) = _
    have m : (count r B.a B.b n:ℝ) ≠ 0 := by positivity
    have l : (count r B.c B.d n:ℝ) ≠ 0 := by positivity
    have s : Real.sqrt n ≠ 0 := by positivity
    have np : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring_nf
    simp [Real.sq_sqrt (Nat.cast_nonneg n),mul_comm]
  have lim := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun r _ => each (r.val:ℤ))
  have e : (∑ _r : Fin 4, ((B.b-B.a)/4)*((B.d-B.c)/4)*(∫ p in unitSquare, f (B.atPoint p))) =
      B.area/4*(∫ p in unitSquare, f (B.atPoint p)) := by simp [Box.area]; ring
  rw [e] at lim
  apply lim.congr'
  filter_upwards with n
  change (∑ r : Fin 4, (1/(n:ℝ))*P r.val n) = (1/(n:ℝ))*∑ z ∈ sites B.a B.b B.c B.d n, w n z
  rw [sum_sites,Finset.mul_sum]; rfl
end LatticeRectangleIntegral

namespace LatticeGaussianSkeleton
open Real Filter Set MeasureTheory LatticeWordSlacks LatticeWordExpectation
open LatticeFreeLocalLower LatticeFreeLocalLimit LatticeRectangleIntegral LatticeUnitGrid
open scoped Topology

noncomputable def kernel (n : ℕ) : List Box → Point → Point → ℝ
  | [], x,y => atom (4*n) (y-x)
  | B::bs, x,y => ∑ z ∈ B.grid n, atom (4*n) (z-x)*kernel n bs z y
noncomputable def gaussianKernel : List Box → ℝ × ℝ → ℝ × ℝ → ℝ
  | [], X,Y => density (Y.1-X.1) (Y.2-X.2)
  | B::bs, X,Y => B.area/4*∫ p in unitSquare,
      density ((B.atPoint p).1-X.1) ((B.atPoint p).2-X.2)*gaussianKernel bs (B.atPoint p) Y

theorem row (n : ℕ) (x : Point) (S : Finset Point) :
    ∑ z ∈ S, atom n (z-x) ≤ 1 := by
  classical
  have sum_avg {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
      avg k (fun w => ∑ i ∈ s, f i w)=∑ i ∈ s, avg k (f i) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]
  unfold atom
  rw [← sum_avg n S (fun z w => if shift w=z-x then (1:ℝ) else 0)]
  calc
    _ ≤ avg n (fun _ => 1) := ?_
    _ = 1 := LatticeWallExit.constant n 1
  apply mono
  intro w _
  have eq (z : Point) : shift w=z-x ↔ x+shift w=z := by constructor <;> intro h
                                                        · rw [h]; abel
                                                        · rw [←h]; abel
  simp_rw [eq]
  simp only [Finset.sum_ite_eq,Finset.sum_const_zero]
  split <;> norm_num

lemma atom_nn (n : ℕ) (z : Point) : 0 ≤ atom n z := by
  rw [←LatticeWallExit.constant n 0]
  apply mono
  intro w _; split <;> norm_num
lemma nn (n : ℕ) (bs : List Box) (x y : Point) : 0 ≤ kernel n bs x y := by
  induction bs generalizing x with
  | nil => exact atom_nn .. 
  | cons B bs ih => exact Finset.sum_nonneg (fun z _ => mul_nonneg (atom_nn ..) (ih z))

theorem bound (n : ℕ) (bs : List Box) (x y : Point) : (n:ℝ)*kernel n bs x y ≤ 1 := by
  induction bs generalizing x with
  | nil => exact (LatticeMidpointBox.mass_bounds n (y-x)).2
  | cons B bs ih =>
    rw [kernel,Finset.mul_sum]
    apply le_trans _ (row (4*n) x (B.grid n))
    apply Finset.sum_le_sum
    intro z _
    calc
      _ = atom (4*n) (z-x)*((n:ℝ)*kernel n bs z y) := by ring
      _ ≤ atom (4*n) (z-x)*1 := mul_le_mul_of_nonneg_left (ih z) (atom_nn ..)
      _ = _ := mul_one _

lemma displacement {x y : ℕ → Point} {X Y : ℝ × ℝ} (hx : converges x X) (hy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*atom (4*n) (y n-x n)) atTop
      (𝓝 (density (Y.1-X.1) (Y.2-X.2))) := by
  apply gaussian
  · filter_upwards [hx.1,hy.1] with n h k
    change 4 ∣ ((y n).2-(x n).2)-((y n).1-(x n).1)
    rw [show ((y n).2-(x n).2)-((y n).1-(x n).1) = ((y n).2-(y n).1)-((x n).2-(x n).1) by abel]
    exact dvd_sub k h
  · simpa only [Prod.fst_sub,Int.cast_sub,sub_div] using hy.2.1.sub hx.2.1
  · simpa only [Prod.snd_sub,Int.cast_sub,sub_div] using hy.2.2.sub hx.2.2

theorem finite_mesh (bs : List Box) (x y : ℕ → Point) (X Y : ℝ × ℝ)
    (hx : converges x X) (hy : converges y Y) :
    Tendsto (fun n : ℕ => (n:ℝ)*kernel n bs (x n) (y n)) atTop (𝓝 (gaussianKernel bs X Y)) := by
  induction bs generalizing x X with
  | nil => exact displacement hx hy
  | cons B bs ih =>
    let w (n : ℕ) (z : Point) := ((n:ℝ)*atom (4*n) (z-x n))*((n:ℝ)*kernel n bs z (y n))
    have h := integrate B w (fun Z => density (Z.1-X.1) (Z.2-X.2)*gaussianKernel bs Z Y) (by
      intro n z
      have ⟨h0,h1⟩ := LatticeMidpointBox.mass_bounds n (z-x n)
      unfold LatticeMidpointBox.mass at h0 h1
      have h2 := mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (nn n bs z (y n))
      dsimp only [w]
      rw [abs_of_nonneg (mul_nonneg h0 h2)]
      simpa using mul_le_mul h1 (bound n bs z (y n)) h2 zero_le_one)
      (fun z Z hz => (displacement hx hz).mul (ih z Z hz))
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (n:ℝ) ≠ 0 := by positivity
    change 1/(n:ℝ)*_ = (n:ℝ)*kernel n (B::bs) (x n) (y n)
    rw [kernel,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [w]; field_simp <;> ring
end LatticeGaussianSkeleton

namespace LatticeSkeletonEvents
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeWordSlacks LatticeWordExpectation
open LatticeFreeLocalLower Set

def visits (n : ℕ) : List Box → Point → Word → Prop
  | [],_,_ => True
  | B::bs,x,w =>
    let z := x+shift (w.take (4*n))
    ((z.1:ℝ)/Real.sqrt n ∈ Ico B.a B.b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico B.c B.d) ∧
      visits n bs z (w.drop (4*n))

noncomputable def event (n : ℕ) (bs : List Box) (x y : Point) (w : Word) : ℝ := by
  classical exact if visits n bs x w ∧ x+shift w=y then 1 else 0
lemma period {n : ℕ} (u : Word) (len : u.length=4*n) : compatible (shift u) := by
  refine ⟨(u.count 1:ℤ)-n,?_⟩; dsimp [shift]; have := length_counts u; omega
lemma compatible_add {x z : Point} (hx : compatible x) (hz : compatible z) : compatible (x+z) := by
  change 4 ∣ (x.2+z.2)-(x.1+z.1)
  rw [show (x.2+z.2)-(x.1+z.1)=(x.2-x.1)+(z.2-z.1) by abel]
  exact dvd_add hx hz

private theorem sum_avg {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
    avg k (fun w => ∑ i ∈ s, f i w)=∑ i ∈ s, avg k (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]

theorem probability {n : ℕ} (hn : 0 < n) (bs : List Box) (x y : Point) (hx : compatible x) :
    avg ((bs.length+1)*(4*n)) (event n bs x y)=kernel n bs x y := by
  classical
  induction bs generalizing x with
  | nil =>
    simp only [List.length_nil,zero_add,one_mul,kernel,atom]
    congr 1
    funext w
    have iff : x+shift w=y ↔ shift w=y-x := by
      constructor
      · intro h; rw [←h]; abel
      · intro h; rw [h]; abel
    simp [event,visits,iff]
  | cons B bs ih =>
    let k := (bs.length+1)*(4*n)
    rw [show ((B::bs).length+1)*(4*n)=4*n+k by dsimp [k]; ring,append,kernel]
    let f (z : Point) (u : Word) := (if x+shift u=z then 1 else 0:ℝ)*kernel n bs z y
    have formula (z : Point) : avg (4*n) (f z)=atom (4*n) (z-x)*kernel n bs z y := by
      have eq (u : Word) : f z u=kernel n bs z y*(if shift u=z-x then 1 else 0) := by
        have equiv : x+shift u=z ↔ shift u=z-x := by
          constructor
          · intro h; rw [←h]; abel
          · intro h; rw [h]; abel
        simp only [f,equiv,mul_comm]
      rw [show f z = _ from funext eq,scale]; exact mul_comm ..
    rw [← Finset.sum_congr rfl (fun z (_ : z ∈ B.grid n) => formula z),←sum_avg]
    apply le_antisymm <;> apply mono <;> intro u hu
    all_goals
      let z := x+shift u
      have hz : compatible z := compatible_add hx (period u hu)
      have mem := LatticeMidpointSites.mem_iff B.ab.le B.cd.le hn z
      have cut (v : Word) : (u++v).take (4*n)=u := by rw [←hu,List.take_left]
      have drop (v : Word) : (u++v).drop (4*n)=v := by rw [←hu,List.drop_left]
      have pt (v : Word) : event n (B::bs) x y (u++v) =
          if z ∈ B.grid n then event n bs z y v else 0 := by
        by_cases ok : z ∈ B.grid n
        · obtain ⟨⟨a,b⟩,_⟩ := mem.mp ok
          simp only [event,visits,cut,drop,shift_append,←add_assoc,show x+shift u=z from rfl,a,b,true_and,if_pos ok]
        · have fail : ¬((z.1:ℝ)/Real.sqrt n ∈ Ico B.a B.b ∧ (z.2:ℝ)/Real.sqrt n ∈ Ico B.c B.d) :=
            fun p => ok (mem.mpr ⟨p,hz⟩)
          simp only [event,visits,cut,drop,show x+shift u=z from rfl,fail,false_and,if_false,if_neg ok]
      simp_rw [pt]
      by_cases ok : z ∈ B.grid n
      · simp only [if_pos ok]; rw [show avg k (event n bs z y) = _ from ih z hz]
        simp [f,show x+shift u=z from rfl,ok]
      · simp only [if_neg ok,LatticeWallExit.constant]
        simp [f,show x+shift u=z from rfl,ok]
end LatticeSkeletonEvents

namespace LatticeSkeletonWallError
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeWordSlacks LatticeDualKernel LatticeFreeLocalLower
open Finset Real

theorem atom_column (t : ℕ) (y : Point) (S : Finset Point) : ∑ x ∈ S, atom t (y-x) ≤ 1 := by
  have h := row t (-y) (S.image (fun z => -z))
  rw [sum_image (fun _ _ _ _ e => neg_injective e)] at h
  simpa only [sub_neg_eq_add,neg_add_eq_sub] using h

theorem column (n : ℕ) (bs : List Box) (y : Point) (S : Finset Point) : ∑ x ∈ S, kernel n bs x y ≤ 1 := by
  induction bs generalizing S with
  | nil => exact atom_column .. 
  | cons B bs ih =>
    simp only [kernel]; rw [sum_comm]
    apply le_trans _ (ih (B.grid n))
    apply sum_le_sum
    intro z hz
    rw [←Finset.sum_mul]
    simpa using mul_le_mul_of_nonneg_right (atom_column (4*n) z S) (nn n bs z y)

noncomputable def killed (n : ℕ) : List Box → Point → Point → ℝ
  | [], x,y => transition false x y (4*n)
  | B::bs, x,y => ∑ z ∈ B.grid n, transition false x z (4*n)*killed n bs z y
lemma step_nn (n : ℕ) (x y : Point) : 0 ≤ transition false x y (4*n) := by
  rw [forward,←LatticeWallExit.constant (4*n) 0]
  apply LatticeWordExpectation.mono
  intro w _; unfold LatticeBridgeSplit.kept; split <;> norm_num
lemma sandwich (n : ℕ) (bs : List Box) (x y : Point) :
    0 ≤ killed n bs x y ∧ killed n bs x y ≤ kernel n bs x y := by
  induction bs generalizing x with
  | nil => exact ⟨step_nn ..,LatticeGaussianInterior.dominated ..⟩
  | cons B bs ih =>
    exact ⟨sum_nonneg (fun z _ => mul_nonneg (step_nn ..) (ih z).1),
      sum_le_sum (fun z _ => mul_le_mul (LatticeGaussianInterior.dominated ..) (ih z).2 (ih z).1 (atom_nn ..))⟩

def margin (s : ℝ) (x : Point) := s ≤ (x.1:ℝ) ∧ s ≤ (x.2:ℝ)

theorem error_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*n)
    (bs : List Box) (x y : Point) (hx : margin s x) (hy : margin s y)
    (inside : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin s z) :
    (n:ℝ)*(kernel n bs x y-killed n bs x y) ≤ ((bs.length:ℝ)+1)*(4*Real.exp (-s^2/(64*n))) := by
  let e := 4*Real.exp (-s^2/(64*n))
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have localErr {i j : Point} (hi : margin s i) (hj : margin s j) :
      (n:ℝ)*(atom (4*n) (j-i)-transition false i j (4*n)) ≤ e :=
    LatticeBridgeExitTail.bridge hn hs small i j hi.1 hi.2 hj.1 hj.2
  induction bs generalizing x with
  | nil => simpa only [kernel,killed,List.length_nil,Nat.cast_zero,zero_add,one_mul] using localErr hx hy
  | cons B bs ih =>
    let c := ((bs.length:ℝ)+1)*e
    have cp : 0 ≤ c := mul_nonneg (by positivity) ep
    have cost (z : Point) (hz : z ∈ B.grid n) :
        (n:ℝ)*(atom (4*n) (z-x)*kernel n bs z y-transition false x z (4*n)*killed n bs z y) ≤
          e*kernel n bs z y+atom (4*n) (z-x)*c := by
      have room := inside B (by simp) z hz
      have first := mul_le_mul_of_nonneg_right (localErr hx room) (nn n bs z y)
      have second := mul_le_mul_of_nonneg_left (ih z room (fun b hb => inside b (by simp [hb]))) (step_nn n x z)
      have upper := mul_le_mul_of_nonneg_right (LatticeGaussianInterior.dominated n x z) cp
      dsimp only [c,e] at *
      linarith only [first,second,upper]
    have all := sum_le_sum cost
    rw [sum_add_distrib,←sum_mul] at all
    have left := mul_le_mul_of_nonneg_left (column n bs y (B.grid n)) ep
    have right := mul_le_mul_of_nonneg_right (row (4*n) x (B.grid n)) cp
    simp only [mul_sum] at left
    simp only [killed,kernel,←sum_sub_distrib,mul_sum,List.length_cons,Nat.cast_add,Nat.cast_one]
    dsimp only [c,e] at *
    linarith only [all,left,right]
end LatticeSkeletonWallError

namespace LatticeMeshLower
open Real Filter MeasureTheory LatticeWordSlacks LatticeWordExpectation LatticeDualKernel
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeSkeletonWallError
open scoped Topology

theorem compose (x y : Point) (t k : ℕ) (S : Finset Point) :
    ∑ z ∈ S, transition false x z t*transition false z y k ≤ transition false x y (t+k) := by
  classical
  let f (z : Point) (u : Word) := LatticeBridgeSplit.kept x (z-x) u * transition false z y k
  have coeff (z : Point) : avg t (f z) = transition false x z t*transition false z y k := by
    have eq (u : Word) : f z u = transition false z y k*LatticeBridgeSplit.kept x (z-x) u := mul_comm ..
    rw [show f z = _ from funext eq,scale,← forward]; exact mul_comm ..
  have swap (l : ℕ) (g : Point → Word → ℝ) : avg l (fun u => ∑ z ∈ S, g z u)=∑ z ∈ S, avg l (g z) := by
    induction l generalizing g with
    | zero => rfl
    | succ l ih => simp only [avg,ih,Finset.sum_add_distrib,Finset.sum_div]
  rw [← Finset.sum_congr rfl (fun z (_ : z ∈ S) => coeff z),←swap,forward,append]
  apply mono
  intro u _
  let z := x+shift u
  have eq (q : Point) : shift u=q-x ↔ z=q := by
    constructor
    · intro e; dsimp [z]; rw [e]; abel
    · rintro rfl; dsimp [z]; abel
  by_cases ok : legal x u
  · simp only [f,LatticeBridgeSplit.kept,ok,true_and,eq]
    have cond (v : Word) : legal x (u++v) ∧ shift (u++v)=y-x ↔ legal z v ∧ shift v=y-z := by
      rw [legal_append,shift_append]
      have e : shift u+shift v=y-x ↔ shift v=y-z := by
        dsimp [z]
        constructor
        · intro h; linear_combination (norm := abel) h
        · intro h; linear_combination (norm := abel) h
      simp [ok,e,z]
    simp only [cond]
    by_cases h : z ∈ S
    · simp [h,forward]; exact le_rfl
    · simp [h]; conv_lhs => rw [← LatticeWallExit.constant k 0]
      apply mono; intro v _; split <;> norm_num
  · simp only [f,LatticeBridgeSplit.kept,ok,false_and,if_false,zero_mul,Finset.sum_const_zero]
    conv_lhs => rw [← LatticeWallExit.constant k 0]
    apply mono; intro v _; split <;> norm_num

theorem below (n : ℕ) (bs : List Box) (x y : Point) : killed n bs x y ≤ transition false x y ((bs.length+1)*(4*n)) := by
  induction bs generalizing x with
  | nil => simp [killed]
  | cons B bs ih =>
    rw [show ((B::bs).length+1)*(4*n)=4*n+(bs.length+1)*(4*n) by simp; ring,killed]
    apply le_trans _ (compose x y _ _ (B.grid n))
    exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z) (step_nn ..))

theorem lower {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*n)
    (bs : List Box) (x y : Point) (hx : margin s x) (hy : margin s y)
    (inside : ∀ B ∈ bs, ∀ z ∈ B.grid n, margin s z) :
    (n:ℝ)*kernel n bs x y-((bs.length:ℝ)+1)*(4*Real.exp (-s^2/(64*n))) ≤
      (n:ℝ)*transition false x y ((bs.length+1)*(4*n)) := by
  linarith only [error_bound hn hs small bs x y hx hy inside,
    mul_le_mul_of_nonneg_left (below n bs x y) (Nat.cast_nonneg n (α:=ℝ))]
end LatticeMeshLower

namespace LatticeMeshUpper
open Real Set LatticeWordSlacks LatticeWordExpectation LatticeWordSurvival LatticeDualKernel LatticeFreeLocalLower
open LatticeRectangleIntegral LatticeGaussianSkeleton LatticeSkeletonWallError LatticeSkeletonEvents
open LatticeDomainKernel (safe)

def box (M : ℝ) (h : 0 < M) : Box := ⟨0,M,0,M,h,h⟩
def bounded (H : ℤ) (z : Point) := 0 ≤ z.1 ∧ z.1 ≤ H ∧ 0 ≤ z.2 ∧ z.2 ≤ H
lemma suffix (A : Point → Prop) (x : Point) (u v : Word) (h : safe A x (u++v)) :
    safe A (x+shift u) v := by
  intro k hk
  have p := h (u.length+k) (by simp [hk])
  simpa only [List.take_append,List.take_of_length_le (show u.length ≤ u.length+k by omega),
    Nat.add_sub_cancel_left,shift_append,add_assoc] using p
lemma in_boxes {n : ℕ} (hn : 0 < n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x : Point) (w : Word) (h : safe (bounded H) x w) :
    visits n (List.replicate q (box M mp)) x w := by
  induction q generalizing x w with
  | zero => trivial
  | succ q ih =>
    rw [List.replicate_succ,visits]
    let u := w.take (4*n)
    let v := w.drop (4*n)
    have split : u++v=w := List.take_append_drop .. 
    have hh : safe (bounded H) x (u++v) := split.symm ▸ h
    have g := hh u.length (by simp)
    rw [List.take_left] at g
    have rp : 0 < Real.sqrt n := by positivity
    have coord {t : ℤ} (p : 0 ≤ t) (up : t ≤ H) : (t:ℝ)/Real.sqrt n ∈ Ico 0 M :=
      ⟨div_nonneg (by exact_mod_cast p) rp.le,(div_lt_iff₀ rp).2 ((by exact_mod_cast up : (t:ℝ) ≤ H).trans_lt cap)⟩
    exact ⟨⟨coord g.1 g.2.1,coord g.2.2.1 g.2.2.2⟩,ih _ _ (suffix _ x u v hh)⟩
private theorem add_avg (t : ℕ) (f g : Word → ℝ) :
    avg t (fun w => f w+g w)=avg t f+avg t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [avg,ih]; ring

theorem cap_loss {n : ℕ} (hn : 0 < n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x y : Point) (hx : compatible x) :
    transition false x y ((q+1)*(4*n)) + transition false ((H,H)-y) ((H,H)-x) ((q+1)*(4*n)) ≤
      kernel n (List.replicate q (box M mp)) x y + atom ((q+1)*(4*n)) (y-x) := by
  classical
  let bs := List.replicate q (box M mp)
  have len : bs.length=q := List.length_replicate
  have e := probability hn bs x y hx
  rw [len] at e
  rw [← e,←dual ((H,H)-x) ((H,H)-y),forward x y,transition,atom,←add_avg,←add_avg]
  apply mono
  intro w _
  have endp : x+shift w=y ↔ shift w=y-x := by
    constructor
    · intro h; rw [←h]; abel
    · intro h; rw [h]; abel
  have rev : walkEnd true ((H,H)-x) w=(H,H)-y ↔ shift w=y-x := by
    change (H,H)-x-shift w=(H,H)-y ↔ _
    constructor <;> intro h <;> linear_combination (norm := abel) -h
  have both (l : legal x w) (u : admits true ((H,H)-x) w) : visits n bs x w := by
    apply in_boxes hn mp cap
    intro j hj
    obtain ⟨a,b⟩ := l j hj
    obtain ⟨c,d⟩ := u j hj
    change 0 ≤ H-x.1-(shift (w.take j)).1 at c
    change 0 ≤ H-x.2-(shift (w.take j)).2 at d
    exact ⟨a,by dsimp; omega,b,by dsimp; omega⟩
  unfold LatticeBridgeSplit.kept event
  simp only [rev,endp]
  split_ifs <;> norm_num <;> tauto

theorem upper {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (mp : 0 < M) {H : ℤ} (cap : (H:ℝ) < M*Real.sqrt n)
    (q : ℕ) (x y : Point) (hx : compatible x) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 4*((q+1)*n:ℕ))
    (start : margin s ((H,H)-x)) (stop : margin s ((H,H)-y)) :
    (((q+1)*n:ℕ):ℝ)*(transition false x y ((q+1)*(4*n))-kernel n (List.replicate q (box M mp)) x y)
      ≤ 4*Real.exp (-s^2/(64*((q+1)*n:ℕ))) := by
  have identity : (q+1)*(4*n)=4*((q+1)*n) := by ring
  have err := LatticeBridgeExitTail.bridge (m:=(q+1)*n) (by nlinarith) hs small ((H,H)-y) ((H,H)-x) stop.1 stop.2 start.1 start.2
  rw [show (H,H)-x-((H,H)-y)=y-x by abel,←identity] at err
  have loss := cap_loss (by omega : 0 < n) mp cap q x y hx
  linarith only [err,mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg ((q+1)*n) (α:=ℝ))]
end LatticeMeshUpper

#print axioms LatticeUniformGaussian.compact_box

#print axioms LatticeConditionalMidpoint.conditioned

#print axioms LatticeGaussianSkeleton.finite_mesh

#print axioms LatticeSkeletonEvents.probability

#print axioms LatticeSkeletonWallError.error_bound

#print axioms LatticeMeshLower.lower

#print axioms LatticeMeshUpper.upper
