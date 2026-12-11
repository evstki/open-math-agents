import OMAStatements.S_mo_224081
-- Credit: @evstki

namespace OMA.P_mo_224081

open OMA.S_mo_224081
open scoped TensorProduct nonZeroDivisors

private def HasComplement (R : Type*) [NonUnitalRing R] : Prop :=
  ∃ S : NonUnitalSubring R,
    (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
    ∃ n : ℕ, 0 < n ∧ ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, n • r = s + t

section Nil

variable {R A : Type*} [NonUnitalRing R] [NonUnitalRing A]

private theorem map_iterate_mul (f : R →ₙ+* A) (x : R) (k : ℕ) :
    f ((x * ·)^[k] x) = (f x * ·)^[k] (f x) :=
  (show Function.Semiconj f (x * ·) (f x * ·) from map_mul f x).iterate_right k x

private theorem nil_of_injective (f : R →ₙ+* A) (hf : Function.Injective f)
    {x : R} (h : IsNilElem (f x)) : IsNilElem x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hf (by rw [map_iterate_mul, hk, map_zero])⟩

private theorem nilRadical_comap (f : R →ₙ+* A) (hf : Function.Injective f)
    {x : R} (hx : f x ∈ nilRadical A) : x ∈ nilRadical R := by
  obtain ⟨I, hx, hI⟩ := hx
  exact ⟨I.comap f, (TwoSidedIdeal.mem_comap f).mpr hx,
    fun _ hy => nil_of_injective f hf (hI _ ((TwoSidedIdeal.mem_comap f).mp hy))⟩

private theorem nil_map (f : R →ₙ+* A) {x : R} (h : IsNilElem x) : IsNilElem (f x) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← map_iterate_mul, hk, map_zero]⟩

private theorem complement_of_equiv (e : R ≃+* A) (h : HasComplement A) : HasComplement R := by
  obtain ⟨S, hS, n, hn, H⟩ := h
  refine ⟨S.comap e, ?_, n, hn, ?_⟩
  · intro x hx hxN
    apply e.injective
    rw [map_zero]
    apply hS _ hx
    apply nilRadical_comap e.symm.toNonUnitalRingHom e.symm.injective
    simpa using hxN
  · intro r
    obtain ⟨s, hs, t, ht, he⟩ := H (e r)
    refine ⟨e.symm s, ?_, e.symm t, ?_, ?_⟩
    · simpa only [NonUnitalSubring.mem_comap, e.apply_symm_apply] using hs
    · apply nilRadical_comap e.toNonUnitalRingHom e.injective
      simpa using ht
    · simpa using congrArg e.symm he

end Nil

section Unitization

variable {R : Type*} [NonUnitalRing R]

private abbrev inclusion (R : Type*) [NonUnitalRing R] : R →ₙ+* Unitization ℤ R :=
  (Unitization.inrNonUnitalAlgHom ℤ R : R →ₙ+* Unitization ℤ R)

private theorem unitization_radical {x : R} (hx : x ∈ nilRadical R) :
    inclusion R x ∈ nilRadical (Unitization ℤ R) := by
  obtain ⟨I, hx, hI⟩ := hx
  let C : Set (Unitization ℤ R) := {y | y.fst = 0 ∧ y.snd ∈ I}
  let J := TwoSidedIdeal.mk' C
    (show (0 : ℤ) = 0 ∧ (0 : R) ∈ I from ⟨rfl, I.zero_mem⟩)
    (fun hx hy => ⟨by simp [hx.1, hy.1], I.add_mem hx.2 hy.2⟩)
    (fun hx => ⟨by simp [hx.1], I.neg_mem hx.2⟩)
    (fun {x y} hy => by
      refine ⟨by simp [Unitization.fst_mul, hy.1], ?_⟩
      simp only [Unitization.snd_mul, hy.1, zero_smul, add_zero]
      exact I.add_mem (I.zsmul_mem _ hy.2) (I.mul_mem_left _ _ hy.2))
    (fun {x y} hx => by
      refine ⟨by simp [Unitization.fst_mul, hx.1], ?_⟩
      simp only [Unitization.snd_mul, hx.1, zero_smul, zero_add]
      exact I.add_mem (I.zsmul_mem _ hx.2) (I.mul_mem_right _ _ hx.2))
  refine ⟨J, (TwoSidedIdeal.mem_mk' ..).mpr ⟨rfl, hx⟩, ?_⟩
  intro y hy
  obtain ⟨h0, hyI⟩ := (TwoSidedIdeal.mem_mk' ..).mp hy
  have he : inclusion R y.snd = y := Unitization.ext h0.symm rfl
  have hn := nil_map (A := Unitization ℤ R) (inclusion R) (hI _ hyI)
  rwa [he] at hn

private theorem radical_fst {y : Unitization ℤ R}
    (hy : y ∈ nilRadical (Unitization ℤ R)) : y.fst = 0 := by
  obtain ⟨I, hy, hI⟩ := hy
  obtain ⟨k, hk⟩ := hI y hy
  rw [mul_left_iterate_apply, ← pow_succ] at hk
  let f : Unitization ℤ R →+* ℤ := (Unitization.fstHom ℤ R).toRingHom
  have h : (f y) ^ (k + 1) = 0 := (map_pow f _ _).symm.trans ((congrArg f hk).trans f.map_zero)
  exact eq_zero_of_pow_eq_zero h

/-- The integer coordinate of every element of the radical is zero, so both summands
    of a decomposition of an element of the original ring lie in that ring. -/
private theorem of_unitization (h : HasComplement (Unitization ℤ R)) : HasComplement R := by
  obtain ⟨S, hS, n, hn, H⟩ := h
  refine ⟨S.comap (inclusion R), ?_, n, hn, ?_⟩
  · intro x hx hxN
    exact Unitization.inr_injective ((hS _ hx (unitization_radical hxN)).trans (map_zero (inclusion R)).symm)
  · intro r
    obtain ⟨s, hs, t, ht, he⟩ := H (inclusion R r)
    have ht0 := radical_fst ht
    have hs0 : s.fst = 0 := by
      have hh := congrArg (fun y : Unitization ℤ R => y.fst) he
      change n • (0 : ℤ) = s.fst + t.fst at hh
      simpa [ht0] using hh.symm
    have hs' : inclusion R s.snd = s := Unitization.ext hs0.symm rfl
    have ht' : inclusion R t.snd = t := Unitization.ext ht0.symm rfl
    have htN : inclusion R t.snd ∈ nilRadical _ := ht'.symm ▸ ht
    refine ⟨s.snd, ?_, t.snd, nilRadical_comap (A := Unitization ℤ R) (inclusion R) Unitization.inr_injective htN, ?_⟩
    · exact show inclusion R s.snd ∈ S from hs'.symm ▸ hs
    · exact congrArg (fun y : Unitization ℤ R => y.snd) he

end Unitization

section Rationalization

variable (R : Type*) [NonUnitalRing R]

private def rationalMap : R →ₙ+* ℚ ⊗[ℤ] R where
  __ := (TensorProduct.mk ℤ ℚ R 1).toAddMonoidHom
  map_mul' x y := by
    change 1 ⊗ₜ[ℤ] (x * y) = (1 ⊗ₜ[ℤ] x) * ((1 : ℚ) ⊗ₜ[ℤ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem rationalMap_injective
    (ht : ∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0) :
    Function.Injective (rationalMap R) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ (TensorProduct.mk ℤ ℚ R 1)).1 hx
  exact (ht s x hs).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp s.property)

private theorem rational_finite (hr : Module.rank ℤ R < Cardinal.aleph0) :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] R) := by
  apply Module.rank_lt_aleph0_iff.mp
  exact (IsFractionRing.rank_right_eq ℤ ℚ _).trans_lt
    ((IsLocalizedModule.rank_eq ℤ⁰ le_rfl (TensorProduct.mk ℤ ℚ R 1)).trans_lt hr)

private theorem rational_clear (a : ℚ ⊗[ℤ] R) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : R, (rationalMap R) x = n • a := by
  obtain ⟨s, x, hx⟩ := IsLocalizedModule.exists_integer_multiple ℤ⁰
    (TensorProduct.mk ℤ ℚ R 1) a
  have hs : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  change rationalMap R x = (s : ℤ) • a at hx
  cases h : (s : ℤ) with
  | ofNat n =>
    exact ⟨n, Nat.pos_of_ne_zero (fun hn => hs (by simp [h, hn])), x, by simpa [h] using hx⟩
  | negSucc n =>
    exact ⟨n + 1, by omega, -x, by simpa [h] using congrArg Neg.neg hx⟩

private theorem reduce_universe
    (H : ∀ (T : Type) [NonUnitalRing T],
      (∀ (n : ℤ) (x : T), n • x = 0 → n = 0 ∨ x = 0) →
      Module.rank ℤ T < Cardinal.aleph0 → HasComplement T)
    (ht : ∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0)
    (hr : Module.rank ℤ R < Cardinal.aleph0) : HasComplement R := by
  have := rational_finite R hr
  have : Countable (ℚ ⊗[ℤ] R) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable R := (rationalMap_injective R ht).countable
  let e := Shrink.ringEquiv.{0} R
  apply complement_of_equiv e.symm
  apply H
  · intro n x hx
    have hh := ht n (e x) (by simpa using congrArg e hx)
    exact hh.imp_right (fun he => e.injective (he.trans (map_zero e).symm))
  · have hh := e.toAddEquiv.toIntLinearEquiv.lift_rank_eq
    exact Cardinal.lift_lt_aleph0.mp (hh.trans_lt (Cardinal.lift_lt_aleph0.mpr hr))

private def unitalMap : Unitization ℤ R →+* Unitization ℚ (ℚ ⊗[ℤ] R) where
  toFun x := ⟨(x.fst, rationalMap R x.snd)⟩
  map_zero' := Unitization.ext (Int.cast_zero) (map_zero _)
  map_one' := Unitization.ext (Int.cast_one) (map_zero _)
  map_add' x y := Unitization.ext (Int.cast_add ..) (map_add ..)
  map_mul' x y := by
    refine Unitization.ext (Int.cast_mul ..) ?_
    change rationalMap R (x.fst • y.snd + y.fst • x.snd + x.snd * y.snd) = _
    simp only [map_add, map_zsmul, map_mul, Unitization.snd_mul, Int.cast_smul_eq_zsmul]

private theorem complement_of_image {B A : Type*} [Ring B] [Ring A] (f : B →+* A)
    (hf : Function.Injective f) (h : HasComplement f.range) : HasComplement B :=
  complement_of_equiv (RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩) h

private theorem reduce_to_full_subring
    (H : ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] (T : Subring A),
      (∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) → HasComplement T)
    (ht : ∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0)
    (hr : Module.rank ℤ R < Cardinal.aleph0) : HasComplement R := by
  apply reduce_universe R _ ht hr
  intro T _ ht' hr'
  have := rational_finite T hr'
  have := Module.Finite.equiv (Unitization.linearEquiv ℚ ℚ (ℚ ⊗[ℤ] T)).symm
  let f := unitalMap T
  have hf : Function.Injective f := by
    intro x y he
    exact Unitization.ext (Int.cast_injective (α := ℚ) (congrArg (fun z => z.toProd.1) he))
      (rationalMap_injective T ht' (congrArg (fun z => z.toProd.2) he))
  apply of_unitization
  apply complement_of_image (B := Unitization ℤ T) (A := Unitization ℚ (ℚ ⊗[ℤ] T)) f hf
  apply H
  intro a
  obtain ⟨n, hn, x, hx⟩ := rational_clear T a.snd
  refine ⟨n * a.fst.den, Nat.mul_pos hn a.fst.den_pos, ?_⟩
  use (⟨(n * a.fst.num, a.fst.den • x)⟩ : Unitization ℤ T)
  apply Unitization.ext
  · change ((n * a.fst.num : ℤ) : ℚ) = (n * a.fst.den) • a.fst
    simp [nsmul_eq_mul, mul_assoc]
  · change rationalMap T (a.fst.den • x) = (n * a.fst.den) • a.snd
    rw [map_nsmul, hx, ← mul_smul, Nat.mul_comm]

end Rationalization

section Separability

variable (K B : Type*) [Field K] [Ring B] [Algebra K B]

private noncomputable def regularTrace : B →ₗ[K] K :=
  (LinearMap.trace K B).comp (Algebra.lmul K B).toLinearMap

private theorem regularTrace_comm (x y : B) :
    regularTrace K B (x * y) = regularTrace K B (y * x) := by
  simp only [regularTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact LinearMap.trace_mul_comm K _ _

private noncomputable def regularForm : LinearMap.BilinForm K B :=
  (LinearMap.mul K B).compr₂ (regularTrace K B)

variable [CharZero K] [FiniteDimensional K B] [IsSemisimpleRing B]

private theorem regularForm_nondegenerate : (regularForm K B).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  have he_mem : e ∈ Ideal.span {x} := hI.symm ▸ Ideal.mem_span_singleton_self e
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp he_mem
  have ht : regularTrace K B e = 0 := by
    rw [← hy, regularTrace_comm]
    exact hx y
  have hp : IsIdempotentElem (Algebra.lmul K B e) := he.map (Algebra.lmul K B)
  have he0 : e = 0 := Algebra.lmul_injective (R := K)
    ((LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hp ht).trans (map_zero _).symm)
  have hxm := Ideal.mem_span_singleton_self x
  rwa [hI, he0, Ideal.span_singleton_zero, Ideal.mem_bot] at hxm

private theorem dual_sum_one {ι : Type*} [Fintype ι] (u : Module.Basis ι K B) (v : ι → B)
    (hc : ∀ z i, regularTrace K B (v i * z) = u.repr z i) : ∑ i, u i * v i = 1 := by
  classical
  apply sub_eq_zero.mp
  apply (regularForm_nondegenerate K B).2
  intro z
  change regularTrace K B (z * ((∑ i, u i * v i) - 1)) = 0
  rw [mul_sub, mul_one, map_sub, sub_eq_zero, Finset.mul_sum, map_sum]
  calc
    _ = ∑ i, u.repr (z * u i) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, regularTrace_comm, hc]
    _ = _ := by
      change _ = LinearMap.trace K B (Algebra.lmul K B z)
      rw [LinearMap.trace_eq_matrix_trace K u]
      simp [Matrix.trace, LinearMap.toMatrix_apply, Matrix.diag]

private theorem separability_families :
    ∃ (d : ℕ) (u v : Fin d → B), ∑ i, u i * v i = 1 ∧ ∑ i, v i * u i = 1 ∧
      ∀ x : B, ∑ i, (x * u i) ⊗ₜ[K] v i = ∑ i, u i ⊗ₜ[K] (v i * x) := by
  classical
  let u := Module.finBasis K B
  let F := regularForm K B
  have hF := regularForm_nondegenerate K B
  let v := F.dualBasis hF u
  have hc (z : B) (i) : regularTrace K B (v i * z) = u.repr z i := by
    change F (F.dualBasis hF u i) z = _
    rw [LinearMap.BilinForm.dualBasis, Module.Basis.map_apply,
      LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.dualBasis_apply]
  refine ⟨_, u, v, dual_sum_one K B u v hc, ?_, ?_⟩
  · apply dual_sum_one K B v u
    intro z i
    rw [regularTrace_comm]
    exact (LinearMap.BilinForm.dualBasis_repr_apply hF u z i).symm
  · intro x
    have hc' (i j) : v.repr (v j * x) i = u.repr (x * u i) j := by
      change (F.dualBasis hF u).repr _ _ = _
      rw [LinearMap.BilinForm.dualBasis_repr_apply]
      change regularTrace K B ((v j * x) * u i) = _
      rw [mul_assoc, hc]
    calc
      _ = ∑ i, ∑ j, (u.repr (x * u i) j) • (u j ⊗ₜ[K] v i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, u.sum_repr]
      _ = ∑ j, ∑ i, (v.repr (v j * x) i) • (u j ⊗ₜ[K] v i) := by
        rw [Finset.sum_comm]
        simp only [hc']
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, v.sum_repr]

private theorem center_reduced : IsReduced (Subalgebra.center K B) := by
  constructor
  intro z hz
  apply Subtype.ext
  apply (regularForm_nondegenerate K B).1
  intro y
  have hn := hz.map (Subalgebra.center K B).val
  have hc : Commute (z : B) y := (Subalgebra.mem_center_iff.mp z.property y).symm
  have h := (hc.isNilpotent_mul_right hn).map (Algebra.lmul K B)
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h).eq_zero

/-- Averaging left and right multiplication gives center-valued coordinates. Their traces
    separate points, and semisimplicity of the center gives a linear reconstruction map. -/
private theorem center_coordinates :
    ∃ (d m : ℕ) (u v : Fin d → B) (w r : Fin m → B)
      (z : B → Fin m → Subalgebra.center K B),
      (∀ x j, (z x j : B) = ∑ i, u i * (x * r j) * v i) ∧
      ∀ x, x = ∑ j, (z x j : B) * w j := by
  classical
  obtain ⟨d, u, v, _, hvu, hc⟩ := separability_families K B
  let Z := Subalgebra.center K B
  let tr (x : B) := ∑ i, u i * x * v i
  have htr (x : B) : tr x ∈ Z := by
    apply Subalgebra.mem_center_iff.mpr
    intro b
    let F := TensorProduct.lift ((LinearMap.mul K B).comp (LinearMap.mulRight K x))
    have hh := congrArg F (hc b)
    simpa [F, tr, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hh
  have ht (x : B) : regularTrace K B (tr x) = regularTrace K B x := by
    dsimp only [tr]
    rw [map_sum]
    calc
      _ = ∑ i, regularTrace K B (x * (v i * u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, regularTrace_comm, mul_assoc]
      _ = _ := by rw [← map_sum, ← Finset.mul_sum, hvu, mul_one]
  let r := Module.finBasis K B
  let m := Module.finrank K B
  let L : B →ₗ[Z] (Fin m → Z) := {
    toFun x j := ⟨tr (x * r j), htr _⟩
    map_add' x y := by ext j; simp [tr, add_mul, mul_add, Finset.sum_add_distrib]
    map_smul' a x := by
      funext j
      apply Subtype.ext
      change (∑ i, u i * ((a.val * x) * r j) * v i) = a.val * ∑ i, u i * (x * r j) * v i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hh := Subalgebra.mem_center_iff.mp a.property (u i)
      simp only [← mul_assoc, hh] }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (regularForm_nondegenerate K B).1
    have hh : regularForm K B x = 0 := by
      apply r.ext
      intro j
      have hh := congrArg Subtype.val (congrFun hx j)
      change tr (x * r j) = 0 at hh
      change regularTrace K B (x * r j) = 0
      rw [← ht, hh, map_zero]
    exact fun y => DFunLike.congr_fun hh y
  have : IsReduced Z := center_reduced K B
  have : IsArtinianRing Z := IsArtinianRing.of_finite K Z
  have : IsSemisimpleRing Z := IsArtinianRing.isSemisimpleRing_of_isReduced Z
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property L hinj (LinearMap.id : B →ₗ[Z] B)
  refine ⟨d, m, u, v, fun j => g (Pi.single j 1), r, L, fun _ _ => rfl, fun x => ?_⟩
  have he : g (L x) = x := DFunLike.congr_fun hg x
  conv_lhs => rw [← he, ← (Pi.basisFun Z (Fin m)).sum_repr (L x)]
  simp [map_sum, Pi.basisFun_apply, Subalgebra.smul_def]

end Separability

section Lifting

variable {K B A C : Type*} [Field K] [Ring B] [Ring A] [Ring C]
  [Algebra K B] [Algebra K A] [Algebra K C]

/-- Correct a linear lift by its multiplicative defect using a separability element. -/
private theorem lift_square_zero {ι : Type*} [Fintype ι] (u v : ι → B)
    (huv : ∑ i, u i * v i = 1)
    (hcentral : ∀ x : B, ∑ i, (x * u i) ⊗ₜ[K] v i = ∑ i, u i ⊗ₜ[K] (v i * x))
    (q : A →ₐ[K] C) (hq : Function.Surjective q)
    (hker : ∀ a b : A, q a = 0 → q b = 0 → a * b = 0) (t : B →ₐ[K] C) :
    ∃ t' : B →ₐ[K] A, ∀ x, q (t' x) = t x := by
  classical
  obtain ⟨l, hl⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let s := l.comp t.toLinearMap
  have hs (x : B) : q (s x) = t x := DFunLike.congr_fun hl (t x)
  let D := (LinearMap.mul K A).compl₁₂ s s - (LinearMap.mul K B).compr₂ s
  have hD (x y : B) : D x y = s x * s y - s (x * y) := rfl
  have hz (x y : B) : q (D x y) = 0 := by simp [hD, hs]
  let g : B →ₗ[K] A := ∑ i, (LinearMap.mulRight K (s (v i))).comp (D.flip (u i))
  have hg (x : B) : g x = ∑ i, D x (u i) * s (v i) := by
    simp only [g, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.mulRight_apply]
  have hg0 (x : B) : q (g x) = 0 := by simp [hg, hz]
  have hmul {z : A} (hz' : q z = 0) (a b : B) :
      z * s a * s b = z * s (a * b) := by
    have hh := hker z _ hz' (hz a b)
    rwa [hD, mul_sub, sub_eq_zero, ← mul_assoc] at hh
  have hc (x y : B) :
      (∑ i, D x (y * u i) * s (v i)) = ∑ i, D x (u i) * s (v i * y) := by
    let F := TensorProduct.lift ((LinearMap.mul K A).compl₁₂ (D x) s)
    simpa [F] using congrArg F (hcentral y)
  have hcoc (x y a : B) :
      s x * D y a - D (x * y) a = D x y * s a - D x (y * a) := by
    simp only [hD, mul_assoc]
    noncomm_ring
  have hboundary (x y : B) : s x * g y - g (x * y) + g x * s y = D x y := by
    have he (i : ι) : s x * (D y (u i) * s (v i)) - D (x * y) (u i) * s (v i) =
        D x y * s (u i * v i) - D x (y * u i) * s (v i) := by
      rw [← mul_assoc, ← sub_mul, hcoc, sub_mul, hmul (hz x y)]
    have hone : D x y * s 1 = D x y := by
      have hh := hker _ (s 1 - 1) (hz x y) (by simp [hs])
      rwa [mul_sub, mul_one, sub_eq_zero] at hh
    simp only [hg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, he,
      hmul (hz x _)]
    rw [Finset.sum_sub_distrib, hc, sub_add_cancel, ← Finset.mul_sum, ← map_sum, huv, hone]
  let p := s - g
  have hp (x : B) : q (p x) = t x := by simp [p, hs, hg0]
  have hp_mul (x y : B) : p (x * y) = p x * p y := by
    have hh := hboundary x y
    rw [hD] at hh
    simp only [p, LinearMap.sub_apply, sub_mul, mul_sub, hker _ _ (hg0 x) (hg0 y), sub_zero]
    linear_combination (norm := abel) hh
  have hp_one : p 1 = 1 := by
    have hh := hker (1 - p 1) (1 - p 1) (by simp [hp]) (by simp [hp])
    rw [sub_mul, one_mul, mul_sub, mul_one, ← hp_mul, one_mul] at hh
    exact (sub_eq_zero.mp (by simpa using hh : 1 - p 1 = 0)).symm
  exact ⟨AlgHom.ofLinearMap p hp_one hp_mul, hp⟩

private theorem lift_nilpotent [CharZero K] [FiniteDimensional K B] [IsSemisimpleRing B]
    (J : Ideal A) [J.IsTwoSided] (hJ : IsNilpotent J) (t : B →ₐ[K] A ⧸ J) :
    ∃ f : B →ₐ[K] A, ∀ b, Ideal.Quotient.mk J (f b) = t b := by
  obtain ⟨_, u, v, huv, _, hc⟩ := separability_families K B
  have H (k : ℕ) : ∃ f : B →ₐ[K] A ⧸ J ^ (k + 1), ∀ b,
      Ideal.Quotient.factor (Ideal.pow_le_self (by omega : k + 1 ≠ 0)) (f b) = t b := by
    induction k with
    | zero =>
      let i := Ideal.Quotient.factorₐ K (Submodule.pow_one J).symm.le
      refine ⟨i.comp t, fun b => ?_⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t b)
      rw [AlgHom.comp_apply, ← ha]
      rfl
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      have hle : J ^ (k + 2) ≤ J ^ (k + 1) := Ideal.pow_le_pow_right (by omega)
      let q := Ideal.Quotient.factorₐ K hle
      have hz (x y : A ⧸ J ^ (k + 2)) (hx : q x = 0) (hy : q y = 0) : x * y = 0 := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk _ a = 0 at hx
        change Ideal.Quotient.mk _ b = 0 at hy
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
          (Ideal.pow_le_self (by omega : k + 1 ≠ 0) (Ideal.Quotient.eq_zero_iff_mem.mp hy))
      obtain ⟨g, hg⟩ := lift_square_zero u v huv hc q (Ideal.Quotient.factor_surjective hle) hz f
      refine ⟨g, fun b => ?_⟩
      rw [← hf b, ← hg b]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g b)
      rw [← ha]
      rfl
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨f, hf⟩ := H k
  have hbot : J ^ (k + 1) = ⊥ := by rw [Submodule.pow_succ, hk, Ideal.zero_eq_bot, Submodule.bot_mul]
  let g := Ideal.Quotient.liftₐ (J ^ (k + 1)) (AlgHom.id K A) (by simp [hbot])
  refine ⟨g.comp f, fun b => ?_⟩
  rw [← hf b, AlgHom.comp_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f b)
  rw [← ha]
  rfl

end Lifting

section Radical

variable {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

private theorem nilElem_iff {B : Type*} [Ring B] (x : B) : IsNilElem x ↔ IsNilpotent x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by simpa only [pow_succ, mul_left_iterate_apply] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [mul_left_iterate_apply, hk, zero_mul]⟩

private theorem full_subring_radical (T : Subring A)
    (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) (x : T) :
    x ∈ nilRadical T ↔ (x : A) ∈ Ring.jacobson A := by
  constructor
  · rintro ⟨I, hx, hI⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro a
    obtain ⟨n, hn, hna⟩ := hT a
    let y : T := ⟨n • a, hna⟩
    have hnil := ((nilElem_iff _).mp (hI _ (I.mul_mem_left y x hx))).map T.subtype
    change IsNilpotent ((n • a) * (x : A)) at hnil
    rw [smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℚ] at hnil
    have hh := hnil.smul ((n : ℚ)⁻¹)
    rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at hh
    have hu : IsUnit (a * x + 1) := by simpa [add_comm] using hh.neg.isUnit_one_sub
    obtain ⟨u, hu⟩ := hu
    use ↑u⁻¹
    rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one, ← hu, Units.inv_mul]
  · intro hx
    have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    apply nilRadical_comap T.subtype.toNonUnitalRingHom Subtype.val_injective
    refine ⟨(Ring.jacobson A).toTwoSided, Ideal.mem_toTwoSided.mpr hx, ?_⟩
    intro y hy
    apply (nilElem_iff _).mpr
    have hh := Ideal.pow_mem_pow (Ideal.mem_toTwoSided.mp hy) n
    rw [hn] at hh
    exact ⟨n, hh⟩

end Radical

section Denominators

open FractionalIdeal

variable (O : Type*) {K : Type*} [CommRing O] [IsDedekindDomain O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- Inverting the fractional ideal generated by 1 and c gives a decomposition
    of 1 in which both coefficients clear the denominator of c. -/
private theorem split_denominator (c : K) :
    ∃ a b : K, a ∈ (1 : FractionalIdeal O⁰ K) ∧ b ∈ (1 : FractionalIdeal O⁰ K) ∧
      a * c ∈ (1 : FractionalIdeal O⁰ K) ∧ b * c ∈ (1 : FractionalIdeal O⁰ K) ∧
      a + b * c = 1 := by
  let I : FractionalIdeal O⁰ K := 1 ⊔ spanSingleton O⁰ c
  have h1 : (1 : K) ∈ I := (show (1 : FractionalIdeal O⁰ K) ≤ I from le_sup_left) (one_mem_one O⁰)
  have hc : c ∈ I := (show spanSingleton O⁰ c ≤ I from le_sup_right) (mem_spanSingleton_self O⁰ c)
  have hI : I ≠ 0 := fun h => one_ne_zero (((FractionalIdeal.mem_zero_iff O⁰).mp (h ▸ h1)) : (1 : K) = 0)
  have he : (1 : K) ∈ I⁻¹ + spanSingleton O⁰ c * I⁻¹ := by
    have hh : I⁻¹ + spanSingleton O⁰ c * I⁻¹ = 1 := by
      calc
        _ = (1 + spanSingleton O⁰ c) * I⁻¹ := by rw [add_mul, one_mul]
        _ = 1 := mul_inv_cancel₀ hI
    rw [hh]
    exact one_mem_one ..
  obtain ⟨a, ha, z, hz, haz⟩ := (mem_add _ _ _).mp he
  obtain ⟨b, hb, rfl⟩ := mem_singleton_mul.mp hz
  have h {w : K} (hw : w ∈ I⁻¹) := (mem_inv_iff hI).mp hw
  exact ⟨a, b, by simpa using h ha 1 h1, by simpa using h hb 1 h1,
    h ha c hc, h hb c hc, by simpa only [mul_comm c b] using haz⟩

end Denominators

section IntegralBounds

open scoped NumberField

private theorem clear_family {A ι : Type*} [Ring A] [Finite ι] (T : Subring A)
    (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) (v : ι → A) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, n • v i ∈ T := by
  classical
  let _ := Fintype.ofFinite ι
  choose d hd hv using fun i => hT (v i)
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => hd i), fun i => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hm, Nat.mul_comm, mul_smul]
  exact T.nsmul_mem (hv i) m

private theorem clear_finite_module {A O : Type*} [Ring A] [AddCommGroup O] [Module.Finite ℤ O]
    (T : Subring A) (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) (f : O →+ A) :
    ∃ d : ℕ, 0 < d ∧ ∀ o, d • f o ∈ T := by
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := ℤ) (M := O)
  obtain ⟨d, hd, hdw⟩ := clear_family T hT (fun i => f (w i))
  refine ⟨d, hd, fun o => ?_⟩
  let L : O →ₗ[ℤ] A := d • f.toIntLinearMap
  have hh : Submodule.span ℤ (Set.range w) ≤ T.toAddSubgroup.toIntSubmodule.comap L :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hdw i
  exact hh (hw ▸ Submodule.mem_top)

private theorem denominators_in_center {A Z : Type} [Ring A] [CommRing Z] [Algebra ℚ Z]
    [FiniteDimensional ℚ Z] [IsReduced Z] (T : Subring A)
    (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) (f : Z →+* A) :
    ∃ d : ℕ, 0 < d ∧ ∀ c : Z, ∃ a b : Z, a + b * c = 1 ∧
      d • f b ∈ T ∧ d • f (a * c) ∈ T ∧ d • f (b * c) ∈ T := by
  classical
  have : IsArtinianRing Z := IsArtinianRing.of_finite ℚ Z
  let L (i : MaximalSpectrum Z) := Z ⧸ i.asIdeal
  let (i : MaximalSpectrum Z) : Field (L i) := Ideal.Quotient.field i.asIdeal
  have (i : MaximalSpectrum Z) : NumberField (L i) :=
    NumberField.of_module_finite ℚ (Z ⧸ i.asIdeal)
  let e := (IsArtinianRing.equivPi Z).toRingEquiv
  let O := ∀ i, 𝓞 (L i)
  let j : O →+* (∀ i, L i) := RingHom.pi fun i =>
    (algebraMap (𝓞 (L i)) (L i)).comp (Pi.evalRingHom _ i)
  let g := f.comp (e.symm.toRingHom.comp j)
  obtain ⟨d, hd, hdo⟩ := clear_finite_module T hT g.toAddMonoidHom
  change ∀ o : O, d • f (e.symm (j o)) ∈ T at hdo
  refine ⟨d, hd, fun c => ?_⟩
  have hi (i : MaximalSpectrum Z) := split_denominator (𝓞 (L i)) (e c i)
  simp only [FractionalIdeal.mem_one_iff] at hi
  choose a b _ hb hac hbc he using hi
  choose ob hob using hb
  choose oa hoa using hac
  choose oc hoc using hbc
  refine ⟨e.symm a, e.symm b, e.injective (by ext i; simpa using he i), ?_, ?_, ?_⟩
  · have hh : j ob = b := funext hob
    simpa only [hh] using hdo ob
  · have hh : j oa = a * e c := funext hoa
    simpa only [hh, map_mul, e.symm_apply_apply]
      using hdo oa
  · have hh : j oc = b * e c := funext hoc
    simpa only [hh, map_mul, e.symm_apply_apply]
      using hdo oc

/-- The partial geometric sums for v recover a multiple of f c inside T. The exponent
    and denominator are uniform even though a and b depend on c. -/
private theorem recover_scalar {A B Z : Type*} [Ring A] [Ring B] [CommRing Z]
    (T : Subring A) (f : Z →+* A) (q : A →+* B) (k d : ℕ)
    (hk : ∀ y, q y = 0 → y ^ k = 0) {x : A} (hx : x ∈ T)
    {c a b : Z} (hab : a + b * c = 1) (hb : d • f b ∈ T)
    (hac : d • f (a * c) ∈ T) (hbc : d • f (b * c) ∈ T) (he : q x = q (f c)) :
    d ^ k • f c ∈ T := by
  let v := f b * (f c - x)
  have hv : d • v ∈ T := by
    dsimp only [v]
    rw [mul_sub, ← map_mul, smul_sub, ← smul_mul_assoc]
    exact T.sub_mem hbc (T.mul_mem hb hx)
  have hc : d • (f c - f c * v) ∈ T := by
    have h : f c - f c * v = f (a * c) + f (b * c) * x := by
      have h1 : f a + f (b * c) = 1 := by rw [← map_add, hab, map_one]
      calc
        f c - f c * v = (f a + f (b * c)) * f c - f c * v := by rw [h1, one_mul]
        _ = _ := by
          have comm : f c * f b = f b * f c := by rw [← map_mul, mul_comm, map_mul]
          simp only [v, map_mul, add_mul, mul_sub, ← mul_assoc, comm]
          abel
    rw [h, smul_add, ← smul_mul_assoc]
    exact T.add_mem hac (T.mul_mem hbc hx)
  have hk' : v ^ k = 0 := hk _ (by simp [v, he])
  have hpow (i : ℕ) : d ^ i • (f c - f c * v ^ i) ∈ T := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := T.add_mem (T.nsmul_mem hc (d ^ i)) (T.mul_mem ih hv)
      simpa only [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← smul_add,
        Nat.mul_comm d (d ^ i), sub_mul, mul_assoc, ← pow_succ, sub_add_sub_cancel] using hh
  simpa only [hk', mul_zero, sub_zero] using hpow k

end IntegralBounds

section Complement

private theorem bounded_section {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [IsSemisimpleRing B] (T : Subring A)
    (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T)
    (q : A →ₐ[ℚ] B) (s : B →ₐ[ℚ] A) (hs : ∀ b, q (s b) = b)
    (k : ℕ) (hk : ∀ y, q y = 0 → y ^ k = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ T, n • s (q x) ∈ T := by
  classical
  obtain ⟨_, _, u, v, w, r, z, hz, hw⟩ := center_coordinates ℚ B
  let Z := Subalgebra.center ℚ B
  let f : Z →+* A := s.toRingHom.comp Z.toSubring.subtype
  have : IsReduced Z := center_reduced ℚ B
  obtain ⟨d, hd, hc⟩ := denominators_in_center T hT f
  obtain ⟨U, hU, hu⟩ := clear_family T hT (fun i => s (u i))
  obtain ⟨V, hV, hv⟩ := clear_family T hT (fun i => s (v i))
  obtain ⟨W, hW, hWw⟩ := clear_family T hT (fun j => s (w j))
  obtain ⟨P, hP, hr⟩ := clear_family T hT (fun j => s (r j))
  let D := U * P * V
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hU hP) hV
  refine ⟨(d ^ k * D) * W, by positivity, fun x hx => ?_⟩
  have hcoord (j) : (d ^ k * D) • s (z (q x) j : B) ∈ T := by
    let y := ∑ i, (U • s (u i)) * (x * (P • s (r j))) * (V • s (v i))
    have hy : y ∈ T := T.sum_mem (fun i _ =>
      T.mul_mem (T.mul_mem (hu i) (T.mul_mem hx (hr j))) (hv i))
    let c : Z := D • z (q x) j
    have he : q y = q (f c) := by
      change q y = q (s ((D • z (q x) j : Z) : B))
      rw [hs]
      change q y = D • (z (q x) j : B)
      rw [hz, Finset.smul_sum]
      simp only [y, map_sum, map_mul, map_nsmul, hs, smul_mul_assoc, mul_smul_comm,
        ← mul_smul, D, Nat.mul_comm, Nat.mul_left_comm]
    obtain ⟨a, b, hab, hb, hac, hbc⟩ := hc c
    have hh := recover_scalar T f q.toRingHom k d hk hy hab hb hac hbc he
    change d ^ k • s ((D • z (q x) j : Z) : B) ∈ T at hh
    change d ^ k • s (D • (z (q x) j : B)) ∈ T at hh
    rwa [map_nsmul, ← mul_smul] at hh
  rw [hw (q x), map_sum, Finset.smul_sum]
  apply T.sum_mem
  intro j _
  have hh := T.mul_mem (hcoord j) (hWw j)
  simpa only [smul_mul_assoc, mul_smul_comm, ← mul_smul, map_mul, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] using hh

private theorem full_subring_complement (A : Type) [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] (T : Subring A) (hT : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a ∈ T) :
    HasComplement T := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  let J := Ring.jacobson A
  let B := A ⧸ J
  let q := Ideal.Quotient.mkₐ ℚ J
  have hJ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  obtain ⟨s, hs⟩ := lift_nilpotent J hJ (AlgHom.id ℚ B)
  change ∀ b, q (s b) = b at hs
  obtain ⟨k, hk⟩ := hJ
  have hnil (a : A) (ha : q a = 0) : a ^ k = 0 := by
    have hh := Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp ha) k
    rw [hk] at hh
    exact hh
  obtain ⟨n, hn, H⟩ := bounded_section T hT q s hs k hnil
  let S := (s.range.toSubring.comap T.subtype).toNonUnitalSubring
  refine ⟨S, ?_, n, hn, fun x => ?_⟩
  · intro x hx hN
    obtain ⟨b, hb⟩ : ∃ b, s b = x := hx
    have hh : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((full_subring_radical T hT x).mp hN)
    rw [← hb, hs] at hh
    exact Subtype.ext (hb.symm.trans (hh ▸ map_zero s))
  · let y : T := ⟨n • s (q x), H x x.property⟩
    refine ⟨y, ?_, n • x - y, ?_, by abel⟩
    · exact ⟨n • q x, map_nsmul s _ _⟩
    · apply (full_subring_radical T hT _).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (n • (x : A) - n • s (q x)) = 0
      simp [hs]

end Complement

end OMA.P_mo_224081

theorem OMA.solution : type_of% @OMA.S_mo_224081.main := by
  intro R _ ht hr
  exact OMA.P_mo_224081.reduce_to_full_subring R OMA.P_mo_224081.full_subring_complement ht hr
