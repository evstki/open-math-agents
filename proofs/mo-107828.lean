import OMAStatements.S_mo_107828
import Mathlib

/-!
# Classification of equal absolute values in a prime cyclotomic field

Source: https://mathoverflow.net/questions/107828
Credit: @evstki

The source comments give the relative norm and Hilbert 90 description. For an
odd prime conductor we prove the arithmetic existence criterion constructively:
Jacobi sums supply the primes of odd residue degree, and reduction of a
cyclotomic polynomial modulo a self-conjugate prime excludes odd valuation.
No integrality condition is imposed on the elements of the cyclotomic field.
-/

/-! Equal absolute values in an embedded cyclotomic field. -/
namespace CyclotomicEqualRadii
noncomputable section
open scoped ComplexConjugate

abbrev K (ζ : ℂ) := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)

variable {p : ℕ} {ζ : ℂ} (hp : p ≠ 0) (hζ : IsPrimitiveRoot ζ p)

include hp in
theorem root_conj {a : ℂ} (ha : a^p = 1) : conj a = a⁻¹ := by
  have han : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ha hp
  have ha0 : a ≠ 0 := by intro h; simp [h] at han
  rw [inv_eq_one_div, eq_div_iff ha0, Complex.conj_mul', han]
  norm_num

def conjugateHom : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom

include hp hζ

theorem conj_mem (z : K ζ) : conj (z : ℂ) ∈ K ζ := by
  have hsub : K ζ ≤ (K ζ).comap conjugateHom := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have h : x = ζ := hx
    subst x
    change conj ζ ∈ K ζ
    rw [root_conj hp hζ.pow_eq_one]
    exact (K ζ).inv_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ))
  exact hsub z.property

def cj (hp : p ≠ 0) (hζ : IsPrimitiveRoot ζ p) : K ζ →ₐ[ℚ] K ζ :=
  (conjugateHom.comp (K ζ).val).codRestrict (K ζ).toSubalgebra (conj_mem hp hζ)

theorem map_cj (σ : K ζ →ₐ[ℚ] ℂ) (x : K ζ) : σ (cj hp hζ x) = conj (σ x) := by
  suffices he : σ.comp (cj hp hζ) = conjugateHom.comp σ from DFunLike.congr_fun he x
  apply IntermediateField.adjoin_algHom_ext
  intro a ha
  have h : a = ζ := ha
  subst a
  let t : K ζ := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  have ht : t^p = 1 := Subtype.ext hζ.pow_eq_one
  have ht' : (σ t)^p = 1 := by rw [← map_pow, ht, map_one]
  change σ (cj hp hζ t) = conj (σ t)
  rw [root_conj hp ht', ← map_inv₀]
  congr 1
  exact Subtype.ext (root_conj hp hζ.pow_eq_one)

theorem squared_radius (x : K ζ) (σ : K ζ →ₐ[ℚ] ℂ) :
    σ (x * cj hp hζ x) = ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, map_cj, Complex.mul_conj', Complex.ofReal_pow]

theorem equal_radii_iff_rational (x : K ζ) :
    (∀ σ : K ζ →ₐ[ℚ] ℂ, ‖σ x‖ = ‖(x : ℂ)‖) ↔
      ∃ b : ℚ, ‖(x : ℂ)‖ ^ 2 = (b : ℝ) := by
  letI : NeZero p := ⟨hp⟩
  letI : IsCyclotomicExtension {p} ℚ (K ζ) := by
    change IsCyclotomicExtension {p} ℚ (K ζ).toSubalgebra
    have hi : IsIntegral ℚ ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hp)).tower_top
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  letI : IsGalois ℚ (K ζ) := IsCyclotomicExtension.isGalois {p} ℚ (K ζ)
  let y := x * cj hp hζ x
  have hval : (y : ℂ) = ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) := squared_radius hp hζ x (K ζ).val
  constructor
  · intro h
    have hy : y ∈ Set.range (algebraMap ℚ (K ζ)) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
      intro f
      apply Subtype.ext
      let σ := (K ζ).val.comp f.toAlgHom
      change σ y = (y : ℂ)
      rw [hval, squared_radius hp hζ x σ, h σ]
    obtain ⟨b, hb⟩ := hy
    refine ⟨b, ?_⟩
    rw [← Complex.ofReal_inj, ← hval, ← hb]
    simp
  · rintro ⟨b, hb⟩ σ
    have hy : y = algebraMap ℚ (K ζ) b := by
      apply Subtype.ext
      rw [hval, hb]
      simp
    have he : ((‖σ x‖ ^ 2 : ℝ) : ℂ) = ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← squared_radius hp hζ x σ, ← hval]
      change σ y = _
      rw [hy, σ.commutes]
      rfl
    have hsq := Complex.ofReal_injective he
    nlinarith [norm_nonneg (σ x), norm_nonneg (x : ℂ)]

end
end CyclotomicEqualRadii

/-! Explicit parametrization of the elements with a prescribed positive squared radius. -/
namespace CyclotomicEqualRadii
noncomputable section
open scoped ComplexConjugate

variable {p : ℕ} {ζ : ℂ} (hp : p ≠ 0) (hζ : IsPrimitiveRoot ζ p)
include hp hζ

theorem at_radius_iff (b : ℚ) (x : K ζ) :
    (∀ σ : K ζ →ₐ[ℚ] ℂ, ‖σ x‖ ^ 2 = (b : ℝ)) ↔ ‖(x : ℂ)‖ ^ 2 = (b : ℝ) := by
  constructor
  · intro h; exact h (K ζ).val
  · intro h σ
    rw [((equal_radii_iff_rational hp hζ x).mpr ⟨b, h⟩) σ, h]

theorem exists_anti_real (hp2 : 2 < p) :
    ∃ u : K ζ, u ≠ 0 ∧ conj (u : ℂ) = -(u : ℂ) := by
  let t : K ζ := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  refine ⟨t - cj hp hζ t, ?_, ?_⟩
  · intro hz
    have he : ζ = conj ζ := congrArg Subtype.val (sub_eq_zero.mp hz)
    have hn := hζ.norm'_eq_one hp
    have hs : ζ^2 = 1 := by
      calc
        ζ^2 = ζ * conj ζ := by nth_rw 1 [← he]; ring
        _ = 1 := by rw [Complex.mul_conj', hn]; norm_num
    have := Nat.le_of_dvd (by decide : 0 < 2) (hζ.dvd_of_pow_eq_one 2 hs)
    omega
  · change conj (ζ - conj ζ) = -(ζ - conj ζ)
    simp

theorem norm_one_quotient (hp2 : 2 < p) (t : K ζ) (ht : ‖(t : ℂ)‖ = 1) :
    ∃ u : K ζ, u ≠ 0 ∧ (t : ℂ) = (u : ℂ) / conj (u : ℂ) := by
  by_cases h : t = -1
  · obtain ⟨u, hu, hcu⟩ := exists_anti_real hp hζ hp2
    refine ⟨u, hu, ?_⟩
    have hu' : (u : ℂ) ≠ 0 := fun h0 ↦ hu (Subtype.ext h0)
    rw [hcu, h]
    change (-1 : ℂ) = (u : ℂ) / -(u : ℂ)
    field_simp
  · refine ⟨1+t, ?_, ?_⟩
    · intro hz; apply h; linear_combination hz
    · have ht' : (t : ℂ) * conj (t : ℂ) = 1 := by rw [Complex.mul_conj', ht]; norm_num
      have hc : conj (1+(t : ℂ)) ≠ 0 := by
        intro hz
        have hh : (1 : ℂ) + (t : ℂ) = 0 := (starRingEnd ℂ).injective (hz.trans (map_zero _).symm)
        exact h (Subtype.ext (by change (t : ℂ) = -1; linear_combination hh))
      change (t : ℂ) = (1+(t : ℂ)) / conj (1+(t : ℂ))
      apply (eq_div_iff hc).mpr
      simp only [map_add, map_one, mul_add, mul_one, ht', add_comm]

theorem fiber_param (hp2 : 2 < p) (z₀ : K ζ) (hz₀ : z₀ ≠ 0) (z : K ζ) :
    ‖(z : ℂ)‖ = ‖(z₀ : ℂ)‖ ↔
      ∃ u : K ζ, u ≠ 0 ∧ (z : ℂ) = (z₀ : ℂ) * (u : ℂ) / conj (u : ℂ) := by
  have h0 : (z₀ : ℂ) ≠ 0 := fun h ↦ hz₀ (Subtype.ext h)
  constructor
  · intro h
    have ht : ‖((z / z₀ : K ζ) : ℂ)‖ = 1 := by
      change ‖(z : ℂ) / (z₀ : ℂ)‖ = 1
      rw [norm_div, h, div_self (norm_ne_zero_iff.mpr h0)]
    obtain ⟨u, hu, he⟩ := norm_one_quotient hp hζ hp2 (z / z₀) ht
    refine ⟨u, hu, ?_⟩
    change (z : ℂ) / (z₀ : ℂ) = _ at he
    rw [mul_div_assoc, ← he]
    field_simp
  · rintro ⟨u, hu, he⟩
    have hu' : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
    rw [he, norm_div, norm_mul, Complex.norm_conj, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu')]

end
end CyclotomicEqualRadii

/-! Jacobi-sum witnesses for prime radii of odd residue degree. -/
namespace CyclotomicEqualRadii
noncomputable section
open scoped ComplexConjugate

variable {p : ℕ} {ζ : ℂ} (hp : 2 < p) (hζ : IsPrimitiveRoot ζ p)
include hp hζ

theorem finite_field_radius (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 0) (hdiv : p ∣ Fintype.card F - 1) :
    ∃ z : K ζ, ‖(z : ℂ)‖^2 = (Fintype.card F : ℝ) := by
  classical
  letI : NeZero p := ⟨by omega⟩
  let t : K ζ := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  have ht : IsPrimitiveRoot t p := by
    apply (IsPrimitiveRoot.coe_submonoidClass_iff).mp
    exact hζ
  obtain ⟨χ, hord⟩ := MulChar.exists_mulChar_orderOf F hdiv ht
  have hpow : χ^p = 1 := hord ▸ pow_orderOf_eq_one χ
  have hχ : χ ≠ 1 := by rintro rfl; simp at hord; omega
  have hs : χ*χ ≠ 1 := by
    intro h
    have hd : orderOf χ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [pow_two] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hchar' : ringChar (K ζ) ≠ ringChar F := by simpa [ringChar.eq_zero] using hchar.symm
  have hj := jacobiSum_mul_jacobiSum_inv hchar' hχ hχ hs
  let c := cj (by omega : p ≠ 0) hζ
  have hc : χ.ringHomComp c.toRingHom = χ⁻¹ := by
    apply DFunLike.ext
    intro a
    by_cases ha : a = 0
    · subst a; simp [MulChar.map_nonunit]
    · obtain ⟨k, _, hk⟩ := MulChar.exists_apply_eq_pow hpow ht ha
      change c (χ a) = χ⁻¹ a
      rw [MulChar.inv_apply_eq_inv', hk, map_pow]
      apply Subtype.ext
      change (conj ζ)^k = (ζ^k)⁻¹
      rw [root_conj (by omega : p ≠ 0) hζ.pow_eq_one, inv_pow]
  have hcj : c (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    exact (jacobiSum_ringHomComp χ χ c.toRingHom).symm.trans (by rw [hc])
  refine ⟨jacobiSum χ χ, ?_⟩
  apply Complex.ofReal_injective
  change ((‖(K ζ).val (jacobiSum χ χ)‖^2 : ℝ) : ℂ) = _
  refine (squared_radius (by omega : p ≠ 0) hζ (jacobiSum χ χ) (K ζ).val).symm.trans ?_
  change ((jacobiSum χ χ * c (jacobiSum χ χ) : K ζ) : ℂ) = _
  rw [hcj, hj]
  simp

theorem prime_radius_of_odd_degree {q f : ℕ} (hq : q.Prime) (hf : Odd f)
    (hdiv : p ∣ q^f - 1) : ∃ z : K ζ, ‖(z : ℂ)‖^2 = (q : ℝ) := by
  classical
  obtain ⟨s, rfl⟩ := hf
  letI : Fact q.Prime := ⟨hq⟩
  let F := GaloisField q (2*s+1)
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q^(2*s+1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2*s+1) (by omega)
  have hc : ringChar F ≠ 0 := by rw [ringChar.eq F q]; exact hq.ne_zero
  obtain ⟨x, hx⟩ := finite_field_radius hp hζ F hc (hcard ▸ hdiv)
  refine ⟨x / (q : K ζ)^s, ?_⟩
  change ‖(x : ℂ) / (q : ℂ)^s‖^2 = _
  rw [norm_div, div_pow, hx, hcard, norm_pow, Complex.norm_natCast, Nat.cast_pow]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  field_simp
  ring

end
end CyclotomicEqualRadii

/-! Constructing all positive integral radii satisfying the prime factor test away from the conductor. -/
namespace CyclotomicEqualRadii
noncomputable section

def radii (ζ : ℂ) : Submonoid ℕ where
  carrier := {m | ∃ z : K ζ, ‖(z : ℂ)‖^2 = (m : ℝ)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x*y, by change ‖(x : ℂ)*(y : ℂ)‖^2 = _; rw [norm_mul, mul_pow, hx, hy, Nat.cast_mul]⟩

theorem square_radius (ζ : ℂ) (b : ℕ) : b^2 ∈ radii ζ :=
  ⟨(b : K ζ), by change ‖(b : ℂ)‖^2 = _; simp⟩

theorem odd_degree_of_no_negative {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (h : ¬ ∃ a : ℕ, (q : ZMod p)^a = -1) :
    ∃ f : ℕ, Odd f ∧ p ∣ q^f-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let u := ZMod.unitOfCoprime q ((Nat.coprime_primes hq hp).mpr hqp)
  have hc : (u : ZMod p) = q := ZMod.coe_unitOfCoprime _ _
  have ho := pow_orderOf_eq_one u
  have hv : (q : ZMod p)^orderOf u = 1 := by
    rw [← hc]; exact congrArg Units.val ho
  refine ⟨orderOf u, ?_, ?_⟩
  · by_contra! he
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp he
    have hjpos := orderOf_pos u
    have ht : ((q : ZMod p)^j)^2 = 1 := by
      rw [← pow_mul, Nat.mul_two, ← hj, hv]
    rcases sq_eq_one_iff.mp ht with h1 | hneg
    · have hju : u^j = 1 := Units.ext (by simpa [hc] using h1)
      have hd := orderOf_dvd_of_pow_eq_one hju
      have := Nat.le_of_dvd (show 0 < j by omega) hd
      omega
    · exact h ⟨j, hneg⟩
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_one, Nat.cast_pow, hv, sub_self]

theorem admissible_radius {p : ℕ} {ζ : ℂ} (hp : p.Prime) (hp2 : 2 < p)
    (hζ : IsPrimitiveRoot ζ p) {m : ℕ} (hm : 0 < m) (hpm : ¬ p ∣ m)
    (he : ∀ q : ℕ, q.Prime → q ≠ p →
      (∃ a : ℕ, (q : ZMod p)^a = -1) → Even (m.factorization q)) :
    ∃ z : K ζ, ‖(z : ℂ)‖^2 = (m : ℝ) := by
  change m ∈ radii ζ
  suffices hs : m.factorization.prod (· ^ ·) ∈ radii ζ by
    simpa only [Nat.prod_factorization_pow_eq_self hm.ne'] using hs
  apply Submonoid.prod_mem
  intro q hq
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdiv : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hqp : q ≠ p := by rintro rfl; exact hpm hdiv
  change q ^ m.factorization q ∈ radii ζ
  by_cases hneg : ∃ a : ℕ, (q : ZMod p)^a = -1
  · obtain ⟨j, hj⟩ := he q hq' hqp hneg
    rw [hj, ← Nat.mul_two, pow_mul]
    exact square_radius ζ (q^j)
  · obtain ⟨f, hf, hfd⟩ := odd_degree_of_no_negative hp hq' hqp hneg
    exact (radii ζ).pow_mem (prime_radius_of_odd_degree hp2 hζ hq' hf hfd) _

end
end CyclotomicEqualRadii

/-! Reduction of an integral cyclotomic norm at a self-conjugate prime. -/
namespace CyclotomicEqualRadii
noncomputable section
open Polynomial
open scoped ComplexConjugate

theorem expand_prime_power {q : ℕ} [Fact q.Prime] (a : ℕ) (f : (ZMod q)[X]) :
    expand (ZMod q) (q^a) f = f^(q^a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', expand_mul, ih, ZMod.expand_card, ← pow_mul, Nat.mul_comm]

theorem conj_aeval_int (ζ : ℂ) (f : ℤ[X]) :
    conj (aeval ζ f) = aeval (conj ζ) f := by
  induction f using Polynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | monomial n r _ => simp [map_pow]

theorem power_eq_conj {p q a : ℕ} {ζ : ℂ} (hp : p ≠ 0) (hζ : IsPrimitiveRoot ζ p)
    (hmod : (q : ZMod p)^a = -1) : ζ^(q^a) = conj ζ := by
  have hd : p ∣ q^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [hmod]
  have he := (hζ.pow_eq_one_iff_dvd _).mpr hd
  rw [pow_succ] at he
  rw [root_conj hp hζ.pow_eq_one, inv_eq_one_div, eq_div_iff (hζ.ne_zero hp)]
  exact he

/-- An integer polynomial identity at a primitive complex root reduces modulo q. -/
theorem cyclotomic_divides_reduction {p q : ℕ} {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    {f : ℤ[X]} (h : aeval ζ f = 0) :
    cyclotomic p (ZMod q) ∣ f.map (Int.castRingHom (ZMod q)) := by
  have hd : cyclotomic p ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hζ hp]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp) h
  simpa [map_cyclotomic_int] using
    (map_dvd (Int.castRingHom (ZMod q)) hd)

theorem inert_divides_numerator {p q a : ℕ} [Fact q.Prime] {ζ : ℂ}
    (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (hqp : ¬ q ∣ p)
    (hmod : (q : ZMod p)^a = -1) {f : ℤ[X]} {b : ℤ}
    (hdeg : f.natDegree < p.totient)
    (hnorm : aeval ζ f * conj (aeval ζ f) = (b : ℂ)) (hb : (q : ℤ) ∣ b) :
    C (q : ℤ) ∣ f := by
  let π := Int.castRingHom (ZMod q)
  let g := f.map π
  have hi : aeval ζ (f * expand ℤ (q^a) f - C b) = 0 := by
    rw [map_sub, map_mul, expand_eq_comp_X_pow, aeval_comp, map_pow, aeval_X, aeval_C,
      power_eq_conj hp.ne' hζ hmod, ← conj_aeval_int]
    exact sub_eq_zero.mpr hnorm
  have hzero : π b = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mpr hb
  have hd : cyclotomic p (ZMod q) ∣ g^(q^a+1) := by
    have h := cyclotomic_divides_reduction (q := q) hp hζ hi
    change _ ∣ map π _ at h
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, expand_prime_power, map_C, hzero, C_0, sub_zero] at h
    simpa only [g, pow_succ'] using h
  haveI : NeZero (p : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hqp⟩
  have hg := ((squarefree_cyclotomic p (ZMod q)).dvd_pow_iff_dvd (by omega : q^a+1 ≠ 0)).mp hd
  have hg0 : g = 0 := by
    by_contra hn
    have hle := Polynomial.natDegree_le_of_dvd hg hn
    rw [natDegree_cyclotomic] at hle
    exact (not_le_of_gt hdeg) (hle.trans (natDegree_map_le (f := π)))
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  simpa [g, π] using congrArg (fun z : (ZMod q)[X] ↦ z.coeff i) hg0

end
end CyclotomicEqualRadii

/-! Integral polynomial representatives after clearing a positive rational denominator. -/
namespace CyclotomicEqualRadii
noncomputable section
open Polynomial

theorem clear_polynomial (ζ : ℂ) (g : ℚ[X]) :
    ∃ (d : ℕ) (f : ℤ[X]), 0 < d ∧ aeval ζ f = d * aeval ζ g := by
  have hrat (r : ℚ) : (r.num : ℂ) = r.den * (r : ℂ) := by
    have h : (r.num : ℚ) = r.den * r := by
      have he := (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp r.num_div_den
      linear_combination he
    exact_mod_cast h
  induction g using Polynomial.induction_on with
  | C r => exact ⟨r.den, C r.num, r.den_pos, by simpa using hrat r⟩
  | add f g hf hg =>
    obtain ⟨d, F, hd, hF⟩ := hf
    obtain ⟨e, G, he, hG⟩ := hg
    refine ⟨d*e, C (e : ℤ)*F + C (d : ℤ)*G, Nat.mul_pos hd he, ?_⟩
    simp only [map_add, map_mul, aeval_C, eq_intCast, Int.cast_natCast, hF, hG, Nat.cast_mul]
    simp only [map_natCast, map_intCast, Int.cast_natCast]
    ring
  | monomial n r _ =>
    refine ⟨r.den, C r.num * X^(n+1), r.den_pos, ?_⟩
    simp only [map_mul, aeval_C, map_pow, aeval_X, eq_intCast, eq_ratCast]
    simp only [map_intCast]
    rw [hrat]
    ring

theorem representative {p : ℕ} {ζ : ℂ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (x : K ζ) :
    ∃ (d : ℕ) (f : ℤ[X]), 0 < d ∧ f.natDegree < p.totient ∧
      aeval ζ f = d * (x : ℂ) := by
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral hp).tower_top
  have hx : (x : ℂ) ∈ (K ζ).toSubalgebra := x.property
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g, hg⟩ := hx
  change aeval ζ g = (x : ℂ) at hg
  obtain ⟨d, f, hd, hf⟩ := clear_polynomial ζ g
  refine ⟨d, f %ₘ cyclotomic p ℤ, hd, ?_, ?_⟩
  · have hne : cyclotomic p ℤ ≠ 1 := by
      intro h
      have he := congrArg natDegree h
      rw [natDegree_cyclotomic, natDegree_one] at he
      exact (Nat.totient_pos.mpr hp).ne' he
    simpa only [natDegree_cyclotomic] using natDegree_modByMonic_lt f (cyclotomic.monic p ℤ) hne
  · rw [aeval_modByMonic_eq_self_of_root (by rw [cyclotomic_eq_minpoly hζ hp]; exact minpoly.aeval _ _), hf, hg]

end
end CyclotomicEqualRadii

/-! A descent on a least common denominator excludes an odd valuation at an inert prime. -/
namespace CyclotomicEqualRadii
noncomputable section
open Polynomial
open scoped ComplexConjugate

theorem no_single_prime {p q a t : ℕ} {ζ : ℂ} (hp : 0 < p) (hq : q.Prime)
    (hζ : IsPrimitiveRoot ζ p) (hqp : ¬ q ∣ p) (hmod : (q : ZMod p)^a = -1)
    (ht : ¬ q ∣ t) (x : K ζ) : ‖(x : ℂ)‖^2 ≠ (q*t : ℕ) := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  intro hx
  have hx' : (x : ℂ) * conj (x : ℂ) = (q : ℂ) * t := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, hx]; push_cast; rfl
  let P (d : ℕ) := ∃ f : ℤ[X], 0 < d ∧ f.natDegree < p.totient ∧
    aeval ζ f = d * (x : ℂ)
  have hP : ∃ d, P d := representative hp hζ x
  let d := Nat.find hP
  obtain ⟨f, hd, hdeg, hf⟩ := Nat.find_spec hP
  change 0 < d at hd
  change aeval ζ f = (d : ℂ) * (x : ℂ) at hf
  have hnorm : aeval ζ f * conj (aeval ζ f) = ((q*t*d^2 : ℕ) : ℂ) := by
    rw [hf, map_mul, Complex.conj_natCast]
    push_cast
    linear_combination (d : ℂ)^2 * hx'
  obtain ⟨g, hfg⟩ := inert_divides_numerator hp hζ hqp hmod hdeg
    (b := (q*t*d^2 : ℕ)) (by exact_mod_cast hnorm) (by exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_right q t) (d^2))
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hfv : aeval ζ f = (q : ℂ) * aeval ζ g := by rw [hfg]; simp
  have hcancel : (q : ℂ) * (aeval ζ g * conj (aeval ζ g)) = (t : ℂ)*d^2 := by
    apply mul_left_cancel₀ hq0
    rw [hfv, map_mul, Complex.conj_natCast] at hnorm
    push_cast at hnorm
    linear_combination hnorm
  have hpoly : aeval ζ (C (q : ℤ) * (g * expand ℤ (q^a) g) - C ((t*d^2 : ℕ) : ℤ)) = 0 := by
    rw [map_sub, map_mul, map_mul, expand_eq_comp_X_pow, aeval_comp, map_pow, aeval_X,
      power_eq_conj hp.ne' hζ hmod, ← conj_aeval_int]
    simpa using sub_eq_zero.mpr hcancel
  have hred := cyclotomic_divides_reduction (q := q) hp hζ hpoly
  have hzc : (t : ZMod q) * d^2 = 0 := by
    by_contra hn
    have hj : cyclotomic p (ZMod q) ∣ -C ((t : ZMod q)*d^2) := by
      simpa [Polynomial.map_sub, Polynomial.map_mul] using hred
    have hnn : -C ((t : ZMod q)*d^2) ≠ 0 := neg_ne_zero.mpr (by exact mt C_eq_zero.mp hn)
    have hle := Polynomial.natDegree_le_of_dvd hj hnn
    rw [natDegree_cyclotomic, natDegree_neg, natDegree_C] at hle
    exact (Nat.totient_pos.mpr hp).not_ge hle
  have ht' : (t : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ht
  have hdq := (ZMod.natCast_eq_zero_iff d q).mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hzc).resolve_left ht'))
  obtain ⟨e, he⟩ := hdq
  have hepos : 0 < e := Nat.pos_of_mul_pos_left (he ▸ hd)
  have hed : e < d := by rw [he]; nlinarith [Nat.mul_le_mul_right e (show 2 ≤ q from hq.two_le)]
  have hnew : P e := by
    refine ⟨g, hepos, ?_, ?_⟩
    · rwa [hfg, natDegree_C_mul (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)] at hdeg
    · apply mul_left_cancel₀ hq0
      rw [← hfv, hf, he, Nat.cast_mul]
      ring
  exact (Nat.find_min' hP hnew).not_gt hed

end
end CyclotomicEqualRadii

/-! Arithmetic classification of equal-radius elements of a prime cyclotomic field. -/
namespace CyclotomicEqualRadii
noncomputable section
open scoped ComplexConjugate

theorem necessary_even {p q m : ℕ} {ζ : ℂ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hζ : IsPrimitiveRoot ζ p) (hm : 0 < m)
    (hmod : ∃ a : ℕ, (q : ZMod p)^a = -1) (x : K ζ) (hx : ‖(x : ℂ)‖^2 = (m : ℝ)) :
    Even (m.factorization q) := by
  obtain ⟨a, ha⟩ := hmod
  by_contra hodd
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hodd
  obtain ⟨t, ht⟩ : ∃ t, m = q^(m.factorization q)*t := Nat.ordProj_dvd m q
  have hqt : ¬ q ∣ t := by
    rintro ⟨v, hv⟩
    apply Nat.pow_succ_factorization_not_dvd hm.ne' hq
    refine ⟨v, ?_⟩
    calc
      m = q^(m.factorization q)*t := ht
      _ = q^(m.factorization q+1)*v := by rw [hv, pow_succ]; ring
  have hqnp : ¬ q ∣ p := fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  apply no_single_prime hp.pos hq hζ hqnp ha hqt (x / (q : K ζ)^j)
  change ‖(x : ℂ) / (q : ℂ)^j‖^2 = _
  rw [norm_div, div_pow, hx, norm_pow, Complex.norm_natCast]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [ht, hj]
  push_cast
  field_simp
  ring

theorem two_rational {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (x : K ζ) :
    ∃ r : ℚ, (x : ℂ) = r := by
  have hb : K ζ = ⊥ := by
    apply IntermediateField.adjoin_simple_eq_bot_iff.mpr
    rw [hζ.eq_neg_one_of_two_right]
    exact neg_mem (one_mem _)
  have hx : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := hb.le x.property
  obtain ⟨r, hr⟩ := hx
  exact ⟨r, hr.symm⟩

theorem two_sq (r : ℚ) : ‖(r : ℂ)‖^2 = (r : ℝ)^2 := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem radius_two {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (m : ℕ) :
    (∃ x : K ζ, ‖(x : ℂ)‖^2 = (m : ℝ)) ↔ IsSquare m := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := two_rational hζ x
    rw [hr, two_sq] at hx
    apply Rat.isSquare_natCast_iff.mp
    exact ⟨r, by rw [← sq]; exact_mod_cast hx.symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(n : K ζ), by change ‖(n : ℂ)‖^2 = _; simp [pow_two]⟩

theorem signs_two {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (x y : K ζ) :
    ‖(x : ℂ)‖^2 = ‖(y : ℂ)‖^2 ↔ x = y ∨ x = -y := by
  obtain ⟨r, hr⟩ := two_rational hζ x
  obtain ⟨s, hs⟩ := two_rational hζ y
  constructor
  · intro h
    rw [hr, hs, two_sq, two_sq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h2
    · left; apply Subtype.ext; rw [hr, hs]; exact_mod_cast h1
    · right; apply Subtype.ext; change (x : ℂ) = -(y : ℂ); rw [hr, hs]; exact_mod_cast h2
  · rintro (rfl|rfl) <;> simp

end
end CyclotomicEqualRadii

/-! The two classifications asked by Binzhou Xia. -/
open CyclotomicEqualRadii

theorem OMA.solution : type_of% @OMA.S_mo_107828.main := by
  intro p hp ζ hζ k _
  let m : ℤ := k*p+1
  have hnd : ¬(p : ℤ) ∣ m := by
    intro h
    have hd : (p : ℤ) ∣ 1 := (dvd_add_right (dvd_mul_left (p : ℤ) k)).mp h
    exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt) (by exact_mod_cast hd)
  have hm0 : m ≠ 0 := fun h ↦ hnd (h ▸ dvd_zero _)
  have har (x : K ζ) : OMA.S_mo_107828.atRadius m x ↔ ‖(x : ℂ)‖^2 = (m : ℝ) := by
    simpa only [Rat.cast_intCast, OMA.S_mo_107828.atRadius] using at_radius_iff hp.ne_zero hζ (m : ℚ) x
  have hpos {x : K ζ} (h : OMA.S_mo_107828.atRadius m x) : 0 < m := by
    have he := (har x).mp h
    have h' : (0 : ℝ) ≤ m := he ▸ sq_nonneg _
    exact lt_of_le_of_ne (by exact_mod_cast h') hm0.symm
  refine ⟨equal_radii_iff_rational hp.ne_zero hζ, ?_, ?_⟩
  · change (∃ z, OMA.S_mo_107828.atRadius m z) ↔ OMA.S_mo_107828.admissible p m
    constructor
    · rintro ⟨z, hz⟩
      have hm := hpos hz
      have hn : 0 < m.toNat := by omega
      have hrad : ‖(z : ℂ)‖^2 = (m.toNat : ℝ) := by
        rw [(har z).mp hz]; exact_mod_cast (Int.toNat_of_nonneg hm.le).symm
      refine ⟨hm, ?_⟩
      split
      next h2 => subst p; exact (radius_two hζ _).mp ⟨z, hrad⟩
      next _ =>
        intro q hq hqp ha
        exact necessary_even hp hq hqp hζ hn ha z hrad
    · rintro ⟨hm, had⟩
      have hn : 0 < m.toNat := by omega
      have hpn : ¬p ∣ m.toNat := by
        intro h
        have h' : (p : ℤ) ∣ (m.toNat : ℤ) := by exact_mod_cast h
        exact hnd ((Int.toNat_of_nonneg hm.le) ▸ h')
      have hz : ∃ z : K ζ, ‖(z : ℂ)‖^2 = (m.toNat : ℝ) := by
        split at had
        next h2 => subst p; exact (radius_two hζ _).mpr had
        next h2 => exact admissible_radius hp (by have := hp.two_le; omega) hζ hn hpn had
      obtain ⟨z, h⟩ := hz
      refine ⟨z, (har z).mpr ?_⟩
      rw [h]; exact_mod_cast Int.toNat_of_nonneg hm.le
  · intro z₀ hz₀ z
    change OMA.S_mo_107828.atRadius m z₀ at hz₀
    have hn₀ := (har z₀).mp hz₀
    have hz₀' : z₀ ≠ 0 := by
      rintro rfl
      simp at hn₀
      exact hm0 (by exact_mod_cast hn₀.symm)
    change OMA.S_mo_107828.atRadius m z ↔ _
    rw [har, ← hn₀]
    split
    next h2 => subst p; exact signs_two hζ z z₀
    next h2 =>
      rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact fiber_param hp.ne_zero hζ (by have := hp.two_le; omega) z₀ hz₀' z

