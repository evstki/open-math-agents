import OMAStatements.S_mo_489081

-- Credit: @evstki
namespace OMA.Disproof_mo_489081

open Polynomial S_mo_489081

abbrev R := (ZMod 2)[X]
abbrev K := RatFunc (ZMod 2)
abbrev L := AlgebraicClosure K

/-- After exchanging the two variables, the polynomial is linear with constant term one. -/
lemma irreducible_Q (n : ℕ) : Irreducible (C (X : R) * X ^ (n + 1) + 1) := by
  apply (MulEquiv.irreducible_iff (Bivariate.swap (R := ZMod 2))).mp
  simpa only [map_add, map_mul, map_pow, map_one, Bivariate.swap_X, Bivariate.swap_Y,
    mul_comm, C_pow, C_1] using
    (irreducible_C_mul_X_add_C (pow_ne_zero (n + 1) (X_ne_zero (R := ZMod 2)))
      (isRelPrime_one_right (x := (X : R) ^ (n + 1))))

lemma height_le {α : L} {p : R[X]} (hp : p.IsPrimitive) (hirr : Irreducible p)
    (hα : aeval α p = 0) (hc : ∀ j, (p.coeff j).natDegree ≤ 1) :
    weilHeight α ≤ 1 / (p.natDegree : ℝ) := by
  unfold weilHeight
  calc
    _ ≤ (((Finset.range (p.natDegree + 1)).sup (fun j => (p.coeff j).natDegree) : ℕ) : ℝ) /
          (p.natDegree : ℝ) := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨q, _, _, _, rfl⟩
        positivity
      · exact ⟨p, hp, hirr, (aeval_map_algebraMap K α p).trans hα, rfl⟩
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.sup_le fun j _ => hc j

lemma denom_eq_one {α : L} {p : R[X]} (hirr : Irreducible p) (hα : aeval α p = 0)
    (hlc : p.leadingCoeff = X) : denomDeg α = 1 := by
  let S := {k : ℕ | ∃ δ : R, δ.Monic ∧ δ.natDegree = k ∧
    IsIntegral R (algebraMap R L δ * α)}
  change sInf S = 1
  have h1 : 1 ∈ S := by
    refine ⟨X, monic_X, natDegree_X, ?_⟩
    simpa only [Algebra.smul_def, hlc] using isIntegral_leadingCoeff_smul p α hα
  have h0 : 0 ∉ S := by
    rintro ⟨δ, hm, hd, hi⟩
    rw [eq_one_of_monic_natDegree_zero hm hd, map_one, one_mul] at hi
    have : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
    have hu := (minpoly.IsIntegrallyClosed.isIntegral_iff_isUnit_leadingCoeff hirr hα).mp hi
    rw [hlc] at hu
    exact irreducible_X.not_isUnit hu
  exact le_antisymm (Nat.sInf_le h1) (Nat.pos_of_ne_zero fun h =>
    h0 (h ▸ Nat.sInf_mem ⟨1, h1⟩))

lemma counterexample (n : ℕ) :
    ∃ α : L, denomDeg α = 1 ∧ weilHeight α ≤ 1 / (n + 1 : ℝ) := by
  let p : R[X] := C X * X ^ (n + 1) + 1
  have hlt : (1 : R[X]).degree < (C (X : R) * X ^ (n + 1)).degree := by
    rw [degree_one, degree_C_mul_X_pow _ X_ne_zero]
    exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n)
  have hd : p.degree = ↑(n + 1) :=
    (degree_add_eq_left_of_degree_lt hlt).trans (degree_C_mul_X_pow _ X_ne_zero)
  have hlc : p.leadingCoeff = X :=
    (leadingCoeff_add_of_degree_lt' hlt).trans (leadingCoeff_C_mul_X_pow _ _)
  have hp : p.IsPrimitive := by
    intro r hr
    apply isUnit_of_dvd_one
    simpa [p, coeff_C_mul, coeff_X_pow] using (C_dvd_iff_dvd_coeff _ _).1 hr 0
  have hinj := Module.IsTorsionFree.trans_faithfulSMul R K L
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective L
    (Module.isTorsionFree_iff_algebraMap_injective.mp hinj) p (ne_of_gt (hd ▸
      WithBot.coe_lt_coe.mpr (Nat.succ_pos n)))
  refine ⟨α, denom_eq_one (irreducible_Q n) hα hlc, ?_⟩
  have hc (j : ℕ) : (p.coeff j).natDegree ≤ 1 := by
    by_cases hj : j = n + 1
    · subst j
      simp [p, coeff_C_mul, coeff_X_pow, coeff_one]
    · simp [p, coeff_C_mul, coeff_X_pow, coeff_one, hj]
      split <;> simp
  simpa only [natDegree_eq_of_degree_eq_some hd, Nat.cast_add, Nat.cast_one] using
    height_le hp (irreducible_Q n) hα hc

lemma denom_le_size (α : L) : (denomDeg α : ℝ) ≤ size α := by
  classical
  unfold size
  apply le_csSup _ (Set.mem_union_right _ (Set.mem_singleton _))
  apply Set.Finite.bddAbove
  apply Set.Finite.union _ (Set.finite_singleton _)
  let p := minpoly K α
  apply ((p.rootSet_finite (Omega (ZMod 2))).image degOmega).subset
  rintro r ⟨β, _, hβ, rfl⟩
  exact ⟨β, (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) α)).mem_rootSet.mpr hβ, rfl⟩

end OMA.Disproof_mo_489081

open OMA.Disproof_mo_489081

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489081.main) := by
  intro h
  obtain ⟨c, _, hc, _, bounds⟩ := h (ZMod 2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨α, hd, hh⟩ := counterexample n
  have hs := denom_le_size α
  rw [hd, Nat.cast_one] at hs
  exact hn.not_ge <| calc
    c = c * 1 := (mul_one c).symm
    _ ≤ c * OMA.S_mo_489081.size α := mul_le_mul_of_nonneg_left hs hc.le
    _ ≤ OMA.S_mo_489081.weilHeight α := (bounds α).1
    _ ≤ 1 / (n + 1 : ℝ) := hh
