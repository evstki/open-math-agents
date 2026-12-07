import OMAStatements.S_mo_218280

open OMA.S_mo_218280

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  let level (n : ℕ) := {x : DyckWord // x.semilength = n}
  have bounded (n : ℕ) : ∃ k : ℕ, ∀ x y : level n, ρ.dist x y ≤ k := by
    let f (q : level n × level n) := ρ.dist q.1 q.2
    obtain ⟨k, hk⟩ := (Set.finite_range f).bddAbove
    exact ⟨k, fun x y => hk (Set.mem_range_self (x, y))⟩
  choose D hD using bounded
  let penalty (x : DyckWord) : ℝ := 1 / ((depth x : ℝ) + 2)
  have hp (x) : 0 < penalty x := by dsimp [penalty]; positivity
  have hp₁ (x) : penalty x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (depth x : ℝ) + 2)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) (depth x)]
  let radius (x : DyckWord) : ℝ := (D x.semilength : ℝ) + 1 + penalty x
  have hr (x) : 0 < radius x := by
    dsimp only [radius]
    linarith [hp x, Nat.cast_nonneg (α := ℝ) (D x.semilength)]
  have diameter (x y : DyckWord) (h : x.semilength = y.semilength) :
      (ρ.dist x y : ℝ) ≤ radius x := by
    have hb : (ρ.dist x y : ℝ) ≤ D x.semilength := by
      exact_mod_cast hD x.semilength ⟨x, rfl⟩ ⟨y, h.symm⟩
    dsimp only [radius]
    linarith [hp x]
  have shift (x y : DyckWord) (h : x.semilength = y.semilength) :
      radius x ≤ (ρ.dist x y : ℝ) + radius y := by
    by_cases he : x = y
    · simp [he, ρ.self]
    have hn : ρ.dist x y ≠ 0 := fun hz => he (ρ.eq_of_zero x y h hz)
    have h₁ : (1 : ℝ) ≤ ρ.dist x y := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [radius, h]
    linarith [hp₁ x, hp y]
  let d (x y : DyckWord) : ℝ :=
    if x.semilength = y.semilength then ρ.dist x y else radius x + radius y
  have monoDepth (x y z : DyckWord) (hxy : x.semilength ≠ y.semilength)
      (hyz : y.semilength = z.semilength) (hd : depth z < depth y) : d x y < d x z := by
    have hxz : x.semilength ≠ z.semilength := hyz ▸ hxy
    have hd' : (depth z : ℝ) < depth y := by exact_mod_cast hd
    have hp' : penalty y < penalty z :=
      one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left hd' 2)
    simpa only [d, if_neg hxy, if_neg hxz, add_lt_add_iff_left, radius, hyz] using hp'
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, monoDepth, monoDepth _ _ _ (by decide) (by decide) (by decide)⟩
  · intro x y
    by_cases h : x.semilength = y.semilength
    · simp [d, h]
    · simpa only [d, if_neg h] using (add_pos (hr x) (hr y)).le
  · intro x y
    constructor
    · intro hz
      by_cases h : x.semilength = y.semilength
      · exact ρ.eq_of_zero x y h (by simpa [d, h] using hz)
      · exact False.elim ((add_pos (hr x) (hr y)).ne' (by simpa [d, h] using hz))
    · rintro rfl
      simp [d, ρ.self]
  · intro x y
    by_cases h : x.semilength = y.semilength
    · simp [d, h, ρ.symm x y h]
    · simp [d, h, Ne.symm h, add_comm]
  · intro x y z
    by_cases hxy : x.semilength = y.semilength
    · by_cases hyz : y.semilength = z.semilength
      · simp only [d, if_pos hxy, if_pos hyz, if_pos (hxy.trans hyz)]
        exact_mod_cast ρ.triangle x y z hxy hyz
      · have hxz : x.semilength ≠ z.semilength := hxy ▸ hyz
        simp only [d, if_pos hxy, if_neg hyz, if_neg hxz]
        linarith [shift x y hxy]
    · by_cases hyz : y.semilength = z.semilength
      · have hxz : x.semilength ≠ z.semilength := hyz ▸ hxy
        simp only [d, if_neg hxy, if_pos hyz, if_neg hxz, ρ.symm y z hyz]
        linarith [shift z y hyz.symm]
      · simp only [d, if_neg hxy, if_neg hyz]
        split
        · rename_i hxz
          linarith [diameter x z hxz, hr y, hr z]
        · linarith [hr y]
  · intro x y h
    exact if_pos h
