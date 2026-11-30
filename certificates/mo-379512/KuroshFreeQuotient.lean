import KuroshResidualFree

/-!
The integral-matrix and ping-pong lemmas below, from `SL` through
`depth_all_one`, are by GitHub contributor i-kacba. Used under Apache 2.0.
Source: https://github.com/lefttosolve2/open-math-agents/pull/149146
Revision: 6e9a106d733e87c1e7a8599852694326cc8b847b.
The free quotient, its universal property, and the application to our
explicit free quotients of H are by evstki with Codex.
-/
open scoped Matrix Pointwise Function commutatorElement
namespace KuroshFreeQuotient

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private def shear (c k : ℤ) : SL :=
  ⟨!![1 + c*k, -(c*c*k); k, 1 - c*k], by simp [Matrix.det_fin_two_of]; ring⟩

private theorem shear_inv (c k : ℤ) : (shear c k)⁻¹ = shear c (-k) := by
  apply Subtype.ext
  change Matrix.adjugate (!![1 + c*k, -(c*c*k); k, 1 - c*k] : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1 + c*(-k), -(c*c*(-k)); -k, 1 - c*(-k)]
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private abbrev first (g : SL) : ℤ := g.1 0 0
private abbrev second (g : SL) : ℤ := g.1 1 0

private theorem column_ne_zero (g : SL) : first g ≠ 0 ∨ second g ≠ 0 := by
  by_contra! h
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  change first g * g.1 1 1 - g.1 0 1 * second g = 1 at hd
  rw [h.1, h.2, zero_mul, mul_zero, sub_zero] at hd
  exact zero_ne_one hd

private theorem shear_first_col (c k : ℤ) (g : SL) :
    second (shear c k * g) = k * (first g - c * second g) + second g ∧
    first (shear c k * g) - c * second (shear c k * g) = first g - c * second g := by
  change ((shear c k).1 * g.1) 1 0 = k * (first g - c * second g) + second g ∧
    ((shear c k).1 * g.1) 0 0 - c * ((shear c k).1 * g.1) 1 0 = first g - c * second g
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two, first, second]
  constructor <;> ring

private def gen (i : ℕ) : SL := shear (2 * (i : ℤ)) 4

private def plus (i : ℕ) : Set SL :=
  {g | |4 * (first g - 2 * (i : ℤ) * second g) - second g| < |second g|}

private def minus (i : ℕ) : Set SL :=
  {g | second g ≠ 0 ∧ |4 * (first g - 2 * (i : ℤ) * second g) + second g| ≤ |second g|}

private theorem plus_nonempty (i : ℕ) : (plus i).Nonempty := by
  let c : ℤ := 2 * i
  refine ⟨⟨!![1 + 4*c, c; 4, 1], by simp [Matrix.det_fin_two_of]; ring⟩, ?_⟩
  change |4 * ((1 + 4*c) - c * 4) - 4| < 4
  have : 4 * (1 + 4*c - c*4) - 4 = 0 := by ring
  rw [this, abs_zero]
  decide

private theorem band_disjoint {i j : ℕ} (hij : i ≠ j) (g : SL)
    (hy : second g ≠ 0)
    (hi : 2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g|)
    (hj : 2 * |first g - 2 * (j : ℤ) * second g| ≤ |second g|) : False := by
  have hsub : (first g - 2*(i : ℤ)*second g) - (first g - 2*(j : ℤ)*second g) =
      (2 * ((j : ℤ) - (i : ℤ))) * second g := by ring
  have h := abs_sub_le (first g - 2*(i : ℤ)*second g) 0 (first g - 2*(j : ℤ)*second g)
  simp only [sub_zero, zero_sub, abs_neg] at h
  rw [hsub, abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide] at h
  have hz : ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
  have hmul := mul_le_mul_of_nonneg_right (Int.one_le_abs hz) (abs_nonneg (second g))
  have hp := abs_pos.mpr hy
  rw [mul_assoc] at h
  omega

private theorem plus_band {i : ℕ} {g : SL} (h : g ∈ plus i) :
    second g ≠ 0 ∧ 2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g| := by
  change |4 * (first g - 2 * (i : ℤ) * second g) - second g| < |second g| at h
  constructor
  · intro hy
    simp [hy] at h
    exact (mul_nonneg (by decide : (0 : ℤ) ≤ 4) (abs_nonneg _)).not_gt h
  · let x := first g - 2 * (i : ℤ) * second g
    let y := second g
    have h' := abs_add_le (4*x-y) y
    rw [sub_add_cancel, abs_mul, show |(4 : ℤ)| = 4 by decide] at h'
    change |4*x-y| < |y| at h
    change 2*|x| ≤ |y|
    omega

private theorem minus_band {i : ℕ} {g : SL} (h : g ∈ minus i) :
    2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g| := by
  let x := first g - 2 * (i : ℤ) * second g
  let y := second g
  have h' := abs_sub_le (4*x+y) 0 y
  simp only [sub_zero, zero_sub, abs_neg] at h'
  rw [add_sub_cancel_right, abs_mul, show |(4 : ℤ)| = 4 by decide] at h'
  have hb : |4*x+y| ≤ |y| := h.2
  change 2*|x| ≤ |y|
  omega

private theorem plus_disjoint : Pairwise (Disjoint on plus) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun g hi hj =>
    band_disjoint hij g (plus_band hi).1 (plus_band hi).2 (plus_band hj).2

private theorem minus_disjoint : Pairwise (Disjoint on minus) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun g hi hj =>
    band_disjoint hij g hi.1 (minus_band hi) (minus_band hj)

private theorem cross_disjoint (i j : ℕ) : Disjoint (plus i) (minus j) := by
  by_cases hij : i = j
  · subst j
    apply Set.disjoint_left.mpr
    intro g hg hg'
    let x := first g - 2 * (i : ℤ) * second g
    let y := second g
    have hx : |4*x-y| < |y| := hg
    have hy : |4*x+y| ≤ |y| := hg'.2
    have h := abs_sub_le (4*x+y) 0 (4*x-y)
    simp only [sub_zero, zero_sub, abs_neg] at h
    rw [show (4*x+y)-(4*x-y) = 2*y by ring, abs_mul, show |(2 : ℤ)| = 2 by decide] at h
    omega
  · exact Set.disjoint_left.mpr fun g hi hj =>
      band_disjoint hij g hj.1 (plus_band hi).2 (minus_band hj)

private theorem gen_to_plus (i : ℕ) {g : SL} (h : g ∉ minus i) : gen i * g ∈ plus i := by
  let c : ℤ := 2 * i
  let x := first g - c * second g
  let y := second g
  have ac := shear_first_col c 4 g
  have ha : |y| < |4*x+y| := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rcases column_ne_zero g with hx | hn
        · simpa [x, y, show second g = 0 from hy] using hx
        · exact (hn hy).elim
      simpa [hy] using abs_pos.mpr (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) hx)
    · exact lt_of_not_ge fun hh => h ⟨hy, hh⟩
  change |4 * (first (shear c 4 * g) - c * second (shear c 4 * g)) -
    second (shear c 4 * g)| < |second (shear c 4 * g)|
  rw [ac.2, ac.1]
  change |4*x-(4*x+y)| < |4*x+y|
  simpa [show 4*x-(4*x+y) = -y by ring] using ha

private theorem inv_to_minus (i : ℕ) {g : SL} (h : g ∉ plus i) : (gen i)⁻¹ * g ∈ minus i := by
  let c : ℤ := 2 * i
  let x := first g - c * second g
  let y := second g
  have ac := shear_first_col c (-4) g
  have ha : |y| ≤ |4*x-y| := le_of_not_gt h
  have hy' : -4*x+y ≠ 0 := by
    intro h0
    rw [show 4*x-y = 0 by omega, abs_zero] at ha
    have hcol := column_ne_zero g
    have hz : y = 0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg y))
    change second g = 0 at hz
    have hx : first g = 0 := by
      dsimp [x, y] at h0
      rw [hz, mul_zero, sub_zero, add_zero] at h0
      omega
    exact hcol.elim (fun h => h hx) (fun h => h hz)
  change (shear c 4)⁻¹ * g ∈ minus i
  rw [shear_inv]
  change second (shear c (-4) * g) ≠ 0 ∧
    |4 * (first (shear c (-4) * g) - c * second (shear c (-4) * g)) +
      second (shear c (-4) * g)| ≤ |second (shear c (-4) * g)|
  rw [ac.2, ac.1]
  change -4*x+y ≠ 0 ∧ |4*x+(-4*x+y)| ≤ |-4*x+y|
  refine ⟨hy', ?_⟩
  rwa [show 4*x+(-4*x+y) = y by ring, show -4*x+y = -(4*x-y) by ring, abs_neg]

private def evenPart : SL →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

private theorem gen_even (i : ℕ) : evenPart (gen i) = 1 := by
  apply Subtype.ext
  change (gen i).1.map (fun x : ℤ => (x : ZMod 2)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
  have h4 : (4 : ZMod 2) = 0 := by decide
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [gen, shear, Int.cast_add, Int.cast_sub, Int.cast_mul, h4]

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private def depth (n : ℕ) (g : SL) : Prop :=
  ∃ x : Mat, g.1 - 1 = (2 : ℤ)^n • x

private theorem even_depth {g : SL} (h : evenPart g = 1) : depth 1 g := by
  have hdiv : ∀ i j : Fin 2, (2 : ℤ) ∣ g.1 i j - (1 : Mat) i j := by
    intro i j
    have heq := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) => A.1 i j) h
    change (g.1 i j : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j at heq
    have hc : ((g.1 i j - (1 : Mat) i j : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      simpa [Matrix.one_apply] using heq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  choose x hx using hdiv
  refine ⟨x, ?_⟩
  ext i j
  change g.1 i j - (1 : Mat) i j = ((2 : ℤ)^1) • x i j
  rw [pow_one, zsmul_eq_mul]
  exact hx i j

private theorem comm_depth {n : ℕ} {a b : SL} (ha : depth n a) (hb : depth 1 b) :
    depth (n + 1) ⁅a, b⁆ := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hc : a.1 * b.1 - b.1 * a.1 = (2 : ℤ)^(n+1) • (x*y-y*x) := by
    rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy, pow_one, pow_succ]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, smul_sub]
    rw [mul_comm (2 : ℤ) ((2 : ℤ)^n)]
    abel
  have cancel : (b.1 * a.1) * a⁻¹.val * b⁻¹.val = (1 : Mat) := by
    change (b * a * a⁻¹ * b⁻¹).val = 1
    simp [mul_assoc]
  refine ⟨(x*y-y*x) * a⁻¹.val * b⁻¹.val, ?_⟩
  change a.1 * b.1 * a⁻¹.val * b⁻¹.val - 1 = _
  rw [← cancel, ← sub_mul, ← sub_mul, hc, smul_mul_assoc, smul_mul_assoc]

private theorem depth_all_one {g : SL} (h : ∀ n, depth n g) : g = 1 := by
  apply Subtype.ext
  change g.1 = 1
  apply sub_eq_zero.mp
  ext i j
  let k : ℤ := (g.1 - 1) i j
  change k = 0
  by_contra hk
  obtain ⟨x, hx⟩ := h (k.natAbs + 1)
  have hd : (2 : ℤ)^(k.natAbs+1) ∣ k := by
    refine ⟨x i j, ?_⟩
    exact congrArg (fun A : Mat => A i j) hx
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  have hl : k.natAbs < 2 ^ (k.natAbs + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1 < 2))
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hle := Nat.le_of_dvd hpos hd'
  exact hl.not_ge (by norm_num [Int.natAbs_pow] at hle ⊢; exact hle)


private theorem relation (i : ℕ) : ⁅KuroshComparison.a (i+1), KuroshComparison.b i⁆ =
    KuroshComparison.a i := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := KuroshComparison.relG) (Set.mem_range_self i)
  have push {K L : Type} [Group K] [Group L] (f : K →* L) (u v : K) :
      ⁅f u,f v⁆ = f (KuroshH.comm u v) := by simp [KuroshH.comm,commutatorElement_def]
  exact (push (PresentedGroup.mk KuroshComparison.relG) (FreeGroup.of (Sum.inl (i+1)))
    (FreeGroup.of (Sum.inr i))).trans h

private def freeMatrix {ι : Type} [Encodable ι] : FreeGroup ι →* SL :=
  FreeGroup.lift (fun i => gen (Encodable.encode i))

private theorem freeMatrix_injective {ι : Type} [Encodable ι] [Nontrivial ι] :
    Function.Injective (freeMatrix (ι := ι)) := by
  apply FreeGroup.injective_lift_of_ping_pong _ (fun i => plus (Encodable.encode i))
      (fun i => minus (Encodable.encode i))
  · exact fun i => plus_nonempty _
  · exact fun _ _ h => plus_disjoint (Encodable.encode_injective.ne h)
  · exact fun _ _ h => minus_disjoint (Encodable.encode_injective.ne h)
  · exact fun i j => cross_disjoint _ _
  · intro i
    rintro _ ⟨g,hg,rfl⟩
    exact gen_to_plus _ hg
  · intro i
    rintro _ ⟨g,hg,rfl⟩
    exact inv_to_minus _ hg

private theorem freeMatrix_even {ι : Type} [Encodable ι] (x : FreeGroup ι) :
    evenPart (freeMatrix x) = 1 := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp [freeMatrix,gen_even]
  | inv_of i ih => simp [ih]
  | mul x y hx hy => simp [hx,hy]

private theorem countable_killed {ι : Type} [Encodable ι] [Nontrivial ι] (f : KuroshComparison.G →* FreeGroup ι) (i : ℕ) :
    f (KuroshComparison.a i) = 1 := by
  let u := freeMatrix.comp f
  have hs : ∀ n j, depth (n+1) (u (KuroshComparison.a j)) := by
    intro n
    induction n with
    | zero => exact fun j => even_depth (freeMatrix_even (f (KuroshComparison.a j)))
    | succ n ih =>
      intro j
      have h := comm_depth (ih (j+1)) (even_depth (freeMatrix_even (f (KuroshComparison.b j))))
      change depth _ ⁅u (KuroshComparison.a (j+1)), u (KuroshComparison.b j)⁆ at h
      rwa [← map_commutatorElement, relation] at h
  apply freeMatrix_injective
  rw [map_one]
  apply depth_all_one
  intro n
  cases n with
  | zero => exact ⟨(u (KuroshComparison.a i)).1 - 1, by simp [u]⟩
  | succ n => exact hs n i

private theorem finite_letters {ι : Type*} (x : FreeGroup ι) :
    ∃ s : List ι, ∀ h : FreeGroup ι →* FreeGroup ι,
      (∀ i ∈ s, h (FreeGroup.of i) = FreeGroup.of i) → h x = x := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨[],fun h _ => map_one h⟩
  | of i => exact ⟨[i],fun _ h => h i (by simp)⟩
  | inv_of i ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,fun h e => by rw [map_inv,hs h e]⟩
  | mul x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s++t,fun h e => by rw [map_mul,hs h (fun i hi => e i (by simp [hi])),
      ht h (fun i hi => e i (by simp [hi]))]⟩

private theorem all_killed {ι : Type*} (f : KuroshComparison.G →* FreeGroup ι) (i : ℕ) : f (KuroshComparison.a i) = 1 := by
  classical
  obtain ⟨s,hs⟩ := finite_letters (f (KuroshComparison.a i))
  let encode : FreeGroup ι →* FreeGroup ℕ := FreeGroup.lift fun j => FreeGroup.of (s.idxOf j)
  let decode : FreeGroup ℕ →* FreeGroup ι :=
    FreeGroup.lift fun n => (s[n]?).elim 1 FreeGroup.of
  have h := hs (decode.comp encode) (fun j hj => by simp [encode,decode,List.getElem?_idxOf hj])
  have he := countable_killed (encode.comp f) i
  change encode (f (KuroshComparison.a i)) = 1 at he
  simpa [MonoidHom.comp_apply,he] using h.symm

private def forgetLetters : ℕ ⊕ ℕ → FreeGroup ℕ := Sum.elim (fun _ => 1) FreeGroup.of

/-- Quotient to the free group on the b-generators. -/
def forgetA : KuroshComparison.G →* FreeGroup ℕ :=
  PresentedGroup.toGroup (f := forgetLetters) (by
    rintro _ ⟨i,rfl⟩
    simp [KuroshH.comm,forgetLetters])

theorem forgetA_surjective : Function.Surjective forgetA := by
  let s : FreeGroup ℕ →* KuroshComparison.G := FreeGroup.lift KuroshComparison.b
  have h : forgetA.comp s = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [s,forgetA,forgetLetters,KuroshComparison.b]
  exact fun x => ⟨s x, DFunLike.congr_fun h x⟩

/-- Every homomorphism to a free group of arbitrary rank factors
uniquely through the explicit quotient deleting all a-generators. -/
theorem free_factor_unique {ι : Type*}
    (f : KuroshComparison.G →* FreeGroup ι) :
    ∃! u : FreeGroup ℕ →* FreeGroup ι, u.comp forgetA = f := by
  let u := FreeGroup.lift (fun i => f (KuroshComparison.b i))
  have hu : u.comp forgetA = f := by
    apply PresentedGroup.ext
    rintro (i | i)
    · change u (forgetA (KuroshComparison.a i)) = f (KuroshComparison.a i)
      rw [all_killed f i]
      simp [KuroshComparison.a,forgetA,forgetLetters]
    · simp [u,forgetA,forgetLetters,KuroshComparison.b]
  refine ⟨u,hu,?_⟩
  intro v hv
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := forgetA_surjective x
  exact DFunLike.congr_fun (hv.trans hu.symm) g


/-- The quotient detects exactly the elements seen by maps to free groups. -/
theorem killed_by_all_iff (g : KuroshComparison.G) :
    (∀ (ι : Type) (f : KuroshComparison.G →* FreeGroup ι), f g = 1) ↔ forgetA g = 1 := by
  constructor
  · intro h; exact h ℕ forgetA
  · intro h ι f
    obtain ⟨u,hu,_⟩ := free_factor_unique f
    rw [← hu, MonoidHom.comp_apply, h, map_one]

/-- G admits no injective homomorphism into H. -/
theorem no_embedding (f : KuroshComparison.G →* KuroshH.H) : ¬ Function.Injective f := by
  intro hf
  have h : f (KuroshComparison.a 0) ≠ 1 := fun e =>
    KuroshComparison.first_nontrivial (hf (e.trans (map_one f).symm))
  obtain ⟨N,hN⟩ := KuroshH.residually_free _ h
  exact hN (all_killed ((KuroshH.cut N).comp f) 0)

end KuroshFreeQuotient
#print axioms KuroshFreeQuotient.no_embedding
#print axioms KuroshFreeQuotient.free_factor_unique
