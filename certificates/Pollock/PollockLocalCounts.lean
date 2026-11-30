import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import FormalConjectures.Wikipedia.PollocksConjecture

/-! Collision counting and fiber identities adapted from Cameron-Lyons,
TwoTetrahedralResidues.lean, commit 0291546753c957b9ff6b5efdb257684ef7ae9740.

For T(i) = i(i+1)(i+2)/6, the identity T(6k−1) = 36k³−k relates the
polynomial counts to ordinary tetrahedral numbers. We bound the number
of exceptional two-element fibers, lift regular pairs while preserving
their residues, and combine the lower bounds by Chinese remaindering.

The cubic is a Dickson polynomial of degree three. For general value-set
formulas see W.-S. Chou, J. Gomez-Calderon and G. L. Mullen,
“Value sets of Dickson polynomials over finite fields”, J. Number Theory
30 (1988). Here the needed cardinality bound is proved by elementary counting. -/
namespace PollockLocalCounts
open Finset
open scoped Pointwise

private def f {R : Type*} [Ring R] (x : R) := x^3-x

private def collisions {R : Type*} [Fintype R] [Field R] [DecidableEq R] : Finset (R × R) :=
  univ.filter fun v => f v.1 = f v.2

/-- All off-diagonal collisions lie on x²+xy+y²=1. Lines through (0,1)
cover its points with x nonzero using one point per slope. -/
private theorem collision_bound {R : Type*} [Fintype R] [Field R] [DecidableEq R]
    (h3 : (3:R) ≠ 0) : (collisions (R := R)).card ≤ 2*Fintype.card R+2 := by
  classical
  let diag := (univ : Finset R).image fun x => (x,x)
  let point (s : R) := -(1+2*s)/(1+s+s^2)
  let line := (univ : Finset R).image fun s => (point s,s*point s+1)
  let ends : Finset (R × R) := {(0,1),(0,-1)}
  have cover : collisions ⊆ (diag ∪ line) ∪ ends := by
    rintro ⟨x,y⟩ h
    have he := (mem_filter.mp h).2
    change x^3-x = y^3-y at he
    by_cases hxy : x=y
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
    have hcon : x^2+x*y+y^2=1 := by
      have : (x-y)*(x^2+x*y+y^2-1)=0 := by linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy))
    by_cases hx : x=0
    · subst x
      have : (y-1)*(y+1)=0 := by linear_combination hcon
      rcases mul_eq_zero.mp this with h | h
      · have hy := sub_eq_zero.mp h
        subst y; exact mem_union_right _ (by simp [ends])
      · have hy : y = -1 := eq_neg_of_add_eq_zero_left h
        subst y; exact mem_union_right _ (by simp [ends])
    let s := (y-1)/x
    have hy : y=s*x+1 := by dsimp [s]; rw [div_mul_cancel₀ _ hx]; ring
    rw [hy] at hcon
    have hf : x*((1+s+s^2)*x+(1+2*s))=0 := by linear_combination hcon
    have hlin := (mul_eq_zero.mp hf).resolve_left hx
    have hd : 1+s+s^2 ≠ 0 := by
      intro h
      have ht : 1+2*s=0 := by simpa [h] using hlin
      apply h3
      linear_combination 4*h - (1+2*s)*ht
    have hp : point s=x := by
      apply (div_eq_iff hd).mpr
      linear_combination -hlin
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨s,mem_univ _,by rw [hp,← hy]⟩))
  have dcard : diag.card ≤ Fintype.card R := by simpa [diag] using
    (card_image_le (s := (univ : Finset R)) (f := fun x => (x,x)))
  have lcard : line.card ≤ Fintype.card R := by simpa [line] using
    (card_image_le (s := (univ : Finset R)) (f := fun s => (point s,s*point s+1)))
  have ecard : ends.card ≤ 2 := Finset.card_le_two
  have h := card_le_card cover
  have := card_union_le (diag ∪ line) ends
  have := card_union_le diag line
  omega

theorem image_bound (p : ℕ) [hp : Fact p.Prime] (h3 : (3 : ZMod p) ≠ 0) :
    2*p ≤ 3*((univ : Finset (ZMod p)).image f).card + 4 := by
  classical
  let S := (univ : Finset (ZMod p)).image f
  let fiber (a : ZMod p) := univ.filter fun x => f x = a
  have total : ∑ a ∈ S, (fiber a).card = p := by
    simpa [S,fiber] using (card_eq_sum_card_image (f := f) (s := (univ : Finset (ZMod p)))).symm
  have weights : ∑ a ∈ S, (fiber a).card^2 = (collisions (R := ZMod p)).card := by
    let C := collisions (R := ZMod p)
    have ht := card_eq_sum_card_fiberwise (f := fun v : ZMod p × ZMod p => f v.1)
      (s := C) (t := S) (fun v _ => mem_image.mpr ⟨v.1,mem_univ _,rfl⟩)
    rw [ht]
    apply Finset.sum_congr rfl
    intro a ha
    have hset : C.filter (fun v => f v.1 = a) = fiber a ×ˢ fiber a := by
      ext ⟨x,y⟩
      simp [C,collisions,fiber]
      aesop
    rw [hset,card_product,pow_two]
  have hbound := collision_bound (R := ZMod p) h3
  rw [ZMod.card] at hbound
  let crit := (univ : Finset (ZMod p)).filter fun x => 3*x^2 = 1
  have hcrit : crit.card ≤ 2 := by
    by_cases hn : crit.Nonempty
    · obtain ⟨c,hc⟩ := hn
      have hsub : crit ⊆ {c,-c} := by
        intro x hx
        have he : (3 : ZMod p)*(x-c)*(x+c) = 0 := by
          linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hc).2
        rcases mul_eq_zero.mp he with h | h
        · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3))) 
        · simp [eq_neg_of_add_eq_zero_left h]
      exact (card_le_card hsub).trans card_le_two
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hdbl : S.filter (fun a => (fiber a).card = 2) ⊆ crit.image f := by
    intro a ha
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (mem_filter.mp ha).2
    have fx : f x = a := (mem_filter.mp (show x ∈ fiber a by rw [he]; simp)).2
    have fy : f y = a := (mem_filter.mp (show y ∈ fiber a by rw [he]; simp)).2
    have conic : x^2+x*y+y^2=1 := by
      have h : (x-y)*(x^2+x*y+y^2-1)=0 := by
        unfold f at fx fy
        linear_combination fx-fy
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy))
    let z := -(x+y)
    have fz : f z = a := by
      unfold f at fx ⊢
      dsimp [z]
      linear_combination fx-(2*x+y)*conic
    have hz : z ∈ fiber a := mem_filter.mpr ⟨mem_univ _,fz⟩
    rw [he,mem_insert,mem_singleton] at hz
    rcases hz with hz | hz
    · refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,fx⟩
      dsimp [z] at hz
      linear_combination conic+(y-x)*hz
    · refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,fy⟩
      dsimp [z] at hz
      linear_combination conic+(x-y)*hz
  have hcount := (card_le_card hdbl).trans ((card_image_le).trans hcrit)
  have pointwise (t : ℕ) : 4*t ≤ t^2+3+(if t=2 then 1 else 0) := by
    by_cases ht : t ≤ 3
    · interval_cases t <;> decide
    · have ht' : 4 ≤ t := by omega
      exact (show 4*t ≤ t^2 by simpa [pow_two] using Nat.mul_le_mul_right t ht').trans (by omega)
  have hh := sum_le_sum (s := S) (fun a _ => pointwise (fiber a).card)
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, total, weights] at hh
  simp only [sum_const, nsmul_eq_mul, sum_boole] at hh
  have hh' : 4*p ≤ (collisions (R := ZMod p)).card + S.card*3 + (S.filter (fun a => (fiber a).card = 2)).card := by exact_mod_cast hh
  change 2*p ≤ 3*S.card + 4
  omega

/-- The cubic whose positive integral values are T(6k−1). -/
def g {R : Type*} [Ring R] (x : R) := 36*x^3-x

def regularPairs (p : ℕ) [Fact p.Prime] (n : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.filter fun w => g w.1 + g w.2 = n ∧ 108*w.1^2-1 ≠ 0

/-- At least (p−8)/3 regular ordered pairs in every fiber, in addition to
the qualitative local solubility result. -/
theorem pair_count (p : ℕ) [hp : Fact p.Prime] (n : ZMod p) :
    p ≤ 3*(regularPairs p n).card+8 := by
  classical
  by_cases hsmall : p ≤ 8
  · omega
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd (by decide : 0 < 6) ((ZMod.natCast_eq_zero_iff 6 p).mp hz)
    omega
  have h3 : (3 : ZMod p) ≠ 0 := fun he => h6 (by linear_combination 2*he)
  let S := (univ : Finset (ZMod p)).image f
  let R := S.image (fun x => 6*n-x)
  have hsize : 2*p ≤ 3*S.card+4 := image_bound p h3
  have hR : R.card = S.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hu : (S ∪ R).card ≤ p := by simpa using (S ∪ R).card_le_univ
  have hsum := card_union_add_card_inter S R
  have scale (z : ZMod p) : 6*g (z/6) = f z := by
    unfold g f
    field_simp
    ring
  have sub : S ∩ R ⊆ (regularPairs p n).image (fun w => 6*g w.1) := by
    intro z hz
    obtain ⟨a,_,ha⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (mem_inter.mp hz).2
    obtain ⟨b,_,hb⟩ := mem_image.mp hv
    let x := a/6
    let y := b/6
    have hx : 6*g x = z := (scale a).trans ha
    have hxy : g x+g y=n := by
      apply mul_left_cancel₀ h6
      rw [mul_add,hx,show 6*g y=v from (scale b).trans hb]
      linear_combination -hv'
    by_cases bad : 108*x^2-1=0
    · have fix : g (-2*x) = g x := by unfold g; linear_combination -3*x*bad
      have reg : 108*(-2*x)^2-1 ≠ 0 := by
        intro h
        apply h3
        linear_combination h-4*bad
      exact mem_image.mpr ⟨(-2*x,y),mem_filter.mpr ⟨mem_univ _,⟨by change g (-2*x)+g y=n; rwa [fix],reg⟩⟩,by change 6*g (-2*x)=z; rwa [fix]⟩
    · exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_univ _,hxy,bad⟩,hx⟩
  have hcap := (card_le_card sub).trans card_image_le
  omega

private def der {R : Type*} [Ring R] (x : R) := 108*x^2-1

private theorem lift_preserving (p : ℕ) [hp : Fact p.Prime] (n b a : ℤ)
    (hm : (p:ℤ) ∣ g a+g b-n) (hr : ((der a : ℤ) : ZMod p) ≠ 0) (e : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(e+1) ∣ g x+g b-n ∧ ((der x : ℤ) : ZMod p) ≠ 0 ∧ (x : ZMod p) = (a : ZMod p) := by
  induction e with
  | zero => exact ⟨a,by simpa using hm,hr,rfl⟩
  | succ e ih =>
    obtain ⟨x,⟨j,hj⟩,hu,hx⟩ := ih
    let P := (p:ℤ)^(e+1)
    have hP : (P : ZMod p) = 0 := by simp [P]
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(j:ZMod p)/((der x:ℤ):ZMod p))
    have hstep : (p:ℤ) ∣ j+t*der x+P*(108*x*t^2+36*P*t^3) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hP,zero_mul,add_zero,ht,div_mul_cancel₀ _ hu,add_neg_cancel]
    obtain ⟨u,hu'⟩ := hstep
    refine ⟨x+P*t, ⟨u, ?_⟩, ?_, ?_⟩
    · change g (x+P*t)+g b-n = (P*p)*u
      change g x+g b-n = P*j at hj
      unfold g at hj ⊢; unfold der at hu'
      linear_combination hj + P*hu'
    · unfold der at hu ⊢
      push_cast at hu ⊢
      simpa only [hP,zero_mul,add_zero] using hu

    · push_cast
      simpa only [hP, zero_mul, add_zero] using hx

/-- One regular base pair survives with every lift of its second coordinate. -/
theorem lift_first (p e : ℕ) [hp : Fact p.Prime] (n b : ℤ) (a : ZMod p)
    (he : g a + g (b : ZMod p) = (n : ZMod p)) (hr : 108*a^2-1 ≠ 0) :
    ∃ z : ℤ, (g (z : ZMod (p^(e+1)))+g (b : ZMod (p^(e+1)))=(n : ZMod (p^(e+1)))) ∧
      (z : ZMod p) = a := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  have hm : (p:ℤ) ∣ g a+g b-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [g] using sub_eq_zero.mpr he
  obtain ⟨z,hz,_,hza⟩ := lift_preserving p n b a hm (by simpa [der] using hr) e
  refine ⟨z,sub_eq_zero.mp ?_,hza⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (g z+g b-n) (p^(e+1))).mpr (by exact_mod_cast hz)
  simpa [g] using h

def pairSolutions (m : ℕ) [NeZero m] (n : ZMod m) : Finset (ZMod m × ZMod m) :=
  univ.filter fun w => g w.1+g w.2=n

theorem uniform_regular (p : ℕ) [hp : Fact p.Prime] (n : ZMod p) :
    p ≤ 6*(regularPairs p n).card := by
  by_cases large : 16 ≤ p
  · have := pair_count p n
    omega
  have : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    have h := hp.out
    interval_cases p <;> norm_num at *
  rcases this with h|h|h|h|h|h <;> subst p <;> revert n <;> decide +kernel +revert

theorem prime_power_count (p e : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    p^(e+1) ≤ 6*(pairSolutions (p^(e+1)) (n : ZMod (p^(e+1)))).card := by
  classical
  let M := p^(e+1)
  let S := regularPairs p (n : ZMod p)
  let U := {w // w ∈ S} × Fin (p^e)
  let b (i : U) := i.1.val.2.val + p*i.2.val
  have hb (i : U) : b i < M := by
    have h0 := ZMod.val_lt i.1.val.2
    have h1 := i.2.isLt
    have h2 : p*(i.2.val+1) ≤ p*(p^e) := Nat.mul_le_mul_left _ h1
    dsimp [b,M]
    rw [pow_succ']
    nlinarith
  have hb0 (i : U) : (b i : ZMod p) = i.1.val.2 := by simp [b]
  have liftable (i : U) :
      ∃ z : ℤ, g (z : ZMod M)+g (b i : ZMod M)=(n : ZMod M) ∧ (z : ZMod p)=i.1.val.1 := by
    have hi := (mem_filter.mp i.1.property).2
    have he : g i.1.val.1 + g ((b i : ℤ) : ZMod p) = (n : ZMod p) := by simpa [hb0] using hi.1
    simpa [M] using lift_first p e n (b i : ℤ) i.1.val.1 he hi.2
  let output (i : U) : ZMod M × ZMod M := ((liftable i).choose,b i)
  let π := ZMod.castHom (show p ∣ M from dvd_pow_self _ (by omega)) (ZMod p)
  have first (i : U) : π (output i).1 = i.1.val.1 := by
    change π ((liftable i).choose : ZMod M) = _
    rw [map_intCast]
    exact (liftable i).choose_spec.2
  have second (i : U) : (output i).2.val = b i := ZMod.val_natCast_of_lt (hb i)
  have inj : Function.Injective output := by
    intro i j hij
    have h1 : i.1.val.1 = j.1.val.1 := (first i).symm.trans ((congrArg (fun w => π (Prod.fst w)) hij).trans (first j))
    have hij' : b i = b j := (second i).symm.trans ((congrArg (fun w => (Prod.snd w).val) hij).trans (second j))
    have h2 : i.1.val.2 = j.1.val.2 := (hb0 i).symm.trans ((congrArg (fun t : ℕ => (t : ZMod p)) hij').trans (hb0 j))
    have h3 : i.2.val = j.2.val := by
      dsimp [b] at hij'
      rw [h2] at hij'
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel hij')
    exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) (Fin.ext h3)
  have sub : (univ : Finset U).image output ⊆ pairSolutions M (n : ZMod M) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(liftable i).choose_spec.1⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  have hreg : p ≤ 6*S.card := uniform_regular p _
  change p^(e+1) ≤ 6*(pairSolutions M (n : ZMod M)).card
  rw [pow_succ']
  nlinarith [Nat.mul_le_mul_right (p^e) hreg]

private theorem product_count {a b : ℕ} [NeZero a] [NeZero b] (hc : a.Coprime b)
    (n : ZMod (a*b)) :
    let E := ZMod.chineseRemainder hc
    (pairSolutions a (E n).1).card * (pairSolutions b (E n).2).card ≤
      (pairSolutions (a*b) n).card := by
  classical
  let E := ZMod.chineseRemainder hc
  let A := pairSolutions a (E n).1
  let B := pairSolutions b (E n).2
  let merge (w : (ZMod a × ZMod a) × (ZMod b × ZMod b)) :=
    (E.symm (w.1.1,w.2.1), E.symm (w.1.2,w.2.2))
  have inj : Function.Injective merge := by
    rintro ⟨⟨x,y⟩,z,w⟩ ⟨⟨x',y'⟩,z',w'⟩ h
    have h1 := E.symm.injective (congrArg Prod.fst h)
    have h2 := E.symm.injective (congrArg Prod.snd h)
    cases h1; cases h2; rfl
  have sub : (A ×ˢ B).image merge ⊆ pairSolutions (a*b) n := by
    rintro t ht
    obtain ⟨⟨⟨x,y⟩,z,w⟩,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply E.injective
    dsimp [merge]
    simp only [g,map_add,map_sub,map_mul,map_ofNat,map_pow,RingEquiv.apply_symm_apply]
    exact Prod.ext (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h := card_le_card sub
  rwa [card_image_of_injective _ inj,card_product] at h

private def ModBound (m : ℕ) : Prop := ∀ [NeZero m] (n : ZMod m),
    m ≤ 6^m.primeFactors.card*(pairSolutions m n).card

private theorem bound_one : ModBound 1 := by
  intro h n
  have hn : n=0 := Subsingleton.elim _ _
  subst n
  have hpos : (pairSolutions 1 0).Nonempty := ⟨(0,0),by simp [pairSolutions,g]⟩
  simpa using hpos

/-- The number of pair representations at every modulus m is at least
m divided by six to the number of distinct prime divisors of m. -/
theorem all_moduli (m : ℕ) : ∀ [NeZero m] (n : ZMod m),
    m ≤ 6^m.primeFactors.card*(pairSolutions m n).card := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro hz; exact (hz.out rfl).elim
  | prime_pow p e hp =>
    let : Fact p.Prime := ⟨hp⟩
    cases e with
    | zero =>
      change ModBound (p^0)
      rw [pow_zero]
      exact bound_one
    | succ e =>
      intro hm n
      obtain ⟨v,rfl⟩ := ZMod.intCast_surjective n
      simpa [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp] using prime_power_count p e v
  | coprime a b ha hb hc ihA ihB =>
    intro hm n
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    let E := ZMod.chineseRemainder hc
    have h := Nat.mul_le_mul (ihA (E n).1) (ihB (E n).2)
    have h' := product_count hc n
    rw [hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors,pow_add]
    exact h.trans (by
      rw [mul_mul_mul_comm]
      exact Nat.mul_le_mul_left _ h')

/-- Counting ordered quadruples by their last two coordinates. -/
def fourCount (m : ℕ) [NeZero m] (n : ZMod m) : ℕ :=
  ∑ z : ZMod m, ∑ w : ZMod m, (pairSolutions m (n-g z-g w)).card

theorem four_count_lower (m : ℕ) [NeZero m] (n : ZMod m) :
    m^3 ≤ 6^m.primeFactors.card * fourCount m n := by
  unfold fourCount
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have h := sum_le_sum (s := (univ : Finset (ZMod m))) (fun z _ =>
    sum_le_sum (s := (univ : Finset (ZMod m))) (fun w _ => all_moduli m (n-g z-g w)))
  simpa [pow_succ,mul_assoc] using h

private theorem shifted_index (k : ℕ) :
    (PollocksConjecture.tetrahedral (6*k+5) : ℤ) = g ((k:ℤ)+1) := by
  unfold PollocksConjecture.tetrahedral
  rw [show (6*k+5)*(6*k+5+1)*(6*k+5+2) = ((6*k+5)*(k+1)*(6*k+7))*6 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 6)]
  push_cast; unfold g; ring

private def indexAt (m B : ℕ) (z : ZMod m) : ℕ :=
  6*(B+(z-(B+1 : ℕ)).val)+5

private theorem index_value {m : ℕ} [NeZero m] (B : ℕ) (z : ZMod m) :
    (PollocksConjecture.tetrahedral (indexAt m B z) : ZMod m) = g z := by
  let k := B+(z-(B+1 : ℕ)).val
  have hk : ((k : ZMod m)+1)=z := by simp [k]; ring
  have he := congrArg (fun a : ℤ => (a : ZMod m)) (shifted_index k)
  simpa [indexAt,k,g] using (show (PollocksConjecture.tetrahedral (6*k+5) : ZMod m)=g z by
    simpa [g,hk] using he)

private theorem index_inj (m B : ℕ) [NeZero m] : Function.Injective (indexAt m B) := by
  intro x y h
  unfold indexAt at h
  have hval : (x-(B+1 : ℕ)).val = (y-(B+1 : ℕ)).val := by omega
  exact sub_left_inj.mp (ZMod.val_injective m hval)

/-- The indices 5 modulo 6 in one complete block of m consecutive such indices. -/
def indices (m B : ℕ) : Finset ℕ := (range m).image fun k => 6*(B+k)+5

/-- Actual ordered quadruples of ordinary tetrahedral indices in the specified block. -/
def ordinaryQuads (m B : ℕ) (n : ZMod m) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let I := indices m B
  ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun v =>
    ((PollocksConjecture.tetrahedral v.1.1 : ZMod m) + PollocksConjecture.tetrahedral v.1.2 +
      PollocksConjecture.tetrahedral v.2.1 + PollocksConjecture.tetrahedral v.2.2) = n

/-- Every residue has at least m³ / 6^ω(m) representations in every complete
block of m ordinary tetrahedral indices that are 5 modulo 6. -/
theorem ordinary_count_lower (m B : ℕ) [NeZero m] (n : ZMod m) :
    m^3 ≤ 6^m.primeFactors.card * (ordinaryQuads m B n).card := by
  classical
  let U := (zw : ZMod m × ZMod m) × {xy // xy ∈ pairSolutions m (n-g zw.1-g zw.2)}
  let I := indexAt m B
  let pack (i : U) := ((I i.2.val.1,I i.2.val.2),(I i.1.1,I i.1.2))
  have memI (a : ZMod m) : I a ∈ indices m B :=
    mem_image.mpr ⟨_, mem_range.mpr (ZMod.val_lt (a-((B+1 : ℕ) : ZMod m))),rfl⟩
  have mem (i : U) : pack i ∈ ordinaryQuads m B n := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨memI _,memI _⟩,
      mem_product.mpr ⟨memI _,memI _⟩⟩,?_⟩
    dsimp only [pack,I]
    simp only [index_value]
    have he := (mem_filter.mp i.2.property).2
    linear_combination he
  have inj : Function.Injective pack := by
    rintro ⟨⟨z,w⟩,⟨⟨x,y⟩,hx⟩⟩ ⟨⟨z',w'⟩,⟨⟨x',y'⟩,hy⟩⟩ h
    have h1 := index_inj m B (congrArg (fun t => t.1.1) h)
    have h2 := index_inj m B (congrArg (fun t => t.1.2) h)
    have h3 := index_inj m B (congrArg (fun t => t.2.1) h)
    have h4 := index_inj m B (congrArg (fun t => t.2.2) h)
    cases h1; cases h2; cases h3; cases h4; rfl
  have hc := Fintype.card_le_of_injective (fun i : U => (⟨pack i,mem i⟩ : {x // x ∈ ordinaryQuads m B n}))
    (fun _ _ eq => inj (congrArg Subtype.val eq))
  simp only [U,Fintype.card_sigma,Fintype.card_coe,Fintype.sum_prod_type] at hc
  exact (four_count_lower m n).trans (Nat.mul_le_mul_left _ hc)

private theorem prime_factor_loss (r m : ℕ) (hr : 1 ≤ r) (hm : 0 < m) :
    r^m.primeFactors.card ≤ r^r*m := by
  let S := m.primeFactors.filter fun p => p < r
  let L := m.primeFactors \ S
  have small : S ⊆ range r := fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hc : S.card ≤ r := by simpa using card_le_card small
  have hl : r^L.card ≤ ∏ p ∈ L, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun p hp => ?_)
    obtain ⟨hm',hs⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hs (mem_filter.mpr ⟨hm',h⟩))
  have hprod : ∏ p ∈ L, p ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sdiff_subset).trans m.prod_primeFactors_dvd
  have hsum : L.card+S.card = m.primeFactors.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← hsum,pow_add,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hr hc) (hl.trans (Nat.le_of_dvd hm hprod))

/-- In integer form, the local counts are bounded below by a constant
depending only on k times m to the power 3−1/k. -/
theorem near_cubic_count (m B k : ℕ) [hm : NeZero m] (hk : 0 < k) (n : ZMod m) :
    m^(3*k-1) ≤ (6^k)^(6^k) * (ordinaryQuads m B n).card^k := by
  have hl := prime_factor_loss (6^k) m (Nat.succ_le_of_lt (pow_pos (by decide) k)) (Nat.pos_of_ne_zero hm.out)
  have h := Nat.pow_le_pow_left (ordinary_count_lower m B n) k
  rw [← pow_mul m 3 k, mul_pow, ← pow_mul 6 m.primeFactors.card k, mul_comm m.primeFactors.card k, pow_mul 6 k m.primeFactors.card] at h
  have hs : 3*k = (3*k-1)+1 := by omega
  rw [hs,pow_succ] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hm.out)
  calc
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

end PollockLocalCounts
#print axioms PollockLocalCounts.image_bound

#print axioms PollockLocalCounts.pair_count

#print axioms PollockLocalCounts.prime_power_count

#print axioms PollockLocalCounts.four_count_lower

#print axioms PollockLocalCounts.ordinary_count_lower

#print axioms PollockLocalCounts.near_cubic_count
