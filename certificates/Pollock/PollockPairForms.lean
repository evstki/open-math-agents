import FormalConjectures.Wikipedia.PollocksConjecture

/-! Pair sums and differences for the four-tetrahedral-number problem. -/

open PollocksConjecture

namespace PollockPairForms

private theorem six_tetrahedral (a : ℕ) : 6 * tetrahedral a = a*(a+1)*(a+2) := by
  have hd : 6 ∣ a*(a+1)*(a+2) := by
    have h := Nat.factorial_dvd_ascFactorial a 3
    simpa [Nat.factorial, Nat.ascFactorial, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  exact Nat.mul_div_cancel' hd

private theorem pair_identity (a d : ℕ) :
    let u := 2*a+d+2
    24*(tetrahedral a + tetrahedral (a+d)) + 4*u = u^3+3*u*d^2 := by
  dsimp
  nlinarith only [six_tetrahedral a, six_tetrahedral (a+d)]

/-- For shifted indices a+1 and b+1, u is their sum and x their absolute difference. -/
def Admissible (u x : ℕ) : Prop := x+2 ≤ u ∧ u%2 = x%2

private theorem encode_pair (a b : ℕ) :
    ∃ u x, Admissible u x ∧
      24*(tetrahedral a+tetrahedral b)+4*u = u^3+3*u*x^2 := by
  wlog hab : a ≤ b generalizing a b
  · simpa [Nat.add_comm (tetrahedral b) (tetrahedral a)] using this b a (by omega)
  let d := b-a
  have he : b = a+d := by dsimp [d]; omega
  refine ⟨2*a+d+2,d,⟨by omega,by omega⟩,?_⟩
  conv_lhs => rw [show tetrahedral b = tetrahedral (a+d) from congrArg _ he]
  exact pair_identity a d

private theorem decode_pair {u x : ℕ} (h : Admissible u x) :
    ∃ a b, 24*(tetrahedral a+tetrahedral b)+4*u = u^3+3*u*x^2 := by
  obtain ⟨hu,hpar⟩ := h
  let a := (u-x-2)/2
  have he : 2*a+x+2 = u := by dsimp [a]; omega
  exact ⟨a,a+x,he ▸ pair_identity a x⟩

/-- An exact binary quadratic form test for four ordinary tetrahedral summands.
The two admissibility conditions ensure that recovered indices are nonnegative integers. -/
theorem four_sum_iff (n : ℕ) :
    n ∉ NotSumOfFourTetrahedral ↔
      ∃ u v x y : ℕ, Admissible u x ∧ Admissible v y ∧
        24*n+4*(u+v) = u^3+v^3+3*u*x^2+3*v*y^2 := by
  classical
  change (¬ ∀ f : Fin 4 → ℕ, n ≠ ∑ i, tetrahedral (f i)) ↔ _
  push Not
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨u,x,hx,ex⟩ := encode_pair (f 0) (f 1)
    obtain ⟨v,y,hy,ey⟩ := encode_pair (f 2) (f 3)
    refine ⟨u,v,x,y,hx,hy,?_⟩
    rw [Fin.sum_univ_four] at hf
    omega
  · rintro ⟨u,v,x,y,hx,hy,hn⟩
    obtain ⟨a,b,hab⟩ := decode_pair hx
    obtain ⟨c,d,hcd⟩ := decode_pair hy
    refine ⟨![a,b,c,d],?_⟩
    simp [Fin.sum_univ_four]
    omega

private def blockWitness : Fin 18 → ℕ × ℕ × ℕ :=
  ![(125,219,92), (153,213,3), (181,194,20), (176,196,63), (112,227,53), (77,234,5), (149,215,0), (149,215,1), (151,213,51), (114,227,42), (149,215,2), (153,213,4), (49,236,24), (51,236,0), (51,236,1), (177,197,36), (149,215,3), (51,236,2)]

private theorem block_eq : ∀ i : Fin 18, let w := blockWitness i
    2242049+i.val = tetrahedral w.1+tetrahedral w.2.1+tetrahedral w.2.2 := by decide +kernel

/-- These blocks of eighteen consecutive four-sums recur at every tetrahedral translate. -/
theorem eighteen_four_sums (k : ℕ) (i : Fin 18) :
    tetrahedral k+2242049+i.val ∉ NotSumOfFourTetrahedral := by
  intro bad
  let w := blockWitness i
  apply bad ![k,w.1,w.2.1,w.2.2]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hi := block_eq i
  change 2242049+i.val = tetrahedral w.1+tetrahedral w.2.1+tetrahedral w.2.2 at hi
  omega

end PollockPairForms
#print axioms PollockPairForms.four_sum_iff

#print axioms PollockPairForms.eighteen_four_sums
