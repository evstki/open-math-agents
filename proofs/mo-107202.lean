import OMAStatements.S_mo_107202


/-! A uniform labelled graph extends by an independent subset of earlier vertices. -/
namespace RandomMST
open OMA.S_mo_107202
variable {n : ℕ}

def newAdj (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Fin (n+1) → Fin (n+1) → Prop :=
  Fin.lastCases (Fin.lastCases False (fun j ↦ j ∈ U))
    (fun i ↦ Fin.lastCases (i ∈ U) (fun j ↦ G.Adj i j))

def extend (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : SimpleGraph (Fin (n+1)) where
  Adj := newAdj G U
  symm := ⟨by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [newAdj,G.adj_comm]⟩
  loopless := ⟨by intro i; induction i using Fin.lastCases <;> simp [newAdj]⟩

theorem extend_pair (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (i j : Fin n) :
    (extend G U).Adj i.castSucc j.castSucc ↔ G.Adj i j := by simp [extend,newAdj]

theorem extend_last (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (i : Fin n) :
    (extend G U).Adj i.castSucc (Fin.last n) ↔ i ∈ U := by simp [extend,newAdj]

noncomputable def extendEquiv (n : ℕ) :
    (SimpleGraph (Fin n) × Finset (Fin n)) ≃ SimpleGraph (Fin (n+1)) := by
  classical
  refine ⟨fun x ↦ extend x.1 x.2,fun G ↦ (G.comap Fin.castSucc,Finset.univ.filter
    (fun i ↦ G.Adj i.castSucc (Fin.last n))),?_,?_⟩
  · rintro ⟨G,U⟩
    refine Prod.ext ?_ ?_
    · ext i j; exact extend_pair G U i j
    · ext i; simp [extend_last]
  · intro G
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [extend,newAdj,SimpleGraph.adj_comm]

noncomputable def all (n : ℕ) := Nat.card (SimpleGraph (Fin n))

theorem all_succ (n : ℕ) : all (n+1) = all n * 2^n := by
  rw [all,← Nat.card_congr (extendEquiv n),Nat.card_prod]
  simp [all,Nat.card_eq_fintype_card]

def Good (m : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ i j : Fin n, i.val < m → j.val < m → ¬ G.Adj i j

noncomputable def goodCount (m n : ℕ) := Nat.card {G : SimpleGraph (Fin n) // Good m G}

def embedOld (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : G →g extend G U where
  toFun := Fin.castSucc
  map_rel' := (extend_pair ..).mpr

theorem extend_conn (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hc : G.Connected) (hU : U.Nonempty) : (extend G U).Connected := by
  obtain ⟨k,hk⟩ := hU
  have connects (v : Fin (n+1)) : (extend G U).Reachable k.castSucc v := by
    induction v using Fin.lastCases with
    | last => exact ((extend_last ..).mpr hk).reachable
    | cast i => exact (hc.preconnected k i).map (embedOld G U)
  exact ⟨fun a b ↦ (connects a).symm.trans (connects b)⟩

theorem extend_good {m : ℕ} (hm : m ≤ n) {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hg : Good m G) (hU : U.Nonempty) : Good m (extend G U) := by
  refine ⟨extend_conn _ hg.1 hU,?_⟩
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.val_last,Fin.val_castSucc,not_lt_of_ge hm,false_implies,true_implies,
      implies_true,extend_pair]
  exact hg.2 _ _

theorem base_good (m : ℕ) : 0 < goodCount m (m+1) := by
  classical
  let G := extend (⊥ : SimpleGraph (Fin m)) Finset.univ
  have conn (v : Fin (m+1)) : G.Reachable (Fin.last m) v := by
    induction v using Fin.lastCases with
    | last => exact .rfl
    | cast i => exact ((extend_last _ _ _).mpr (Finset.mem_univ i)).symm.reachable
  refine Finite.card_pos_iff.mpr ⟨G,⟨fun a b ↦ (conn a).symm.trans (conn b)⟩,?_⟩
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [G,extend_pair]

theorem count_nonempty (n : ℕ) : Nat.card {U : Finset (Fin n) // U.Nonempty} = 2^n - 1 := by
  classical
  have he : (Finset.univ.filter (fun U : Finset (Fin n) ↦ U.Nonempty)) = Finset.univ.erase ∅ := by
    ext U; simp [Finset.nonempty_iff_ne_empty]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem good_step (m n : ℕ) (hm : m ≤ n) :
    goodCount m n * (2^n-1) ≤ goodCount m (n+1) := by
  classical
  let f (x : {G : SimpleGraph (Fin n) // Good m G} × {U : Finset (Fin n) // U.Nonempty}) :
      {G : SimpleGraph (Fin (n+1)) // Good m G} :=
    ⟨extend x.1.val x.2.val,extend_good hm x.1.property x.2.property⟩
  have inj : Function.Injective f := by
    intro a b he
    have h := (extendEquiv n).injective (a₁ := (a.1.val,a.2.val)) (a₂ := (b.1.val,b.2.val)) (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  simpa only [Nat.card_prod,count_nonempty,goodCount] using Nat.card_le_card_of_injective f inj

end RandomMST


/-! A fixed star on the first m+1 vertices extends to a connected graph with
a probability bounded below independently of the final graph size. -/
namespace RandomMST

theorem stable_fraction (m : ℕ) (hm : 1 ≤ m) :
    let C := 2 * all (m+1)
    ∀ n : ℕ, m+1 ≤ n → all n ≤ C * goodCount m n := by
  let C := 2*all (m+1)
  have invariant (n : ℕ) (hn : m+1 ≤ n) :
      (2^n+4)*all n ≤ 2^n*(C*goodCount m n) := by
    induction n,hn using Nat.le_induction with
    | base =>
      have x4 : 4 ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m + 1 by omega)
      have good := base_good m
      have hc : 2*all (m+1) ≤ C*goodCount m (m+1) := Nat.le_mul_of_pos_right C good
      calc
        _ ≤ (2^(m+1)+2^(m+1))*all (m+1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2^(m+1)*(2*all (m+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    | succ n hn ih =>
      let x := 2^n
      have x4 : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
      have hx : x-1+1=x := by omega
      have poly : (2*x+4)*x ≤ 2*(x-1)*(x+4) := by nlinarith
      have count := good_step m n (by omega)
      change goodCount m n*(x-1) ≤ goodCount m (n+1) at count
      rw [all_succ,pow_succ]
      change (x*2+4)*(all n*x) ≤ x*2*(C*goodCount m (n+1))
      calc
        _ = ((2*x+4)*x)*all n := by ring
        _ ≤ (2*(x-1)*(x+4))*all n := Nat.mul_le_mul_right _ poly
        _ = 2*(x-1)*((x+4)*all n) := by ring
        _ ≤ 2*(x-1)*(x*(C*goodCount m n)) := Nat.mul_le_mul_left _ ih
        _ = x*2*(C*(goodCount m n*(x-1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)
  change ∀ n : ℕ, m+1 ≤ n → all n ≤ C*goodCount m n
  intro n hn
  have h := invariant n hn
  have h' : 2^n*all n ≤ 2^n*(C*goodCount m n) :=
    (Nat.mul_le_mul_right _ (show 2^n ≤ 2^n+4 by omega)).trans h
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

end RandomMST


/-! Distinct collinear points with a gap of n between two short clusters. -/
namespace RandomMST
open OMA.S_mo_107202 SimpleGraph
variable {n m : ℕ}

def position (m n : ℕ) (i : Fin n) := i.val + if i.val < m then 0 else n
noncomputable def points (m n : ℕ) (i : Fin n) : Plane :=
  EuclideanSpace.single 0 (position m n i : ℝ)

theorem position_strict (m n : ℕ) : StrictMono (position m n) := by
  intro i j hij
  change i.val < j.val at hij
  unfold position
  split <;> split <;> omega

theorem points_inj (m n : ℕ) : Function.Injective (points m n) := by
  intro i j h
  have he := congrArg (fun p : Plane ↦ p 0) h
  simp [points] at he
  exact (position_strict m n).injective he

theorem points_line (m n : ℕ) (i : Fin n) : points m n i 1 = 0 := by
  simp [points]

theorem dist_points {i j : Fin n} (hij : i < j) :
    dist (points m n i) (points m n j) = (position m n j : ℝ) - position m n i := by
  rw [points,points,EuclideanSpace.dist_single_same,Real.dist_eq,abs_of_nonpos]
  · ring
  · exact sub_nonpos.mpr (by exact_mod_cast (position_strict m n hij).le)

noncomputable def term (p : Fin n → Plane) (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := by
  classical
  exact if i < j ∧ G.Adj i j then dist (p i) (p j) else 0

theorem term_nn (p : Fin n → Plane) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ term p G i j := by classical unfold term; split <;> positivity

theorem weight_mono (p : Fin n → Plane) {G H : SimpleGraph (Fin n)} (hle : G ≤ H) :
    weight p G ≤ weight p H := by
  classical
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change term p G i j ≤ term p H i j
  by_cases h : i < j ∧ G.Adj i j
  · simp [term,h, h.1,hle h.2]
  · simpa only [term,if_neg h] using term_nn p H i j

theorem path_weight (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    weight (points m n) (pathGraph n) ≤ 2*(n : ℝ) := by
  classical
  let cut : Fin n := ⟨m-1,by omega⟩
  let cost (i : Fin n) : ℝ := 1 + if i = cut then (n:ℝ) else 0
  have row (i : Fin n) : (∑ j : Fin n, term (points m n) (pathGraph n) i j) ≤ cost i := by
    by_cases hs : i.val+1 < n
    · let j : Fin n := ⟨i.val+1,hs⟩
      have hij : i < j := by change i.val < i.val+1; omega
      have adj : (pathGraph n).Adj i j := pathGraph_adj.mpr (Or.inl rfl)
      rw [Finset.sum_eq_single j]
      · rw [term,if_pos ⟨hij,adj⟩,dist_points hij]
        have cut_iff : i=cut ↔ i.val+1=m := by
          change i=⟨m-1,_⟩ ↔ _
          rw [Fin.ext_iff]; dsimp; omega
        rw [sub_le_iff_le_add]
        simp only [cost,cut_iff,position,show j.val=i.val+1 from rfl]
        split_ifs <;> norm_cast <;> omega
      · intro k _ hne
        have ha : ¬ (i < k ∧ (pathGraph n).Adj i k) := by
          intro h
          have hd := pathGraph_adj.mp h.2
          have hlt : i.val < k.val := h.1
          apply hne
          apply Fin.ext
          change k.val=i.val+1
          omega
        simp [term,ha]
      · simp
    · have ha (j : Fin n) : ¬ (i < j ∧ (pathGraph n).Adj i j) := by
        intro h
        have hlt : i.val < j.val := h.1
        omega
      simp [term,ha,cost]; positivity
  change (∑ i : Fin n, ∑ j : Fin n, term (points m n) (pathGraph n) i j) ≤ _
  calc
    _ ≤ ∑ i : Fin n, cost i := Finset.sum_le_sum (fun i _ ↦ row i)
    _ = 2*(n:ℝ) := by simp [cost,Finset.sum_add_distrib,two_mul]

theorem lower_weight {G T : SimpleGraph (Fin n)} (hg : Good m G) (ht : T ≤ G)
    (conn : T.Connected) (hmn : m < n) (hm : 0 < m) :
    (m:ℝ)*n ≤ weight (points m n) T := by
  classical
  have : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  let row (i : Fin n) := ∑ j : Fin n, term (points m n) T i j
  have row_nn (i : Fin n) : 0 ≤ row i := Finset.sum_nonneg (fun j _ ↦ term_nn ..)
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn.le
  have cheap (i : Fin m) : (n:ℝ) ≤ row (emb i) := by
    obtain ⟨j,hj⟩ := conn.preconnected.exists_adj_of_nontrivial (emb i)
    have hi : (emb i).val < m := i.isLt
    have hjm : ¬ j.val < m := fun h ↦ hg.2 _ _ hi h (ht hj)
    have hij : emb i < j := by change (emb i).val < j.val; omega
    calc
      _ ≤ term (points m n) T (emb i) j := by
        rw [term,if_pos ⟨hij,hj⟩,dist_points hij]
        rw [le_sub_iff_add_le]
        simp only [position,if_neg hjm,if_pos hi,Nat.add_zero]
        exact_mod_cast (show n+(emb i).val ≤ j.val+n by omega)
      _ ≤ row (emb i) := Finset.single_le_sum (fun k _ ↦ term_nn (points m n) T (emb i) k) (Finset.mem_univ j)
  change _ ≤ ∑ i : Fin n, row i
  calc
    _ = ∑ _ : Fin m, (n:ℝ) := by simp
    _ ≤ ∑ i : Fin m, row (emb i) := Finset.sum_le_sum (fun i _ ↦ cheap i)
    _ = ∑ i ∈ Finset.univ.map emb, row i := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ row_nn i)

end RandomMST


namespace RandomMST
open OMA.S_mo_107202 SimpleGraph

theorem bad_of_good (a : ℝ) (ha : 0 < a) {m n : ℕ} (hm : 2*a < (m:ℝ))
    (hmn : m < n) (G : SimpleGraph (Fin n)) (hg : Good m G) :
    expensive a (points m n) G := by
  have hmr : (0:ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hmr
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have conn : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  obtain ⟨B,hB,hTree⟩ := conn.exists_isTree_le
  refine ⟨hg.1,B,hTree,?_⟩
  intro T ht hT
  have hb := (weight_mono (points m n) hB).trans (path_weight m n hm0 hmn.le)
  have hlo := lower_weight hg ht hT.connected hmn hm0
  calc
    _ ≤ a*(2*(n:ℝ)) := mul_le_mul_of_nonneg_left hb ha.le
    _ = (2*a)*(n:ℝ) := by ring
    _ < (m:ℝ)*n := mul_lt_mul_of_pos_right hm (by exact_mod_cast hn)
    _ ≤ _ := hlo

theorem counterexample : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  obtain ⟨m,hm⟩ := exists_nat_gt (2*a)
  have hr : (0:ℝ) < m := by linarith
  have hm0 : 1 ≤ m := by exact_mod_cast (show (0:ℝ) < m from hr)
  have hC : 0 < all (m+1) := Finite.card_pos
  refine ⟨2*all (m+1),m+1,by positivity,?_⟩
  intro n hn
  refine ⟨points m n,points_inj ..,points_line m n,?_⟩
  let f (G : {G : SimpleGraph (Fin n) // Good m G}) :
      {G : SimpleGraph (Fin n) // expensive a (points m n) G} :=
    ⟨G.val,bad_of_good a ha hm hn G.val G.property⟩
  have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun q : {G : SimpleGraph (Fin n) // expensive a (points m n) G} ↦ q.val) h)
  exact (stable_fraction m hm0 n hn).trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f hi))

end RandomMST

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := RandomMST.counterexample
