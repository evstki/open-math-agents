import OMAStatements.S_mo_463138

namespace MatroidParityCounts

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def hit (Y : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  Y.filter fun p => ¬ Disjoint p D

lemma hit_witness {Y : Finset (Finset α)} {D p : Finset α} (h : p ∈ hit Y D) :
    ∃ a ∈ p, a ∈ D :=
  Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp h).2 |>.imp
    fun _ ha => Finset.mem_inter.mp ha

lemma hit_card (Y : Finset (Finset α)) (D : Finset α)
    (sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → Disjoint p q) :
    (hit Y D).card ≤ D.card := by
  classical
  let f : (hit Y D) → D := fun p =>
    ⟨(hit_witness p.property).choose, (hit_witness p.property).choose_spec.2⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro p q he
  apply Subtype.ext
  by_contra hn
  have h := congrArg Subtype.val he
  change (hit_witness p.property).choose = (hit_witness q.property).choose at h
  exact Finset.disjoint_left.mp
    (sep p (Finset.mem_filter.mp p.property).1 q (Finset.mem_filter.mp q.property).1 hn)
    (hit_witness p.property).choose_spec.1 (h.symm ▸ (hit_witness q.property).choose_spec.1)

lemma frequency_le (Y : Finset (Finset α)) (D : ι → Finset α)
    (sep : Pairwise fun i j => Disjoint (D i) (D j)) (p : Finset α) :
    (Finset.univ.filter fun i => p ∈ hit Y (D i)).card ≤ p.card := by
  classical
  let s := Finset.univ.filter fun i => p ∈ hit Y (D i)
  have witness (i : ι) (hi : i ∈ s) : ∃ a ∈ p, a ∈ D i :=
    hit_witness (Finset.mem_filter.mp hi).2
  let f : s → p := fun i => ⟨(witness i i.property).choose, (witness i i.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro i j he
  apply Subtype.ext
  by_contra hn
  have h := congrArg Subtype.val he
  change (witness i i.property).choose = (witness j j.property).choose at h
  exact Finset.disjoint_left.mp (sep hn)
    (witness i i.property).choose_spec.2 (h.symm ▸ (witness j j.property).choose_spec.2)

lemma exceptional (Y : Finset (Finset α)) (D : ι → Finset α) (last : ι)
    (sep : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → Disjoint p q)
    (small : ∀ i, i ≠ last → (D i).card ≤ 2) :
    ∃ S ⊆ Y, S.card ≤ 2 * (Fintype.card ι - 1) ∧
      ∀ p ∈ Y, p ∉ S → (Finset.univ.filter fun i => p ∈ hit Y (D i)).card ≤ 1 := by
  classical
  let s := Finset.univ.erase last
  refine ⟨s.biUnion (fun i => hit Y (D i)), ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _
  · have h := Finset.card_biUnion_le_card_mul s (fun i => hit Y (D i)) 2
        (fun i hi => (hit_card Y (D i) sep).trans (small i (Finset.mem_erase.mp hi).1))
    simpa [s, Finset.card_erase_of_mem, Nat.mul_comm] using h
  · intro p _ hp
    suffices h : (Finset.univ.filter fun i => p ∈ hit Y (D i)) ⊆ {last} by
      simpa using Finset.card_le_card h
    intro i hi
    by_contra hn
    exact hp (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_erase.mpr ⟨by simpa using hn, Finset.mem_univ i⟩, (Finset.mem_filter.mp hi).2⟩)

end MatroidParityCounts

namespace MatroidParityRank

variable {α : Type*} [DecidableEq α]

structure Capacity (α : Type*) [DecidableEq α] where
  val : Finset α → ℕ
  mono : Monotone val
  bounded : ∀ s, val s ≤ s.card
  submod : ∀ s t, val (s ∪ t) + val (s ∩ t) ≤ val s + val t

namespace Capacity

variable (f : Capacity α)

lemma zero : f.val ∅ = 0 := Nat.eq_zero_of_le_zero (f.bounded ∅)

lemma union_le (s t : Finset α) : f.val (s ∪ t) ≤ f.val s + f.val t := by
  have := f.submod s t
  omega

def contract (a : Finset α) : Capacity α where
  val s := f.val (a ∪ s) - f.val a
  mono := fun _ _ h => Nat.sub_le_sub_right (f.mono (Finset.union_subset_union_right h)) _
  bounded s := by
    have := f.union_le a s
    have := f.bounded s
    omega
  submod s t := by
    have h := f.submod (a ∪ s) (a ∪ t)
    rw [show (a ∪ s) ∪ (a ∪ t) = a ∪ (s ∪ t) by ext; simp; tauto,
        show (a ∪ s) ∩ (a ∪ t) = a ∪ (s ∩ t) by ext; simp; tauto] at h
    have h₁ := f.mono (Finset.subset_union_left (s₁ := a) (s₂ := s))
    have h₂ := f.mono (Finset.subset_union_left (s₁ := a) (s₂ := t))
    have h₃ := f.mono (Finset.subset_union_left (s₁ := a) (s₂ := s ∪ t))
    have h₄ := f.mono (Finset.subset_union_left (s₁ := a) (s₂ := s ∩ t))
    omega

lemma contract_add (s t : Finset α) :
    (f.contract s).val t + f.val s = f.val (s ∪ t) :=
  Nat.sub_add_cancel (f.mono Finset.subset_union_left)

lemma span_union {a s : Finset α} (has : a ⊆ s) (hv : f.val a = f.val s) (u : Finset α) :
    f.val (a ∪ u) = f.val (s ∪ u) := by
  apply le_antisymm (f.mono (Finset.union_subset_union_left has))
  have h := f.submod s (a ∪ u)
  have hu : s ∪ (a ∪ u) = s ∪ u := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hx => Or.inl (has hx)) Or.inr),
      fun h => h.elim Or.inl (fun hx => Or.inr (Or.inr hx))⟩
  rw [hu] at h
  have hi : a ⊆ s ∩ (a ∪ u) := fun x hx => Finset.mem_inter.mpr ⟨has hx, Finset.mem_union_left _ hx⟩
  have hm := f.mono hi
  omega

end Capacity
end MatroidParityRank

namespace MatroidParityRank
variable {α : Type*} [DecidableEq α]

def Valid (f g : Capacity α) (b : Finset α) : Prop :=
  ∀ t ⊆ b, t.card ≤ f.val t + g.val t

def Split (f g : Capacity α) (b : Finset α) : Prop :=
  ∃ u v : Finset α, u ∪ v = b ∧ Disjoint u v ∧ f.val u = u.card ∧ g.val v = v.card

lemma Split.swap {f g : Capacity α} {b : Finset α} (h : Split f g b) : Split g f b := by
  obtain ⟨u,v,huv,hd,hu,hv⟩ := h
  exact ⟨v,u,Finset.union_comm _ _ |>.trans huv,hd.symm,hv,hu⟩

lemma extend_tight {f g : Capacity α} {b a : Finset α} (ha : a ⊆ b)
    (tight : a.card = f.val a + g.val a) (small : Split f g a)
    (large : Split (f.contract a) (g.contract a) (b \ a)) : Split f g b := by
  obtain ⟨u,v,huv,hd,hu,hv⟩ := small
  obtain ⟨w,z,hwz,he,hw,hz⟩ := large
  have hua : u ⊆ a := huv ▸ Finset.subset_union_left
  have hva : v ⊆ a := huv ▸ Finset.subset_union_right
  have hwb : w ⊆ b \ a := hwz ▸ Finset.subset_union_left
  have hzb : z ⊆ b \ a := hwz ▸ Finset.subset_union_right
  have hca := Finset.card_union_of_disjoint hd
  rw [huv] at hca
  have hfu := f.mono hua
  have hgv := g.mono hva
  have huf : f.val u = f.val a := by omega
  have hvg : g.val v = g.val a := by omega
  have hd₁ : Disjoint u w := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hwb hy)).2 (hua hx)
  have hd₂ : Disjoint v z := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hzb hy)).2 (hva hx)
  refine ⟨u ∪ w, v ∪ z, ?_, ?_, ?_, ?_⟩
  · calc
      (u ∪ w) ∪ (v ∪ z) = (u ∪ v) ∪ (w ∪ z) := by ac_rfl
      _ = b := by rw [huv, hwz]; exact Finset.union_sdiff_of_subset ha
  · refine Finset.disjoint_left.mpr ?_
    intro x h₁ h₂
    rcases Finset.mem_union.mp h₁ with hx | hx <;> rcases Finset.mem_union.mp h₂ with hy | hy
    · exact Finset.disjoint_left.mp hd hx hy
    · exact (Finset.mem_sdiff.mp (hzb hy)).2 (hua hx)
    · exact (Finset.mem_sdiff.mp (hwb hx)).2 (hva hy)
    · exact Finset.disjoint_left.mp he hx hy
  · have hc := f.contract_add a w
    rw [f.span_union hua huf, Finset.card_union_of_disjoint hd₁]
    omega
  · have hc := g.contract_add a z
    rw [g.span_union hva hvg, Finset.card_union_of_disjoint hd₂]
    omega

lemma valid_contract {f g : Capacity α} {b a : Finset α} (ha : a ⊆ b)
    (h : Valid f g b) (tight : a.card = f.val a + g.val a) :
    Valid (f.contract a) (g.contract a) (b \ a) := by
  intro t ht
  have hd : Disjoint a t := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (ht hy)).2 hx
  have hv := h (a ∪ t) (Finset.union_subset ha (ht.trans Finset.sdiff_subset))
  rw [Finset.card_union_of_disjoint hd] at hv
  have := f.contract_add a t
  have := g.contract_add a t
  omega

lemma extend_one {f g : Capacity α} {b : Finset α} {e : α} (he : e ∈ b)
    (hf : f.val {e} = 1)
    (rec : Split (f.contract {e}) g (b.erase e)) : Split f g b := by
  obtain ⟨u,v,huv,hd,hu,hv⟩ := rec
  have eu : e ∉ u := fun h => Finset.notMem_erase e b (huv ▸ Finset.mem_union_left _ h)
  have ev : e ∉ v := fun h => Finset.notMem_erase e b (huv ▸ Finset.mem_union_right _ h)
  refine ⟨insert e u,v,?_,Finset.disjoint_left.mpr ?_,?_,hv⟩
  · rw [Finset.insert_union, huv, Finset.insert_erase he]
  · intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ev hy
    · exact Finset.disjoint_left.mp hd hx hy
  · have hc := f.contract_add {e} u
    rw [Finset.singleton_union] at hc
    rw [Finset.card_insert_of_notMem eu]
    omega

lemma valid_one {f g : Capacity α} {b : Finset α} {e : α} (he : e ∈ b)
    (strict : ∀ t ⊂ b, t.Nonempty → t.card < f.val t + g.val t) :
    Valid (f.contract {e}) g (b.erase e) := by
  intro t ht
  by_cases ht₀ : t.Nonempty
  · have hlt : t ⊂ b := Finset.ssubset_iff_subset_ne.mpr
      ⟨ht.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase e b (ht (h ▸ he))⟩
    have hsl := strict t hlt ht₀
    have h₁ := f.mono (Finset.subset_union_right (s₁ := {e}) (s₂ := t))
    have h₂ := f.contract_add {e} t
    have h₃ := f.bounded {e}
    simp only [Finset.card_singleton] at h₃
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht₀]
    simp

theorem partition (b : Finset α) (f g : Capacity α) (h : Valid f g b) : Split f g b := by
  classical
  induction b using Finset.strongInductionOn generalizing f g with
  | _ b ih =>
    by_cases hb : b.Nonempty
    · by_cases ht : ∃ a ⊂ b, a.Nonempty ∧ a.card = f.val a + g.val a
      · obtain ⟨a,hab,hne,heq⟩ := ht
        have hs : Split f g a := ih a hab f g (fun t hta => h t (hta.trans hab.le))
        have hr : b \ a ⊂ b := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
          obtain ⟨x,hx⟩ := hne
          intro hba
          have hbad : x ∈ b \ a := by rw [hba]; exact hab.le hx
          exact (Finset.mem_sdiff.mp hbad).2 hx⟩
        exact extend_tight hab.le heq hs (ih _ hr _ _ (valid_contract hab.le h heq))
      · have strict : ∀ t ⊂ b, t.Nonempty → t.card < f.val t + g.val t := by
          intro t hs hn
          exact lt_of_le_of_ne (h t hs.le) fun he => ht ⟨t,hs,hn,he⟩
        obtain ⟨e,he⟩ := hb
        have heq := h {e} (Finset.singleton_subset_iff.mpr he)
        have hf := f.bounded {e}
        have hg := g.bounded {e}
        simp only [Finset.card_singleton] at heq hf hg
        by_cases hone : f.val {e} = 1
        · exact extend_one he hone (ih _ (Finset.erase_ssubset he) _ _ (valid_one he strict))
        · have hg1 : g.val {e} = 1 := by omega
          have swapStrict : ∀ t ⊂ b, t.Nonempty → t.card < g.val t + f.val t := by
            intro t hsub hn
            simpa [Nat.add_comm] using strict t hsub hn
          exact (extend_one he hg1 (ih _ (Finset.erase_ssubset he) _ _ (valid_one he swapStrict))).swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
      exact ⟨∅,∅,by simp,by simp,f.zero,g.zero⟩

end MatroidParityRank

namespace MatroidParityRank
variable {α : Type*} [DecidableEq α]

noncomputable def finiteRank (M : Matroid α) (s : Finset α) : ℕ := (M.eRk s).toNat

lemma cast_finiteRank (M : Matroid α) (s : Finset α) : (finiteRank M s : ℕ∞) = M.eRk s := by
  apply ENat.natCast_toNat
  exact ne_top_of_le_ne_top (by simp : (s : Set α).encard ≠ ⊤) (M.eRk_le_encard _)

noncomputable def capacityOf (M : Matroid α) : Capacity α where
  val := finiteRank M
  mono := by
    intro s t h
    have hm := M.eRk_mono (Finset.coe_subset.mpr h)
    rw [← cast_finiteRank M s, ← cast_finiteRank M t] at hm
    exact_mod_cast hm
  bounded s := by
    have h := M.eRk_le_encard (s : Set α)
    rw [← cast_finiteRank, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  submod s t := by
    have h := M.eRk_submod (s : Set α) (t : Set α)
    rw [← Finset.coe_inter, ← Finset.coe_union, ← cast_finiteRank, ← cast_finiteRank,
      ← cast_finiteRank, ← cast_finiteRank] at h
    rw [Nat.add_comm (finiteRank M (s ∪ t))]
    exact_mod_cast h

lemma indep_iff (M : Matroid α) (s : Finset α) : M.Indep s ↔ (capacityOf M).val s = s.card := by
  rw [M.indep_iff_eRk_eq_encard_of_finite s.finite_toSet, ← cast_finiteRank, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

def truncate (f : Capacity α) (n : ℕ) : Capacity α where
  val s := min (f.val s) n
  mono := fun _ _ h => min_le_min_right n (f.mono h)
  bounded s := (min_le_left _ _).trans (f.bounded s)
  submod s t := by
    have hs := f.submod s t
    have hi := f.mono (Finset.inter_subset_left (s₁ := s) (s₂ := t))
    have hj := f.mono (Finset.inter_subset_right (s₁ := s) (s₂ := t))
    omega

lemma disjoint_of_full (f : Capacity α) {s u : Finset α}
    (hs : f.val s = s.card) (hu : (f.contract s).val u = u.card) :
    Disjoint s u ∧ f.val (s ∪ u) = (s ∪ u).card := by
  have hc := f.contract_add s u
  have hb := f.bounded (s ∪ u)
  have hd := Finset.card_union_add_card_inter s u
  have hzero : (s ∩ u).card = 0 := by omega
  have hdis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
  exact ⟨hdis,by omega⟩

lemma exchange_valid (f : Capacity α) {p a b : Finset α} (hpa : Disjoint p a)
    (hx : f.val (p ∪ a) = (p ∪ a).card)
    (full : ∀ t ⊆ b, f.val t = t.card) :
    Valid (f.contract a) (f.contract p) b := by
  intro t ht
  have hs := f.submod (a ∪ t) (p ∪ t)
  have h₁ := f.contract_add a t
  have h₂ := f.contract_add p t
  have ha := f.bounded a
  have hp := f.bounded p
  have hfull := full t ht
  have hbase := Finset.card_union_of_disjoint hpa
  have h₃ := f.mono (show p ∪ a ⊆ (a ∪ t) ∪ (p ∪ t) by intro x h; simp_all only [Finset.mem_union]; tauto)
  have h₄ := f.mono (show t ⊆ (a ∪ t) ∩ (p ∪ t) by intro x h; simp [h])
  omega

theorem symmetric_step (M : Matroid α) (p a b : Finset α) (hpa : Disjoint p a)
    (hsize : (p ∪ a).card = b.card) (hx : M.Indep (p ∪ a : Finset α))
    (hy : M.Indep b) :
    ∃ q ⊆ b, q.card = p.card ∧ Disjoint q a ∧
      M.Indep (a ∪ q : Finset α) ∧ M.Indep ((b \ q) ∪ p : Finset α) := by
  let f := truncate (capacityOf M) b.card
  have full {s : Finset α} (hs : M.Indep s) (hlen : s.card ≤ b.card) : f.val s = s.card := by
    change min ((capacityOf M).val s) b.card = s.card
    rw [(indep_iff M s).mp hs, min_eq_left hlen]
  have hpall := full hx hsize.le
  have hV := exchange_valid f hpa hpall fun t ht => full (hy.subset (Finset.coe_subset.mpr ht)) (Finset.card_le_card ht)
  obtain ⟨q,v,hqv,hd,hq,hv⟩ := partition b (f.contract a) (f.contract p) hV
  have hqb : q ⊆ b := hqv ▸ Finset.subset_union_left
  have hpb : p.card ≤ b.card := hsize ▸ Finset.card_le_card (Finset.subset_union_left (s₁ := p) (s₂ := a))
  have hab : a.card ≤ b.card := hsize ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := p) (s₂ := a))
  obtain ⟨haq, haFull⟩ := disjoint_of_full f (full (hx.subset (Finset.coe_subset.mpr Finset.subset_union_right)) hab) hq
  obtain ⟨hpv, hpFull⟩ := disjoint_of_full f (full (hx.subset (Finset.coe_subset.mpr Finset.subset_union_left)) hpb) hv
  have lifts {s : Finset α} (h : f.val s = s.card) : M.Indep s := by
    apply (indep_iff M s).mpr
    exact ((capacityOf M).bounded _).antisymm (h ▸ min_le_left _ _)
  have bound (s : Finset α) : f.val s ≤ b.card := min_le_right _ _
  have hA := bound (a ∪ q)
  have hB := bound (p ∪ v)
  rw [haFull, Finset.card_union_of_disjoint haq] at hA
  rw [hpFull, Finset.card_union_of_disjoint hpv] at hB
  have h1 := Finset.card_union_of_disjoint hpa
  have h2 := Finset.card_union_of_disjoint hd
  rw [hqv] at h2
  have hbq : b \ q = v := by
    rw [← hqv]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hh, hn⟩
      exact hh.resolve_left hn
    · intro h
      exact ⟨Or.inr h, fun hq' => Finset.disjoint_left.mp hd hq' h⟩
  exact ⟨q,hqb,by omega,haq.symm,lifts haFull,by rw [hbq, Finset.union_comm]; exact lifts hpFull⟩

end MatroidParityRank

namespace MatroidParityBridge
open MatroidParityCounts OMA.S_mo_463138

variable {α : Type} [DecidableEq α]

lemma exchange_lift (M : Matroid α) (Y G : Finset (Finset α)) (D : Finset α)
    (h : M.Indep ((elements Y \ (D : Set α)) ∪ elements G)) :
    M.Indep (elements ((Y \ hit Y D) ∪ G)) := by
  apply h.subset
  intro a ha
  obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.mp ha
  rcases Finset.mem_union.mp hp with hsmall | hgroup
  · obtain ⟨hy, hh⟩ := Finset.mem_sdiff.mp hsmall
    refine Or.inl ⟨Finset.mem_biUnion.mpr ⟨p,hy,hap⟩, ?_⟩
    intro hD
    apply hh
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    exact fun hd => Finset.disjoint_left.mp hd hap hD
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨p,hgroup,hap⟩)

theorem lift_certificate (M : Matroid α) (pairs X Y : Finset (Finset α)) {k : ℕ}
    (hP : IsPairPartition M pairs) (hY : Y ⊆ pairs)
    (groups : Fin k → Finset (Finset α)) (bins : Fin k → Finset α) (last : Fin k)
    (hne : ∀ i, (groups i).Nonempty) (hall : Finset.univ.biUnion groups = X)
    (hsep : ∀ i j, i ≠ j → Disjoint (groups i) (groups j))
    (hbins : Pairwise fun i j => Disjoint (bins i) (bins j))
    (hsz : ∀ i, i ≠ last → (bins i).card ≤ 2)
    (hind : ∀ i, M.Indep ((elements Y \ (bins i : Set α)) ∪ elements (groups i))) :
    ∃ (groups removed : Fin k → Finset (Finset α)) (reusable : Finset (Finset α)),
      (∀ i, (groups i).Nonempty) ∧
      (Finset.univ.biUnion groups = X) ∧
      (∀ i j, i ≠ j → Disjoint (groups i) (groups j)) ∧
      (∀ i, removed i ⊆ Y ∧ M.Indep (elements ((Y \ removed i) ∪ groups i))) ∧
      reusable ⊆ Y ∧ reusable.card ≤ 2 * (k-1) ∧
      (∀ p ∈ Y, p ∉ reusable → removalCount removed p ≤ 1) ∧
      (∀ p ∈ reusable, removalCount removed p ≤ 2) := by
  obtain ⟨S, hSY, hcard, hout⟩ := exceptional Y bins last
    (fun p hp q hq => hP.2.2 p (hY hp) q (hY hq)) hsz
  refine ⟨groups, fun i => hit Y (bins i), S, hne, hall, hsep,
    fun i => ⟨Finset.filter_subset _ _, exchange_lift M Y _ _ (hind i)⟩, hSY,
    by simpa using hcard, hout, ?_⟩
  intro p hp
  exact (frequency_le Y bins hbins p).trans (hP.2.1 p (hY (hSY hp))).le

end MatroidParityBridge

namespace MatroidParityAssembly
open MatroidParityRank MatroidParityBridge OMA.S_mo_463138
variable {α : Type} [DecidableEq α]

def points (X : Finset (Finset α)) : Finset α := X.biUnion id

lemma points_insert (p : Finset α) (X : Finset (Finset α)) :
    points (insert p X) = p ∪ points X := by classical simp [points]

lemma apart_rest {X : Finset (Finset α)} {p : Finset α} (hp : p ∈ X)
    (sep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint a b) :
    Disjoint p (points (X.erase p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hrest
  obtain ⟨q,hq,heq⟩ := Finset.mem_biUnion.mp hrest
  obtain ⟨hne,hqx⟩ := Finset.mem_erase.mp hq
  exact Finset.disjoint_left.mp (sep p hp q hqx hne.symm) he heq

structure Arrangement (M : Matroid α) (n : ℕ) (X : Finset (Finset α)) (B T : Finset α) where
  groups : Fin (n+1) → Finset (Finset α)
  bins : Fin (n+1) → Finset α
  nonempty : ∀ i, (groups i).Nonempty
  cover : Finset.univ.biUnion groups = X
  apart : Pairwise fun i j => Disjoint (groups i) (groups j)
  bins_apart : Pairwise fun i j => Disjoint (bins i) (bins j)
  available : ∀ i, bins i ⊆ B \ T
  small : ∀ i, i ≠ Fin.last n → (bins i).card ≤ 2
  indep : ∀ i, M.Indep ((B \ bins i) ∪ points (groups i) : Finset α)

lemma head_cover {β : Type*} [DecidableEq β] {n : ℕ} (h : Finset β)
    (t : Fin n → Finset β) :
    Finset.univ.biUnion (Fin.cases h t) = h ∪ Finset.univ.biUnion t := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j => exact Or.inr ⟨j,hi⟩
  · rintro (hh | ⟨j,hj⟩)
    · exact ⟨0,hh⟩
    · exact ⟨j.succ,hj⟩

lemma head_apart {β : Type*} [DecidableEq β] {n : ℕ} (h : Finset β)
    (t : Fin n → Finset β) (ht : Pairwise fun i j => Disjoint (t i) (t j))
    (ha : ∀ i, Disjoint h (t i)) :
    Pairwise fun (i j : Fin (n+1)) => Disjoint (Fin.cases (motive := fun _ => Finset β) h t i) (Fin.cases (motive := fun _ => Finset β) h t j) := by
  intro i j hn
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (hn rfl)
    | succ j => exact ha j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (ha i).symm
    | succ j => exact ht (fun he => hn (congrArg Fin.succ he))

theorem allocate (M : Matroid α) (B : Finset α) (hB : M.Indep B) (n : ℕ)
    (X : Finset (Finset α)) (T : Finset α) (hT : T ⊆ B) (hsize : n < X.card)
    (pairs : ∀ p ∈ X, p.card = 2) (sep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → Disjoint p q)
    (hdis : Disjoint T (points X)) (hlen : (points X ∪ T).card = B.card)
    (hind : M.Indep (points X ∪ T : Finset α)) : Nonempty (Arrangement M n X B T) := by
  classical
  induction n generalizing X T with
  | zero =>
    have unique (i j : Fin (0+1)) : i = j := Fin.ext (by omega)
    have hback : B \ (B \ T) = T := by ext x; simp only [Finset.mem_sdiff]; constructor <;> grind
    refine ⟨{ groups := fun _ => X, bins := fun _ => B \ T,
              nonempty := fun _ => Finset.card_pos.mp hsize, cover := by simp,
              apart := fun i j hn => False.elim (hn (unique i j)),
              bins_apart := fun i j hn => False.elim (hn (unique i j)),
              available := fun _ => Finset.Subset.rfl,
              small := fun i hi => False.elim (hi (unique _ _)),
              indep := fun _ => ?_ }⟩
    rw [hback,Finset.union_comm]
    exact hind
  | succ n ih =>
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    let X' := X.erase p
    let a := points X' ∪ T
    have hx' : insert p X' = X := Finset.insert_erase hp
    have hdecomp : p ∪ a = points X ∪ T := by
      change p ∪ (points X' ∪ T) = points X ∪ T
      rw [← Finset.union_assoc, ← points_insert, hx']
    have sub : p ⊆ points X := fun e he => Finset.mem_biUnion.mpr ⟨p,hp,he⟩
    have hpa : Disjoint p a := Finset.disjoint_union_right.mpr
      ⟨apart_rest hp sep, hdis.symm.mono_left sub⟩
    obtain ⟨q,hq,hqsize,hqa,hindNext,hindHead⟩ := symmetric_step M p a B hpa
      ((congrArg Finset.card hdecomp).trans hlen) (hdecomp.symm ▸ hind) hB
    let T' := T ∪ q
    have recShape : points X' ∪ T' = a ∪ q := (Finset.union_assoc _ _ _).symm
    have hqaT : Disjoint q T := hqa.mono_right Finset.subset_union_right
    have hqaX : Disjoint q (points X') := hqa.mono_right Finset.subset_union_left
    have hsX : points X' ⊆ points X := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
    have recDis : Disjoint T' (points X') :=
      Finset.disjoint_union_left.mpr ⟨hdis.mono_right hsX,hqaX⟩
    have hlen' : (points X' ∪ T').card = B.card := by
      rw [recShape, Finset.card_union_of_disjoint hqa.symm, hqsize, Nat.add_comm,
          ← Finset.card_union_of_disjoint hpa, hdecomp, hlen]
    obtain ⟨t⟩ := ih X' T' (Finset.union_subset hT hq)
      (by dsimp [X']; rw [Finset.card_erase_of_mem hp]; omega)
      (fun u hu => pairs u (Finset.mem_of_mem_erase hu))
      (fun u hu v hv => sep u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      recDis hlen' (recShape.symm ▸ hindNext)
    have smallDis (i : Fin (n+1)) : Disjoint {p} (t.groups i) := by
      apply Finset.disjoint_left.mpr
      intro y hy hyi
      obtain rfl := Finset.mem_singleton.mp hy
      have hm : y ∈ Finset.univ.biUnion t.groups := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hyi⟩
      rw [t.cover] at hm
      exact Finset.notMem_erase _ _ hm
    have binDis (i : Fin (n+1)) : Disjoint q (t.bins i) := Finset.disjoint_left.mpr fun _ he hi =>
      (Finset.mem_sdiff.mp (t.available i hi)).2 (Finset.mem_union_right _ he)
    refine ⟨{ groups := Fin.cases {p} t.groups, bins := Fin.cases q t.bins,
              nonempty := Fin.cases (Finset.singleton_nonempty p) t.nonempty,
              cover := by rw [head_cover,t.cover,Finset.singleton_union,hx'],
              apart := head_apart _ _ t.apart smallDis,
              bins_apart := head_apart _ _ t.bins_apart binDis,
              available := ?_, small := ?_, indep := ?_ }⟩
    · refine Fin.cases ?_ ?_
      · exact fun _ he => Finset.mem_sdiff.mpr ⟨hq he, fun ht => Finset.disjoint_left.mp hqaT he ht⟩
      · exact fun i x hx => (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (t.available i hx)).1,
          fun ht => (Finset.mem_sdiff.mp (t.available i hx)).2 (Finset.mem_union_left _ ht)⟩)
    · refine Fin.cases ?_ ?_
      · intro _
        exact (hqsize.trans (pairs p hp)).le
      · intro i hn
        exact t.small i fun he => hn (congrArg Fin.succ he)
    · refine Fin.cases ?_ t.indep
      simpa [points] using hindHead

end MatroidParityAssembly

namespace MatroidParityAssembly
open OMA.S_mo_463138 MatroidParityBridge

lemma points_card {α : Type} [DecidableEq α] {M : Matroid α} {pairs F : Finset (Finset α)}
    (hP : IsPairPartition M pairs) (hF : F ⊆ pairs) : (points F).card = F.card * 2 := by
  unfold points
  rw [Finset.card_biUnion (t := id) (s := F) (fun _ hp _ hq hn => hP.2.2 _ (hF hp) _ (hF hq) hn)]
  exact Finset.sum_const_nat fun p hp => hP.2.1 p (hF hp)

theorem result : type_of% @OMA.S_mo_463138.main := by
  intro α inst M pairs X Y k hP hX hY hx hy hxy hypos hk hdiv
  cases k with
  | zero => omega
  | succ n =>
    have hnx : n < X.card := by
      have hle := Nat.le_of_dvd hypos hdiv
      omega
    obtain ⟨t⟩ := allocate M (points Y) hy n X ∅ (Finset.empty_subset _) hnx
      (fun p hp => hP.2.1 p (hX hp)) (fun p hp q hq => hP.2.2 p (hX hp) q (hX hq))
      (by simp) (by simp only [Finset.union_empty]; rw [points_card hP hX, points_card hP hY,hxy])
      (by simpa [points,elements] using hx)
    have hb (i : Fin (n+1)) : M.Indep ((elements Y \ (t.bins i : Set α)) ∪ elements (t.groups i)) := by
      simpa only [elements, points, Finset.coe_union, Finset.coe_sdiff] using t.indep i
    obtain ⟨G,D,S,hne,hcov,hsep,hi,hs,hn,ho,hr⟩ := lift_certificate M pairs X Y hP hY
      t.groups t.bins (Fin.last n) t.nonempty t.cover (fun _ _ h => t.apart h)
      t.bins_apart t.small hb
    exact ⟨G,D,S,hne,hcov,hsep,hi,hs,by omega,ho,hr⟩

end MatroidParityAssembly

theorem OMA.solution : type_of% @OMA.S_mo_463138.main := MatroidParityAssembly.result
