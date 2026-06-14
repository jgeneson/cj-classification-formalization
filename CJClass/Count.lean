import CJClass.Classification

/-!
# Counting the Carmo-Jones obligation operators
-/

namespace CJClass

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma obC_ne_zeroOp [Nonempty W] (C : Finset W) : obC C ≠ zeroOp := by
  intro h
  have hmem : (univ : Finset W) ∈ obC C univ := by
    rw [mem_obC]
    refine ⟨inter_subset_left, ?_⟩
    rw [univ_inter]
    exact univ_nonempty
  rw [h] at hmem
  exact (notMem_empty _) hmem

lemma obC_injective [Nontrivial W] : Function.Injective (obC : Finset W → Op W) := by
  intro C C' h
  ext w
  -- it suffices to prove the forward implication and use symmetry
  suffices H : ∀ (D D' : Finset W), obC D = obC D' → w ∈ D → w ∈ D' by
    exact ⟨H C C' h, H C' C h.symm⟩
  intro D D' hDD' hwD
  by_contra hwD'
  -- consider the set univ \ {w}
  have hwsdiff_mem : (univ \ {w} : Finset W) ∈ obC D' univ := by
    rw [mem_obC]
    constructor
    · rw [univ_inter]
      intro x hx
      rw [mem_sdiff, mem_singleton]
      refine ⟨mem_univ _, ?_⟩
      rintro rfl
      exact hwD' hx
    · rw [univ_inter]
      -- univ \ {w} is nonempty since W is nontrivial
      obtain ⟨v, hv⟩ := exists_ne w
      exact ⟨v, by rw [mem_sdiff, mem_singleton]; exact ⟨mem_univ _, hv⟩⟩
  have hwsdiff_not : (univ \ {w} : Finset W) ∉ obC D univ := by
    rw [mem_obC, univ_inter]
    rintro ⟨hsub, _⟩
    have : w ∈ (univ \ {w} : Finset W) := hsub hwD
    rw [mem_sdiff, mem_singleton] at this
    exact this.2 rfl
  have hcong : obC D univ = obC D' univ := congrFun hDD' univ
  rw [hcong] at hwsdiff_not
  exact hwsdiff_not hwsdiff_mem

lemma setOf_CJ_eq :
    {ob : Op W | CJ ob} = insert zeroOp (Set.range (obC : Finset W → Op W)) := by
  ext ob
  rw [Set.mem_setOf_eq, classification_iff, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (h | ⟨C, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨C, h.symm⟩
  · rintro (h | ⟨C, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨C, h.symm⟩

theorem card_CJ [Nontrivial W] :
    Set.ncard {ob : Op W | CJ ob} = 2 ^ (Fintype.card W) + 1 := by
  rw [setOf_CJ_eq]
  have hnotmem : zeroOp ∉ Set.range (obC : Finset W → Op W) := by
    rintro ⟨C, hC⟩
    exact obC_ne_zeroOp C hC
  have hfin : (Set.range (obC : Finset W → Op W)).Finite := Set.finite_range _
  rw [Set.ncard_insert_of_notMem hnotmem hfin]
  rw [Set.ncard_range_of_injective obC_injective, Nat.card_eq_fintype_card, Fintype.card_finset]

/-- When `W` is empty, every context is `∅` and `obC C ∅ = ∅`, so `obC C = zeroOp`. -/
theorem card_CJ_zero [IsEmpty W] : Set.ncard {ob : Op W | CJ ob} = 1 := by
  rw [setOf_CJ_eq]
  -- the range of obC is contained in {zeroOp}
  have hzero : ∀ C : Finset W, obC C = zeroOp := by
    intro C
    funext X
    -- X = ∅ since W is empty
    have hX : X = (∅ : Finset W) := by
      apply Finset.eq_empty_of_forall_notMem
      intro x
      exact (IsEmpty.false x).elim
    rw [hX, zeroOp]
    apply Finset.eq_empty_of_forall_notMem
    intro Y hY
    rw [mem_obC] at hY
    have hne := hY.2
    rw [empty_inter] at hne
    exact not_nonempty_empty hne
  have hrange : Set.range (obC : Finset W → Op W) = {zeroOp} := by
    ext ob
    rw [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨C, rfl⟩; exact hzero C
    · rintro rfl; exact ⟨∅, hzero ∅⟩
  rw [hrange, Set.insert_eq_self.2 (by rw [Set.mem_singleton_iff])]
  exact Set.ncard_singleton _

/-- When `|W| = 1`, all `obC C` coincide, so `Set.range obC = {obC ∅}` and total is 2. -/
theorem card_CJ_one (h : Fintype.card W = 1) :
    Set.ncard {ob : Op W | CJ ob} = 2 := by
  haveI : Nonempty W := Fintype.card_pos_iff.1 (by rw [h]; norm_num)
  rw [setOf_CJ_eq]
  -- with one element, every Finset is ∅ or univ, and obC agrees on all of them
  have hall : ∀ C : Finset W, obC C = obC ∅ := by
    intro C
    funext X
    ext Y
    rw [mem_obC, mem_obC, inter_empty]
    constructor
    · rintro ⟨_, hne⟩; exact ⟨empty_subset _, hne⟩
    · rintro ⟨_, hne⟩
      refine ⟨?_, hne⟩
      -- X ∩ C ⊆ Y: from (X ∩ Y).Nonempty, since |W| = 1, X ∩ C ⊆ X ∩ Y
      intro x hx
      rw [mem_inter] at hx
      obtain ⟨w, hw⟩ := hne
      rw [mem_inter] at hw
      -- x = w since the type has a single element
      have : x = w := by
        have huniq := Fintype.card_eq_one_iff.1 h
        obtain ⟨z, hz⟩ := huniq
        rw [hz x, hz w]
      rw [this]; exact hw.2
  have hrange : Set.range (obC : Finset W → Op W) = {obC ∅} := by
    ext ob
    rw [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨C, rfl⟩; exact hall C
    · rintro rfl; exact ⟨∅, rfl⟩
  have hnotmem : zeroOp ∉ Set.range (obC : Finset W → Op W) := by
    rintro ⟨C, hC⟩
    exact obC_ne_zeroOp C hC
  rw [Set.ncard_insert_of_notMem hnotmem (Set.finite_range _), hrange,
    Set.ncard_singleton]

end CJClass
