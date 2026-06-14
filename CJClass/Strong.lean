import CJClass.Classification

/-!
# Strong aggregation (unrestricted) and the strengthened classification

This file bridges the unified definition of `obC` to the paper's two-case definition,
introduces the strong (unrestricted) version of axiom 5(c), and gives the strengthened
classification theorem.
-/

namespace CJClass

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Bridge to the paper's two-case definition of the obligation operator. -/
lemma mem_obC_cases {C X Y : Finset W} :
    Y ∈ obC C X ↔ (if (X ∩ C).Nonempty then X ∩ C ⊆ Y else (X ∩ Y).Nonempty) := by
  rw [mem_obC]
  split_ifs with h
  · constructor
    · exact fun hh => hh.1
    · intro hsub
      refine ⟨hsub, ?_⟩
      have hCsub : X ∩ C ⊆ X ∩ Y := subset_inter inter_subset_left hsub
      exact h.mono hCsub
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    constructor
    · exact fun hh => hh.2
    · intro hne
      refine ⟨?_, hne⟩
      rw [h]; exact Finset.empty_subset _

/-- The strong (unrestricted) version of 5(c): aggregation without the overlap proviso. -/
def C5strong (ob : Op W) : Prop :=
  ∀ X Y Z : Finset W, Y ∈ ob X → Z ∈ ob X → Y ∩ Z ∈ ob X

lemma zeroOp_C5strong : C5strong (zeroOp : Op W) :=
  fun _ Y _ h => absurd h (Finset.notMem_empty Y)

lemma obC_C5strong_iff (C : Finset W) :
    C5strong (obC C) ↔ (univ \ C).card ≤ 1 := by
  constructor
  · -- forward: contrapositive
    intro hstrong
    by_contra hcon
    push_neg at hcon
    -- hcon : 1 < (univ \ C).card
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcon
    rw [mem_sdiff] at ha hb
    obtain ⟨_, haC⟩ := ha
    obtain ⟨_, hbC⟩ := hb
    set X : Finset W := ({a, b} : Finset W) with hX
    have hXC : X ∩ C = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨x, hx⟩
      rw [mem_inter, hX, mem_insert, mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · exact haC hx.2
      · exact hbC hx.2
    have haX : a ∈ X := by rw [hX]; exact mem_insert_self _ _
    have hbX : b ∈ X := by rw [hX]; exact mem_insert_of_mem (mem_singleton_self _)
    have hamem : ({a} : Finset W) ∈ obC C X := by
      rw [mem_obC, hXC]
      refine ⟨Finset.empty_subset _, a, ?_⟩
      rw [mem_inter, mem_singleton]; exact ⟨haX, rfl⟩
    have hbmem : ({b} : Finset W) ∈ obC C X := by
      rw [mem_obC, hXC]
      refine ⟨Finset.empty_subset _, b, ?_⟩
      rw [mem_inter, mem_singleton]; exact ⟨hbX, rfl⟩
    have hint := hstrong X {a} {b} hamem hbmem
    rw [mem_obC] at hint
    have hempty : ({a} : Finset W) ∩ {b} = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨x, hx⟩
      rw [mem_inter, mem_singleton, mem_singleton] at hx
      exact hab (hx.1 ▸ hx.2.symm ▸ rfl)
    rw [hempty, inter_empty] at hint
    exact not_nonempty_empty hint.2
  · -- backward
    intro hcard X Y Z hY hZ
    rw [mem_obC] at hY hZ ⊢
    obtain ⟨hYsub, hYne⟩ := hY
    obtain ⟨hZsub, hZne⟩ := hZ
    refine ⟨subset_inter hYsub hZsub, ?_⟩
    by_cases hg : (X ∩ C).Nonempty
    · -- X ∩ C ⊆ X ∩ (Y ∩ Z), nonempty
      have hsub : X ∩ C ⊆ X ∩ (Y ∩ Z) :=
        subset_inter inter_subset_left (subset_inter hYsub hZsub)
      exact hg.mono hsub
    · -- X ∩ C = ∅, so X ⊆ univ \ C, so X.card ≤ 1
      rw [Finset.not_nonempty_iff_eq_empty] at hg
      have hXsub : X ⊆ univ \ C := by
        intro x hx
        rw [mem_sdiff]
        refine ⟨mem_univ _, ?_⟩
        intro hxC
        have : x ∈ X ∩ C := mem_inter.2 ⟨hx, hxC⟩
        rw [hg] at this; exact Finset.notMem_empty x this
      have hXcard : X.card ≤ 1 := le_trans (Finset.card_le_card hXsub) hcard
      -- X∩Y nonempty: pick y ∈ X∩Y, X∩Z nonempty: pick z ∈ X∩Z; both in X singleton ⇒ y = z
      obtain ⟨y, hy⟩ := hYne
      obtain ⟨z, hz⟩ := hZne
      rw [mem_inter] at hy hz
      have hyz : y = z := Finset.card_le_one.1 hXcard y hy.1 z hz.1
      subst hyz
      exact ⟨y, by rw [mem_inter, mem_inter]; exact ⟨hy.1, hy.2, hz.2⟩⟩

/-- The strengthened classification: a CJ operator additionally satisfies unrestricted
aggregation iff it is the zero operator, or `obC C` for some `C` with `|W \ C| ≤ 1`. -/
theorem strong_classification (ob : Op W) :
    (CJ ob ∧ C5strong ob) ↔
      (ob = zeroOp ∨ ∃ C, (univ \ C).card ≤ 1 ∧ ob = obC C) := by
  constructor
  · rintro ⟨hCJ, hstrong⟩
    rcases (classification_iff ob).1 hCJ with h0 | ⟨C, hC⟩
    · exact Or.inl h0
    · refine Or.inr ⟨C, ?_, hC⟩
      rw [hC] at hstrong
      exact (obC_C5strong_iff C).1 hstrong
  · rintro (h0 | ⟨C, hcard, hC⟩)
    · subst h0
      exact ⟨zero_CJ, zeroOp_C5strong⟩
    · subst hC
      exact ⟨obC_CJ C, (obC_C5strong_iff C).2 hcard⟩

end CJClass
