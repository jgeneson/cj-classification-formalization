import Mathlib

/-!
# Classification of finite Carmo-Jones obligation operators under conditional aggregation
-/

namespace CJClass

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An obligation operator: each context `X` gets a family of obligatory sets. -/
abbrev Op (W : Type*) [Fintype W] [DecidableEq W] := Finset W → Finset (Finset W)

def A5 (ob : Op W) : Prop := ∀ X : Finset W, (∅ : Finset W) ∉ ob X
def B5 (ob : Op W) : Prop := ∀ X Y Z : Finset W, Y ∩ X = Z ∩ X → (Y ∈ ob X ↔ Z ∈ ob X)
def C5 (ob : Op W) : Prop :=
  ∀ X Y Z : Finset W, Y ∈ ob X → Z ∈ ob X → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X
def D5 (ob : Op W) : Prop :=
  ∀ X Y Z : Finset W, Y ⊆ X → Y ∈ ob X → X ⊆ Z → (Z \ X) ∪ Y ∈ ob Z
def E5 (ob : Op W) : Prop :=
  ∀ X Y Z : Finset W, Y ⊆ X → Z ∈ ob X → (Y ∩ Z).Nonempty → Z ∈ ob Y

structure CJ (ob : Op W) : Prop where
  a5 : A5 ob
  b5 : B5 ob
  c5 : C5 ob
  d5 : D5 ob
  e5 : E5 ob

def zeroOp : Op W := fun _ => ∅

/-- The operator `obC C`: `Y` is obligatory in `X` iff `X ∩ C ⊆ Y` and `X ∩ Y` is nonempty. -/
def obC (C : Finset W) : Op W := fun X =>
  univ.powerset.filter (fun Y => X ∩ C ⊆ Y ∧ (X ∩ Y).Nonempty)

@[simp] lemma mem_obC {C X Y : Finset W} :
    Y ∈ obC C X ↔ X ∩ C ⊆ Y ∧ (X ∩ Y).Nonempty := by
  simp only [obC, mem_filter, mem_powerset, subset_univ, true_and]

/-- The trace family `𝒮(X) = {Y ∩ X : Y ∈ ob X}`. -/
def traces (ob : Op W) (X : Finset W) : Finset (Finset W) := (ob X).image (· ∩ X)

lemma mem_traces {ob : Op W} {X S : Finset W} :
    S ∈ traces ob X ↔ ∃ Y ∈ ob X, Y ∩ X = S := by
  simp [traces]

lemma trace_subset {ob : Op W} {X S : Finset W} (h : S ∈ traces ob X) : S ⊆ X := by
  rcases mem_traces.1 h with ⟨Y, _, rfl⟩; exact inter_subset_right

/-! ## Trace reduction and trace forms of the axioms -/

/-- A core is an obligation (since it equals its own trace on `X`). -/
lemma trace_mem_ob {ob : Op W} (b5 : B5 ob) {X S : Finset W} (h : S ∈ traces ob X) :
    S ∈ ob X := by
  rcases mem_traces.1 h with ⟨Y, hY, rfl⟩
  have hsub : Y ∩ X ⊆ X := inter_subset_right
  exact (b5 X (Y ∩ X) Y (by rw [Finset.inter_eq_left.2 hsub])).2 hY

/-- Cores are nonempty (uses 5(a) and 5(b)). -/
lemma trace_nonempty {ob : Op W} (a5 : A5 ob) (b5 : B5 ob) {X S : Finset W}
    (h : S ∈ traces ob X) : S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : S ∈ ob X := trace_mem_ob b5 h
  rw [hne] at this
  exact a5 X this

lemma trace_C5 {ob : Op W} (b5 : B5 ob) (c5 : C5 ob) {X S T : Finset W}
    (hS : S ∈ traces ob X) (hT : T ∈ traces ob X) (hn : (S ∩ T).Nonempty) :
    S ∩ T ∈ traces ob X := by
  have hSob : S ∈ ob X := trace_mem_ob b5 hS
  have hTob : T ∈ ob X := trace_mem_ob b5 hT
  have hSX : S ⊆ X := trace_subset hS
  have hkey : (X ∩ S ∩ T).Nonempty := by
    rcases hn with ⟨w, hw⟩
    rw [Finset.mem_inter] at hw
    exact ⟨w, by rw [Finset.mem_inter, Finset.mem_inter]; exact ⟨⟨hSX hw.1, hw.1⟩, hw.2⟩⟩
  have hmem : S ∩ T ∈ ob X := c5 X S T hSob hTob hkey
  have hsub : S ∩ T ⊆ X := (inter_subset_left).trans hSX
  exact mem_traces.2 ⟨S ∩ T, hmem, Finset.inter_eq_left.2 hsub⟩

lemma trace_D5 {ob : Op W} (b5 : B5 ob) (d5 : D5 ob) {X Z S : Finset W}
    (hXZ : X ⊆ Z) (hS : S ∈ traces ob X) : (Z \ X) ∪ S ∈ traces ob Z := by
  have hSob : S ∈ ob X := trace_mem_ob b5 hS
  have hSX : S ⊆ X := trace_subset hS
  have hmem : (Z \ X) ∪ S ∈ ob Z := d5 X S Z hSX hSob hXZ
  have hsub : (Z \ X) ∪ S ⊆ Z := by
    apply Finset.union_subset
    · exact Finset.sdiff_subset
    · exact hSX.trans hXZ
  exact mem_traces.2 ⟨(Z \ X) ∪ S, hmem, Finset.inter_eq_left.2 hsub⟩

lemma trace_E5 {ob : Op W} (b5 : B5 ob) (e5 : E5 ob) {X Y S : Finset W}
    (hYX : Y ⊆ X) (hS : S ∈ traces ob X) (hn : (S ∩ Y).Nonempty) :
    S ∩ Y ∈ traces ob Y := by
  have hSob : S ∈ ob X := trace_mem_ob b5 hS
  have hn' : (Y ∩ S).Nonempty := by rwa [inter_comm] at hn
  have hmem : S ∈ ob Y := e5 X Y S hYX hSob hn'
  exact mem_traces.2 ⟨S, hmem, rfl⟩

/-! ## Upward closure -/

lemma trace_up {ob : Op W} (a5 : A5 ob) (b5 : B5 ob) (d5 : D5 ob) (e5 : E5 ob)
    {X S T : Finset W} (hS : S ∈ traces ob X) (hST : S ⊆ T) (hTX : T ⊆ X) :
    T ∈ traces ob X := by
  have one_step : ∀ {S : Finset W} (x : W), S ∈ traces ob X → x ∈ X → x ∉ S →
      S.Nonempty → S ∪ {x} ∈ traces ob X := by
    intro S x hS hxX hxS hSne
    set Y : Finset W := X \ {x} with hY
    have hSY : S ⊆ Y := by
      intro a ha
      rw [hY, mem_sdiff, mem_singleton]
      refine ⟨trace_subset hS ha, ?_⟩
      rintro rfl; exact hxS ha
    have hYX : Y ⊆ X := by rw [hY]; exact sdiff_subset
    have hSint : S ∩ Y = S := by
      apply Subset.antisymm inter_subset_left
      intro a ha; exact mem_inter.2 ⟨ha, hSY ha⟩
    have hn : (S ∩ Y).Nonempty := by rw [hSint]; exact hSne
    have hSinY : S ∈ traces ob Y := by
      have := trace_E5 b5 e5 hYX hS hn
      rwa [hSint] at this
    have hD := trace_D5 b5 d5 hYX hSinY
    have hXY : X \ Y = {x} := by
      ext a
      simp only [hY, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨haX, h⟩
        by_contra hax
        exact h ⟨haX, hax⟩
      · rintro rfl
        exact ⟨hxX, fun h => h.2 rfl⟩
    rw [hXY] at hD
    have : ({x} : Finset W) ∪ S = S ∪ {x} := union_comm _ _
    rwa [this] at hD
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · subst hSe
    exact absurd (trace_nonempty a5 b5 hS) not_nonempty_empty
  · suffices H : ∀ n (T : Finset W), (T \ S).card = n → S ⊆ T → T ⊆ X → T ∈ traces ob X by
      exact H (T \ S).card T rfl hST hTX
    intro n
    induction n with
    | zero =>
      intro T hcard hST hTX
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
      have : T = S := Subset.antisymm hcard hST
      rwa [this]
    | succ k ih =>
      intro T hcard hST hTX
      have hne : (T \ S).Nonempty := by
        rw [← card_pos, hcard]; exact Nat.succ_pos k
      obtain ⟨x, hx⟩ := hne
      rw [mem_sdiff] at hx
      obtain ⟨hxT, hxS⟩ := hx
      set T' : Finset W := T \ {x} with hT'
      have hxT' : x ∉ T' := by rw [hT', mem_sdiff, mem_singleton]; tauto
      have hST' : S ⊆ T' := by
        intro a ha
        rw [hT', mem_sdiff, mem_singleton]
        exact ⟨hST ha, fun h => hxS (h ▸ ha)⟩
      have hT'X : T' ⊆ X := (sdiff_subset).trans hTX
      have hcard' : (T' \ S).card = k := by
        have hTT' : T' \ S = (T \ S) \ {x} := by
          ext a
          simp only [hT', mem_sdiff, mem_singleton]
          tauto
        rw [hTT', card_sdiff_of_subset, hcard]
        · simp
        · rw [singleton_subset_iff, mem_sdiff]; exact ⟨hxT, hxS⟩
      have hT'mem : T' ∈ traces ob X := ih T' hcard' hST' hT'X
      have hT'ne : T'.Nonempty := by
        rcases hSne with ⟨s, hs⟩; exact ⟨s, hST' hs⟩
      have hgrow := one_step (S := T') x hT'mem (hTX hxT) hxT' hT'ne
      have hunion : T' ∪ {x} = T := by
        rw [hT']
        ext a
        simp only [mem_union, mem_sdiff, mem_singleton]
        constructor
        · rintro (⟨h, _⟩ | rfl)
          · exact h
          · exact hxT
        · intro h
          by_cases hax : a = x
          · right; exact hax
          · left; exact ⟨h, hax⟩
      rwa [hunion] at hgrow

/-- Nonzero operator: some context has an obligation. -/
def Nonzero (ob : Op W) : Prop := ∃ X, (ob X).Nonempty

lemma top_mem_traces {ob : Op W} (h : CJ ob) (hnz : Nonzero ob) :
    (univ : Finset W) ∈ traces ob univ := by
  obtain ⟨X, Y, hY⟩ := hnz
  have hYtr : Y ∩ X ∈ traces ob X := mem_traces.2 ⟨Y, hY, rfl⟩
  have hD := trace_D5 h.b5 h.d5 (subset_univ X) hYtr
  exact trace_up h.a5 h.b5 h.d5 h.e5 hD (subset_univ _) (subset_univ _)

lemma trace_singleton {ob : Op W} (h : CJ ob) (hnz : Nonzero ob) (w : W) :
    traces ob {w} = {({w} : Finset W)} := by
  have htop : (univ : Finset W) ∈ traces ob univ := top_mem_traces h hnz
  have hsub : ({w} : Finset W) ⊆ univ := subset_univ _
  have hn : ((univ : Finset W) ∩ {w}).Nonempty := by
    rw [univ_inter]; exact singleton_nonempty w
  have hmem : (univ : Finset W) ∩ {w} ∈ traces ob {w} := trace_E5 h.b5 h.e5 hsub htop hn
  rw [univ_inter] at hmem
  rw [eq_singleton_iff_unique_mem]
  refine ⟨hmem, ?_⟩
  intro S hS
  have hSsub : S ⊆ {w} := trace_subset hS
  have hSne : S.Nonempty := trace_nonempty h.a5 h.b5 hS
  rcases subset_singleton_iff.1 hSsub with h0 | h1
  · exact absurd h0 hSne.ne_empty
  · exact h1

/-! ## Block structure -/

/-- The blocks at `X`: the `⊆`-minimal cores. -/
def blocks (ob : Op W) (X : Finset W) : Finset (Finset W) :=
  (traces ob X).filter (fun B => ∀ S ∈ traces ob X, S ⊆ B → S = B)

lemma mem_blocks {ob : Op W} {X B : Finset W} :
    B ∈ blocks ob X ↔ B ∈ traces ob X ∧ ∀ S ∈ traces ob X, S ⊆ B → S = B := by
  simp [blocks, Finset.mem_filter]

lemma exists_block_subset {ob : Op W} {X S : Finset W} (hS : S ∈ traces ob X) :
    ∃ B ∈ blocks ob X, B ⊆ S := by
  set F := (traces ob X).filter (· ⊆ S) with hF
  have hSF : S ∈ F := by
    rw [hF, Finset.mem_filter]; exact ⟨hS, Finset.Subset.refl S⟩
  have hFne : F.Nonempty := ⟨S, hSF⟩
  obtain ⟨B, hBF, hBmin⟩ := Finset.exists_min_image F Finset.card hFne
  rw [hF, Finset.mem_filter] at hBF
  obtain ⟨hBtr, hBS⟩ := hBF
  refine ⟨B, ?_, hBS⟩
  rw [mem_blocks]
  refine ⟨hBtr, ?_⟩
  intro T hTtr hTB
  have hTF : T ∈ F := by
    rw [hF, Finset.mem_filter]
    exact ⟨hTtr, hTB.trans hBS⟩
  have hcard : B.card ≤ T.card := hBmin T hTF
  exact Finset.eq_of_subset_of_card_le hTB hcard

lemma blocks_disjoint {ob : Op W} (b5 : B5 ob) (c5 : C5 ob) {X B B' : Finset W}
    (hB : B ∈ blocks ob X) (hB' : B' ∈ blocks ob X) (hn : (B ∩ B').Nonempty) : B = B' := by
  rw [mem_blocks] at hB hB'
  obtain ⟨hBtr, hBmin⟩ := hB
  obtain ⟨hB'tr, hB'min⟩ := hB'
  have hint : B ∩ B' ∈ traces ob X := trace_C5 b5 c5 hBtr hB'tr hn
  have hBeq : B ∩ B' = B := hBmin (B ∩ B') hint Finset.inter_subset_left
  have hn' : (B' ∩ B).Nonempty := by rwa [inter_comm] at hn
  have hint' : B' ∩ B ∈ traces ob X := trace_C5 b5 c5 hB'tr hBtr hn'
  have hB'eq : B' ∩ B = B' := hB'min (B' ∩ B) hint' Finset.inter_subset_left
  apply Finset.Subset.antisymm
  · rw [← hBeq]; exact Finset.inter_subset_right
  · rw [← hB'eq]; exact Finset.inter_subset_right

lemma mem_traces_iff_block {ob : Op W} (h : CJ ob) {X S : Finset W} :
    S ∈ traces ob X ↔ S ⊆ X ∧ ∃ B ∈ blocks ob X, B ⊆ S := by
  constructor
  · intro hS
    exact ⟨trace_subset hS, exists_block_subset hS⟩
  · rintro ⟨hSX, B, hB, hBS⟩
    rw [mem_blocks] at hB
    exact trace_up h.a5 h.b5 h.d5 h.e5 hB.1 hBS hSX

/-! ## The top-context dichotomy -/

/-- Every block at the top context is a singleton, provided there are at least two blocks. -/
private lemma block_singleton_of_two {ob : Op W} (h : CJ ob)
    (hcard : 2 ≤ (blocks ob univ).card) {B : Finset W} (hB : B ∈ blocks ob univ) :
    ∃ w, B = {w} := by
  rw [mem_blocks] at hB
  obtain ⟨hBtr, hBmin⟩ := hB
  have hBne : B.Nonempty := trace_nonempty h.a5 h.b5 hBtr
  -- show B.card < 2
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ w, B ≠ {w}
  have hBcard : 2 ≤ B.card := by
    rcases Nat.lt_or_ge B.card 2 with hlt | hge
    · -- card ≤ 1 and nonempty ⇒ card = 1 ⇒ singleton
      interval_cases hc : B.card
      · exact absurd (Finset.card_eq_zero.1 hc) hBne.ne_empty
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
        exact absurd hw (hcon w)
    · exact hge
  -- get a second block D ≠ B
  obtain ⟨D, hDmem, hDne⟩ := Finset.exists_mem_ne (by omega : 1 < (blocks ob univ).card) B
  have hBblk : B ∈ blocks ob univ := mem_blocks.2 ⟨hBtr, hBmin⟩
  have hDtr : D ∈ traces ob univ := (mem_blocks.1 hDmem).1
  -- B ∩ D = ∅
  have hBD : B ∩ D = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    intro hcontra
    exact hDne ((blocks_disjoint h.b5 h.c5 hBblk hDmem hcontra).symm)
  -- distinct b b' ∈ B
  obtain ⟨b, hb, b', hb', hbb'⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
  have hDfne : D.Nonempty := trace_nonempty h.a5 h.b5 hDtr
  obtain ⟨d, hd⟩ := hDfne
  have hdB : d ∉ B := by
    intro hdB'
    have : d ∈ B ∩ D := Finset.mem_inter.2 ⟨hdB', hd⟩
    rw [hBD] at this; exact absurd this (Finset.notMem_empty d)
  have hbd : b ≠ d := fun hh => hdB (hh ▸ hb)
  have hb'd : b' ≠ d := fun hh => hdB (hh ▸ hb')
  have hbD : b ∉ D := by
    intro hbD'
    have : b ∈ B ∩ D := Finset.mem_inter.2 ⟨hb, hbD'⟩
    rw [hBD] at this; exact absurd this (Finset.notMem_empty b)
  have hb'D : b' ∉ D := by
    intro hb'D'
    have : b' ∈ B ∩ D := Finset.mem_inter.2 ⟨hb', hb'D'⟩
    rw [hBD] at this; exact absurd this (Finset.notMem_empty b')
  -- Step 1: {b} ∈ traces ob {b,d}
  have hbd_sub : ({b, d} : Finset W) ⊆ univ := subset_univ _
  have step1 : ({b} : Finset W) ∈ traces ob ({b, d} : Finset W) := by
    have hn : (B ∩ ({b, d} : Finset W)).Nonempty :=
      ⟨b, Finset.mem_inter.2 ⟨hb, Finset.mem_insert_self _ _⟩⟩
    have := trace_E5 h.b5 h.e5 hbd_sub hBtr hn
    have heq : B ∩ ({b, d} : Finset W) = ({b} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxB, rfl | rfl⟩
        · rfl
        · exact absurd hxB hdB
      · rintro rfl; exact ⟨hb, Or.inl rfl⟩
    rwa [heq] at this
  -- Step 2: {d} ∈ traces ob {b,d}
  have step2 : ({d} : Finset W) ∈ traces ob ({b, d} : Finset W) := by
    have hn : (D ∩ ({b, d} : Finset W)).Nonempty :=
      ⟨d, Finset.mem_inter.2 ⟨hd, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
    have := trace_E5 h.b5 h.e5 hbd_sub hDtr hn
    have heq : D ∩ ({b, d} : Finset W) = ({d} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxD, rfl | rfl⟩
        · exact absurd hxD hbD
        · rfl
      · rintro rfl; exact ⟨hd, Or.inr rfl⟩
    rwa [heq] at this
  -- Step 3: {b'} ∈ traces ob {b',d}, {d} ∈ traces ob {b',d}
  have hb'd_sub : ({b', d} : Finset W) ⊆ univ := subset_univ _
  have step3a : ({b'} : Finset W) ∈ traces ob ({b', d} : Finset W) := by
    have hn : (B ∩ ({b', d} : Finset W)).Nonempty :=
      ⟨b', Finset.mem_inter.2 ⟨hb', Finset.mem_insert_self _ _⟩⟩
    have := trace_E5 h.b5 h.e5 hb'd_sub hBtr hn
    have heq : B ∩ ({b', d} : Finset W) = ({b'} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxB, rfl | rfl⟩
        · rfl
        · exact absurd hxB hdB
      · rintro rfl; exact ⟨hb', Or.inl rfl⟩
    rwa [heq] at this
  -- T := {b, b', d}
  set T : Finset W := ({b, b', d} : Finset W) with hT
  have hbdT : ({b, d} : Finset W) ⊆ T := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hb'dT : ({b', d} : Finset W) ⊆ T := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- Step 4a: {b,b'} ∈ traces ob T  (D5 from {b,d} core {b})
  have step4a : ({b, b'} : Finset W) ∈ traces ob T := by
    have := trace_D5 h.b5 h.d5 hbdT step1
    have heq : (T \ ({b, d} : Finset W)) ∪ ({b} : Finset W) = ({b, b'} : Finset W) := by
      ext x
      simp only [hT, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨hxT, hx⟩ | rfl)
        · rcases hxT with rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hx
          · exact Or.inr rfl
          · exact absurd (Or.inr rfl) hx
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl ⟨Or.inr (Or.inl rfl), by push_neg; exact ⟨hbb'.symm, hb'd⟩⟩
    rwa [heq] at this
  -- Step 4b: {b,d} ∈ traces ob T  (D5 from {b',d} core {d})
  have step3b : ({d} : Finset W) ∈ traces ob ({b', d} : Finset W) := by
    have hn : (D ∩ ({b', d} : Finset W)).Nonempty :=
      ⟨d, Finset.mem_inter.2 ⟨hd, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
    have := trace_E5 h.b5 h.e5 hb'd_sub hDtr hn
    have heq : D ∩ ({b', d} : Finset W) = ({d} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxD, rfl | rfl⟩
        · exact absurd hxD hb'D
        · rfl
      · rintro rfl; exact ⟨hd, Or.inr rfl⟩
    rwa [heq] at this
  have step4b : ({b, d} : Finset W) ∈ traces ob T := by
    have := trace_D5 h.b5 h.d5 hb'dT step3b
    have heq : (T \ ({b', d} : Finset W)) ∪ ({d} : Finset W) = ({b, d} : Finset W) := by
      ext x
      simp only [hT, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨hxT, hx⟩ | rfl)
        · rcases hxT with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Or.inl rfl) hx
          · exact Or.inr rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, by push_neg; exact ⟨hbb', hbd⟩⟩
        · exact Or.inr rfl
    rwa [heq] at this
  -- Step 5: {b} ∈ traces ob T  (C5 of {b,b'} ∩ {b,d})
  have step5 : ({b} : Finset W) ∈ traces ob T := by
    have hn : (({b, b'} : Finset W) ∩ ({b, d} : Finset W)).Nonempty :=
      ⟨b, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
    have := trace_C5 h.b5 h.c5 step4a step4b hn
    have heq : ({b, b'} : Finset W) ∩ ({b, d} : Finset W) = ({b} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hx1 with rfl | rfl
        · rfl
        · rcases hx2 with rfl | rfl
          · exact absurd rfl hbb'
          · exact absurd rfl hb'd
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rwa [heq] at this
  -- Step 6: {b} ∈ traces ob {b,b'}
  have hbb'T : ({b, b'} : Finset W) ⊆ T := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have step6 : ({b} : Finset W) ∈ traces ob ({b, b'} : Finset W) := by
    have hn : (({b} : Finset W) ∩ ({b, b'} : Finset W)).Nonempty :=
      ⟨b, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩⟩
    have := trace_E5 h.b5 h.e5 hbb'T step5 hn
    have heq : ({b} : Finset W) ∩ ({b, b'} : Finset W) = ({b} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, _⟩; exact hx1
      · rintro rfl; exact ⟨rfl, Or.inl rfl⟩
    rwa [heq] at this
  -- Step 7: univ \ {b'} ∈ traces ob univ
  have hbb'univ : ({b, b'} : Finset W) ⊆ univ := subset_univ _
  have step7 : (univ \ ({b'} : Finset W)) ∈ traces ob univ := by
    have := trace_D5 h.b5 h.d5 hbb'univ step6
    have heq : (univ \ ({b, b'} : Finset W)) ∪ ({b} : Finset W)
        = univ \ ({b'} : Finset W) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and]
      constructor
      · rintro (hx | rfl)
        · push_neg at hx; exact hx.2
        · exact hbb'
      · intro hx
        by_cases hxb : x = b
        · exact Or.inr hxb
        · exact Or.inl (by push_neg; exact ⟨hxb, hx⟩)
    rwa [heq] at this
  -- Step 8: B \ {b'} ∈ traces ob univ
  have step8 : (B \ ({b'} : Finset W)) ∈ traces ob univ := by
    have hn : (B ∩ (univ \ ({b'} : Finset W))).Nonempty :=
      ⟨b, Finset.mem_inter.2 ⟨hb, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
        by simp [Finset.mem_singleton]; exact hbb'⟩⟩⟩
    have := trace_C5 h.b5 h.c5 hBtr step7 hn
    have heq : B ∩ (univ \ ({b'} : Finset W)) = B \ ({b'} : Finset W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton]
    rwa [heq] at this
  -- Step 9: contradiction with minimality of B
  have hsub : (B \ ({b'} : Finset W)) ⊆ B := Finset.sdiff_subset
  have := hBmin (B \ ({b'} : Finset W)) step8 hsub
  -- b' ∈ B but b' ∉ B \ {b'}
  have hb'in : b' ∈ B := hb'
  have hb'out : b' ∉ B \ ({b'} : Finset W) := by
    simp [Finset.mem_sdiff, Finset.mem_singleton]
  rw [this] at hb'out
  exact hb'out hb'in

lemma top_dichotomy {ob : Op W} (h : CJ ob) (hnz : Nonzero ob) :
    (∃ C, blocks ob univ = {C}) ∨ blocks ob univ = univ.image (fun w => ({w} : Finset W)) := by
  -- blocks ob univ is nonempty
  have htop : (univ : Finset W) ∈ traces ob univ := top_mem_traces h hnz
  obtain ⟨B0, hB0mem, _⟩ := exists_block_subset htop
  have hBne : (blocks ob univ).Nonempty := ⟨B0, hB0mem⟩
  rcases Nat.lt_or_ge (blocks ob univ).card 2 with hlt | hge
  · -- card ≤ 1; nonempty ⇒ card = 1 ⇒ singleton
    have hpos : 0 < (blocks ob univ).card := Finset.card_pos.2 hBne
    have hc1 : (blocks ob univ).card = 1 := by omega
    obtain ⟨C, hC⟩ := Finset.card_eq_one.1 hc1
    exact Or.inl ⟨C, hC⟩
  · -- card ≥ 2: every block is a singleton, and every singleton is a block
    apply Or.inr
    apply Finset.Subset.antisymm
    · -- blocks ⊆ image singleton
      intro B hB
      obtain ⟨w, rfl⟩ := block_singleton_of_two h hge hB
      exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, rfl⟩
    · -- image singleton ⊆ blocks
      intro X hX
      rw [Finset.mem_image] at hX
      obtain ⟨w, _, rfl⟩ := hX
      -- show {w} ∈ blocks ob univ
      -- get two distinct singleton blocks
      obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.1 (by omega : 1 < (blocks ob univ).card)
      obtain ⟨ca, hca⟩ := block_singleton_of_two h hge ha
      obtain ⟨ca', hca'⟩ := block_singleton_of_two h hge ha'
      subst hca; subst hca'
      have hcaca' : ca ≠ ca' := by
        intro hh; exact haa' (by rw [hh])
      have haT : ({ca} : Finset W) ∈ traces ob univ := (mem_blocks.1 ha).1
      have ha'T : ({ca'} : Finset W) ∈ traces ob univ := (mem_blocks.1 ha').1
      -- {w} ∈ traces ob univ
      have hwT : ({w} : Finset W) ∈ traces ob univ := by
        by_cases hwa : w = ca
        · rw [hwa]; exact haT
        · by_cases hwa' : w = ca'
          · rw [hwa']; exact ha'T
          · -- w ≠ ca, w ≠ ca'
            have hcaw : ({ca, w} : Finset W) ∈ traces ob univ := by
              apply trace_up h.a5 h.b5 h.d5 h.e5 haT
              · intro x hx
                simp only [Finset.mem_singleton] at hx
                subst hx; exact Finset.mem_insert_self _ _
              · exact subset_univ _
            have hca'w : ({ca', w} : Finset W) ∈ traces ob univ := by
              apply trace_up h.a5 h.b5 h.d5 h.e5 ha'T
              · intro x hx
                simp only [Finset.mem_singleton] at hx
                subst hx; exact Finset.mem_insert_self _ _
              · exact subset_univ _
            have hn : (({ca, w} : Finset W) ∩ ({ca', w} : Finset W)).Nonempty :=
              ⟨w, Finset.mem_inter.2
                ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                 Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
            have := trace_C5 h.b5 h.c5 hcaw hca'w hn
            have heq : ({ca, w} : Finset W) ∩ ({ca', w} : Finset W) = ({w} : Finset W) := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx1, hx2⟩
                rcases hx1 with rfl | rfl
                · rcases hx2 with rfl | rfl
                  · exact absurd rfl hcaca'
                  · exact absurd rfl (Ne.symm hwa)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
            rwa [heq] at this
      -- {w} ∈ blocks ob univ
      rw [mem_blocks]
      refine ⟨hwT, ?_⟩
      intro S hS hSsub
      have hSne : S.Nonempty := trace_nonempty h.a5 h.b5 hS
      rcases Finset.subset_singleton_iff.1 hSsub with h0 | h1
      · exact absurd h0 hSne.ne_empty
      · exact h1

/-! ## obC satisfies the conditions -/

lemma traces_obC (C X : Finset W) :
    traces (obC C) X = (powerset X).filter (fun S => S.Nonempty ∧ X ∩ C ⊆ S) := by
  ext S
  simp only [mem_filter, mem_powerset, mem_traces, mem_obC]
  constructor
  · rintro ⟨Y, ⟨hsub, hne⟩, rfl⟩
    refine ⟨inter_subset_right, ?_, ?_⟩
    · rwa [inter_comm Y X]
    · exact subset_inter hsub inter_subset_left
  · rintro ⟨hSX, hne, hXC⟩
    refine ⟨S, ⟨hXC, ?_⟩, ?_⟩
    · rw [inter_eq_right.2 hSX]; exact hne
    · rw [inter_comm S X, inter_eq_right.2 hSX]

lemma obC_CJ (C : Finset W) : CJ (obC C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X h
    rw [mem_obC] at h
    have := h.2
    rw [inter_empty] at this
    exact not_nonempty_empty this
  · intro X Y Z hYZ
    rw [mem_obC, mem_obC]
    have hxy : X ∩ Y = X ∩ Z := by
      rw [inter_comm X Y, inter_comm X Z]; exact hYZ
    constructor
    · rintro ⟨hsub, hne⟩
      refine ⟨?_, ?_⟩
      · have : X ∩ C ⊆ X ∩ Y := subset_inter inter_subset_left hsub
        rw [hxy] at this
        exact subset_trans this inter_subset_right
      · rwa [hxy] at hne
    · rintro ⟨hsub, hne⟩
      refine ⟨?_, ?_⟩
      · have : X ∩ C ⊆ X ∩ Z := subset_inter inter_subset_left hsub
        rw [← hxy] at this
        exact subset_trans this inter_subset_right
      · rwa [← hxy] at hne
  · intro X Y Z hY hZ hn
    rw [mem_obC] at hY hZ ⊢
    refine ⟨subset_inter hY.1 hZ.1, ?_⟩
    rwa [← inter_assoc]
  · intro X Y Z hYX hY hXZ
    rw [mem_obC] at hY
    obtain ⟨hYsub, hYne⟩ := hY
    rw [mem_obC]
    have hXYY : X ∩ Y = Y := inter_eq_right.2 hYX
    constructor
    · intro x hx
      rw [mem_inter] at hx
      rw [mem_union]
      by_cases hxX : x ∈ X
      · right
        apply hYsub
        rw [mem_inter]
        exact ⟨hxX, hx.2⟩
      · left
        rw [mem_sdiff]
        exact ⟨hx.1, hxX⟩
    · rw [hXYY] at hYne
      obtain ⟨y, hy⟩ := hYne
      refine ⟨y, ?_⟩
      rw [mem_inter, mem_union]
      exact ⟨hXZ (hYX hy), Or.inr hy⟩
  · intro X Y Z hYX hZ hn
    rw [mem_obC] at hZ
    rw [mem_obC]
    refine ⟨?_, hn⟩
    have : Y ∩ C ⊆ X ∩ C :=
      subset_inter (subset_trans inter_subset_left hYX) inter_subset_right
    exact subset_trans this hZ.1

lemma zero_CJ : CJ (zeroOp : Op W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X; exact notMem_empty _
  · intro X Y Z _
    constructor
    · intro h; exact (notMem_empty _ h).elim
    · intro h; exact (notMem_empty _ h).elim
  · intro X Y Z h; exact (notMem_empty _ h).elim
  · intro X Y Z _ h; exact (notMem_empty _ h).elim
  · intro X Y Z _ h; exact (notMem_empty _ h).elim

/-! ## Reconstruction and the main theorem -/

private lemma mem_ob_iff_trace {ob : Op W} (b5 : B5 ob) {X Y : Finset W} :
    Y ∈ ob X ↔ Y ∩ X ∈ traces ob X := by
  constructor
  · intro hY; exact mem_traces.2 ⟨Y, hY, rfl⟩
  · intro hY
    rcases mem_traces.1 hY with ⟨Z, hZ, hZeq⟩
    exact (b5 X Y Z hZeq.symm).2 hZ

lemma exists_obC {ob : Op W} (h : CJ ob) (hnz : Nonzero ob) : ∃ C, ob = obC C := by
  obtain ⟨C, htop⟩ :
      ∃ C : Finset W, ∀ S, S ∈ traces ob univ ↔ (S.Nonempty ∧ univ ∩ C ⊆ S) := by
    rcases top_dichotomy h hnz with ⟨C, hC⟩ | hsing
    · refine ⟨C, ?_⟩
      have hCtr : C ∈ traces ob univ := by
        have : C ∈ blocks ob univ := by rw [hC]; exact Finset.mem_singleton_self C
        rw [mem_blocks] at this; exact this.1
      have hCne : C.Nonempty := trace_nonempty h.a5 h.b5 hCtr
      intro S
      rw [univ_inter]
      constructor
      · intro hS
        rw [mem_traces_iff_block h] at hS
        obtain ⟨_, B, hB, hBS⟩ := hS
        rw [hC, Finset.mem_singleton] at hB
        subst hB
        exact ⟨hCne.mono hBS, hBS⟩
      · rintro ⟨_, hCS⟩
        rw [mem_traces_iff_block h]
        exact ⟨subset_univ _, C, by rw [hC]; exact Finset.mem_singleton_self C, hCS⟩
    · refine ⟨∅, ?_⟩
      intro S
      rw [inter_empty]
      constructor
      · intro hS
        exact ⟨trace_nonempty h.a5 h.b5 hS, Finset.empty_subset _⟩
      · rintro ⟨hSne, _⟩
        obtain ⟨w, hw⟩ := hSne
        have hwblock : ({w} : Finset W) ∈ blocks ob univ := by
          rw [hsing, Finset.mem_image]
          exact ⟨w, Finset.mem_univ w, rfl⟩
        rw [mem_blocks] at hwblock
        rw [mem_traces_iff_block h]
        refine ⟨subset_univ _, {w}, ?_, ?_⟩
        · rw [mem_blocks]; exact hwblock
        · rwa [Finset.singleton_subset_iff]
  have hUC : univ ∩ C = C := univ_inter C
  have hstar : ∀ X S, S ∈ traces ob X ↔ (S ⊆ X ∧ S.Nonempty ∧ X ∩ C ⊆ S) := by
    intro X S
    constructor
    · intro hS
      have hSX : S ⊆ X := trace_subset hS
      have hSne : S.Nonempty := trace_nonempty h.a5 h.b5 hS
      refine ⟨hSX, hSne, ?_⟩
      have hD : (univ \ X) ∪ S ∈ traces ob univ :=
        trace_D5 h.b5 h.d5 (subset_univ X) hS
      have := ((htop _).1 hD).2
      rw [hUC] at this
      intro a ha
      rw [mem_inter] at ha
      have haC : a ∈ (univ \ X) ∪ S := this ha.2
      rw [mem_union, mem_sdiff] at haC
      rcases haC with hl | hr
      · exact absurd ha.1 hl.2
      · exact hr
    · rintro ⟨hSX, hSne, hXC⟩
      by_cases hgne : (X ∩ C).Nonempty
      · have hCne : C.Nonempty := hgne.mono inter_subset_right
        have hCtr : C ∈ traces ob univ := (htop C).2 ⟨hCne, by rw [hUC]⟩
        have hn : (C ∩ X).Nonempty := by rwa [inter_comm] at hgne
        have hK : C ∩ X ∈ traces ob X := trace_E5 h.b5 h.e5 (subset_univ X) hCtr hn
        have hKS : C ∩ X ⊆ S := by rw [inter_comm]; exact hXC
        exact trace_up h.a5 h.b5 h.d5 h.e5 hK hKS hSX
      · rw [Finset.not_nonempty_iff_eq_empty] at hgne
        obtain ⟨x, hx⟩ := hSne
        have hxX : x ∈ X := hSX hx
        set U : Finset W := C ∪ {x} with hUdef
        have hUne : U.Nonempty := ⟨x, by rw [hUdef, mem_union, mem_singleton]; exact Or.inr rfl⟩
        have hUtr : U ∈ traces ob univ := by
          refine (htop U).2 ⟨hUne, ?_⟩
          rw [hUC]; exact Finset.subset_union_left
        have hUX : U ∩ X = {x} := by
          ext a
          simp only [hUdef, mem_inter, mem_union, mem_singleton]
          constructor
          · rintro ⟨hac | hax, haX⟩
            · have : a ∈ X ∩ C := mem_inter.2 ⟨haX, hac⟩
              rw [hgne] at this; exact absurd this (Finset.notMem_empty a)
            · exact hax
          · rintro rfl; exact ⟨Or.inr rfl, hxX⟩
        have hn : (U ∩ X).Nonempty := by rw [hUX]; exact singleton_nonempty x
        have hK : U ∩ X ∈ traces ob X := trace_E5 h.b5 h.e5 (subset_univ X) hUtr hn
        rw [hUX] at hK
        have hxS : ({x} : Finset W) ⊆ S := by rwa [Finset.singleton_subset_iff]
        exact trace_up h.a5 h.b5 h.d5 h.e5 hK hxS hSX
  refine ⟨C, ?_⟩
  funext X
  ext Y
  rw [mem_ob_iff_trace h.b5, mem_obC, hstar X (Y ∩ X)]
  have h1 : Y ∩ X ⊆ X := inter_subset_right
  constructor
  · rintro ⟨_, hne, hsub⟩
    refine ⟨hsub.trans inter_subset_left, ?_⟩
    rwa [inter_comm] at hne
  · rintro ⟨hsub, hne⟩
    refine ⟨h1, ?_, ?_⟩
    · rwa [inter_comm X Y] at hne
    · exact subset_inter hsub inter_subset_left

theorem classification (ob : Op W) (h : CJ ob) :
    ob = zeroOp ∨ ∃ C, ob = obC C := by
  by_cases hnz : Nonzero ob
  · exact Or.inr (exists_obC h hnz)
  · refine Or.inl ?_
    funext X
    simp only [Nonzero, not_exists, Finset.not_nonempty_iff_eq_empty] at hnz
    exact hnz X

theorem CJ_of_classification (ob : Op W)
    (h : ob = zeroOp ∨ ∃ C, ob = obC C) : CJ ob := by
  rcases h with h | ⟨C, h⟩
  · subst h; exact zero_CJ
  · subst h; exact obC_CJ C

theorem classification_iff (ob : Op W) :
    CJ ob ↔ (ob = zeroOp ∨ ∃ C, ob = obC C) :=
  ⟨classification ob, CJ_of_classification ob⟩

end CJClass
