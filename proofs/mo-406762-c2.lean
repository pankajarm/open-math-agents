import OMAStatements.S_mo_406762_c2
import Mathlib

/-!
# Proof of `mo-406762-c2` (MathOverflow 406762)

Complete proof for all `r : ℕ` of the Young-diagram content-polynomial identity
`∑_{τ ⊢ r} d(τ)^2 ∏_{u ∈ τ} (X + c(u)) = r! * X^r` in `ℤ[X]`, together with the hook-length
formula `|SYT(μ)| * ∏_{u ∈ μ} h_μ(u) = |μ|!` and the sum-of-squares identity
`∑_{τ ⊢ r} d(τ)^2 = r!`.

Outline:
1. Addable and removable corners of a `YoungDiagram`, single-cell insertion/deletion, and the
   standard Young tableau branching rule `sytCount μ = ∑_{v ∈ remCorners μ} sytCount (μ \ v)`.
2. Self-contained algebraic proof of the hook-length formula (following the Greene–Nijenhuis–Wilf
   hook-walk factorization via an explicit 1D telescoping probability).
3. Corner polynomial balance `∑_{Add μ} (X + c) - ∑_{Rem μ} (X + c) = X` in `ℤ[X]`, deduced by
   single-box induction.
4. Content-weighted branching identity
   `∑_{u ∈ Add μ} d(μ + u) (X + c(u)) = (|μ| + 1) X d(μ)` by induction on `|μ|`, followed by
   a short induction on `r` proving the main identity on `YoungDiagram`.
5. Bijection between `partitions r` and `{μ : YoungDiagram // μ.card = r}`, identifying
   `hooks`, `dim`, and `contents` with `hookLen`, `sytCount`, and `contentProd`.
-/

namespace OMA.P_mo_406762_c2

open OMA.S_mo_406762_c2 Finset Polynomial

/-! ### Section 1: Addable and removable corners of a `YoungDiagram` -/

private def isRem (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ μ ∧ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ

private def isAdd (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∉ μ ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ)

private instance decIsRem (μ : YoungDiagram) (c : ℕ × ℕ) : Decidable (isRem μ c) := by
  unfold isRem; infer_instance

private instance decIsAdd (μ : YoungDiagram) (c : ℕ × ℕ) : Decidable (isAdd μ c) := by
  unfold isAdd; infer_instance

private def remCorners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter (isRem μ)

private def addCorners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (μ.colLen 0 + 1) ×ˢ Finset.range (μ.rowLen 0 + 1)).filter (isAdd μ)

private theorem mem_remCorners {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ remCorners μ ↔ isRem μ c := by
  simp only [remCorners, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private theorem mem_addCorners {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ addCorners μ ↔ isAdd μ c := by
  simp only [addCorners, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · rcases h.2.1 with h0 | hmem
      · omega
      · have h0mem : (c.1 - 1, 0) ∈ μ := μ.up_left_mem (le_refl _) (Nat.zero_le _) hmem
        have hlt : c.1 - 1 < μ.colLen 0 := μ.mem_iff_lt_colLen.1 h0mem
        omega
    · rcases h.2.2 with h0 | hmem
      · omega
      · have h0mem : (0, c.2 - 1) ∈ μ := μ.up_left_mem (Nat.zero_le _) (le_refl _) hmem
        have hlt : c.2 - 1 < μ.rowLen 0 := μ.mem_iff_lt_rowLen.1 h0mem
        omega

private def eraseCell (μ : YoungDiagram) (c : ℕ × ℕ) (hc : isRem μ c) : YoungDiagram where
  cells := μ.cells.erase c
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_erase, YoungDiagram.mem_cells] at ha ⊢
    refine ⟨?_, μ.isLowerSet hab ha.2⟩
    intro hbc
    subst hbc
    have hlt1 : b.1 ≤ a.1 := hab.1
    have hlt2 : b.2 ≤ a.2 := hab.2
    have hne : a ≠ b := ha.1
    have hlt : b.1 < a.1 ∨ b.2 < a.2 := by
      by_contra h
      push Not at h
      apply hne
      ext <;> omega
    rcases hlt with h1 | h2
    · exact hc.2.1 (μ.up_left_mem (by omega) hlt2 ha.2)
    · exact hc.2.2 (μ.up_left_mem hlt1 (by omega) ha.2)

private def addCell (μ : YoungDiagram) (c : ℕ × ℕ) (hc : isAdd μ c) : YoungDiagram where
  cells := insert c μ.cells
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_insert, YoungDiagram.mem_cells] at ha ⊢
    rcases ha with rfl | ham
    · by_cases hba : b = a
      · left; exact hba
      · right
        have hlt1 : b.1 ≤ a.1 := hab.1
        have hlt2 : b.2 ≤ a.2 := hab.2
        have hlt : b.1 < a.1 ∨ b.2 < a.2 := by
          by_contra h
          push Not at h
          apply hba
          ext <;> omega
        rcases hlt with h1 | h2
        · rcases hc.2.1 with h0 | hmem
          · omega
          · exact μ.up_left_mem (by omega) hlt2 hmem
        · rcases hc.2.2 with h0 | hmem
          · omega
          · exact μ.up_left_mem hlt1 (by omega) hmem
    · right; exact μ.isLowerSet hab ham

private def eraseCellRaw (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram :=
  if h : isRem μ c then eraseCell μ c h else μ

private def addCellRaw (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram :=
  if h : isAdd μ c then addCell μ c h else μ

private theorem mem_eraseCellRaw {μ : YoungDiagram} {c x : ℕ × ℕ} (hc : isRem μ c) :
    x ∈ eraseCellRaw μ c ↔ x ≠ c ∧ x ∈ μ := by
  simp only [eraseCellRaw, dif_pos hc, ← YoungDiagram.mem_cells, eraseCell, Finset.mem_erase]

private theorem mem_addCellRaw {μ : YoungDiagram} {c x : ℕ × ℕ} (hc : isAdd μ c) :
    x ∈ addCellRaw μ c ↔ x = c ∨ x ∈ μ := by
  simp only [addCellRaw, dif_pos hc, ← YoungDiagram.mem_cells, addCell, Finset.mem_insert]

private theorem card_eraseCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isRem μ c) :
    (eraseCellRaw μ c).card + 1 = μ.card := by
  simp only [YoungDiagram.card, eraseCellRaw, dif_pos hc, eraseCell]
  exact Finset.card_erase_add_one (YoungDiagram.mem_cells _ |>.2 hc.1)

private theorem card_addCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isAdd μ c) :
    (addCellRaw μ c).card = μ.card + 1 := by
  simp only [YoungDiagram.card, addCellRaw, dif_pos hc, addCell]
  exact Finset.card_insert_of_notMem (fun h => hc.1 ((YoungDiagram.mem_cells _).1 h))

private theorem isAdd_eraseCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isRem μ c) :
    isAdd (eraseCellRaw μ c) c := by
  refine ⟨fun h => (mem_eraseCellRaw hc).1 h |>.1 rfl, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos c.1 with h0 | hpos
    · left; exact h0
    · right
      rw [mem_eraseCellRaw hc]
      refine ⟨by intro heq; have := congrArg Prod.fst heq; dsimp at this; omega,
        μ.up_left_mem (by omega) (le_refl _) hc.1⟩
  · rcases Nat.eq_zero_or_pos c.2 with h0 | hpos
    · left; exact h0
    · right
      rw [mem_eraseCellRaw hc]
      refine ⟨by intro heq; have := congrArg Prod.snd heq; dsimp at this; omega,
        μ.up_left_mem (le_refl _) (by omega) hc.1⟩

private theorem isRem_addCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isAdd μ c) :
    isRem (addCellRaw μ c) c := by
  refine ⟨(mem_addCellRaw hc).2 (Or.inl rfl), ?_, ?_⟩
  · intro h
    rcases (mem_addCellRaw hc).1 h with heq | hmem
    · have := congrArg Prod.fst heq; dsimp at this; omega
    · exact hc.1 (μ.up_left_mem (by omega) (le_refl _) hmem)
  · intro h
    rcases (mem_addCellRaw hc).1 h with heq | hmem
    · have := congrArg Prod.snd heq; dsimp at this; omega
    · exact hc.1 (μ.up_left_mem (le_refl _) (by omega) hmem)

private theorem addCellRaw_eraseCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isRem μ c) :
    addCellRaw (eraseCellRaw μ c) c = μ := by
  ext x
  simp only [YoungDiagram.mem_cells]
  rw [mem_addCellRaw (isAdd_eraseCellRaw hc), mem_eraseCellRaw hc]
  by_cases h : x = c
  · subst h; simp [hc.1]
  · simp [h]

private theorem eraseCellRaw_addCellRaw {μ : YoungDiagram} {c : ℕ × ℕ} (hc : isAdd μ c) :
    eraseCellRaw (addCellRaw μ c) c = μ := by
  ext x
  simp only [YoungDiagram.mem_cells]
  rw [mem_eraseCellRaw (isRem_addCellRaw hc), mem_addCellRaw hc]
  by_cases h : x = c
  · subst h; simp [hc.1]
  · simp [h]

private theorem remCorners_nonempty {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    (remCorners μ).Nonempty := by
  have hne : μ.cells.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hμ
    ext x
    simp [h0]
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image μ.cells (fun x => x.1 + x.2) hne
  refine ⟨c, mem_remCorners.2 ⟨(YoungDiagram.mem_cells _).1 hc, ?_, ?_⟩⟩
  · intro h1
    have hle := hmax (c.1 + 1, c.2) ((YoungDiagram.mem_cells _).2 h1)
    dsimp at hle; omega
  · intro h2
    have hle := hmax (c.1, c.2 + 1) ((YoungDiagram.mem_cells _).2 h2)
    dsimp at hle; omega

private theorem eq_bot_iff_card_zero {μ : YoungDiagram} : μ = ⊥ ↔ μ.card = 0 := by
  constructor
  · rintro rfl; simp [YoungDiagram.card]
  · intro h
    have hemp : μ.cells = ∅ := Finset.card_eq_zero.1 h
    ext x
    simp [hemp]

/-! ### Section 2: Standard Young tableaux and the branching rule -/

private theorem syt_ext {μ : YoungDiagram} {T₁ T₂ : SYT μ} (h : T₁.toEquiv = T₂.toEquiv) :
    T₁ = T₂ := by
  cases T₁; cases T₂; simp only [SYT.mk.injEq]; exact h

private theorem syt_finite (μ : YoungDiagram) : Finite (SYT μ) :=
  Finite.of_injective (fun T : SYT μ => T.toEquiv) (fun _ _ h => syt_ext h)

private theorem sytCount_bot : sytCount ⊥ = 1 := by
  have huniq : Unique (SYT ⊥) :=
    { default :=
        { toEquiv :=
            { toFun := fun x => absurd ((YoungDiagram.mem_cells _).1 x.2) (YoungDiagram.notMem_bot x.1)
              invFun := fun y => absurd y.2 (by simp [YoungDiagram.card])
              left_inv := fun x => absurd ((YoungDiagram.mem_cells _).1 x.2) (YoungDiagram.notMem_bot x.1)
              right_inv := fun y => absurd y.2 (by simp [YoungDiagram.card]) }
          row_strict := fun h₁ => absurd ((YoungDiagram.mem_cells _).1 h₁) (YoungDiagram.notMem_bot _)
          col_strict := fun h₁ => absurd ((YoungDiagram.mem_cells _).1 h₁) (YoungDiagram.notMem_bot _) }
      uniq := fun T => by
        apply syt_ext
        ext x
        exact absurd ((YoungDiagram.mem_cells _).1 x.2) (YoungDiagram.notMem_bot x.1) }
  unfold sytCount
  exact Nat.card_unique

private theorem syt_max_isRem {μ : YoungDiagram} (hμ : μ ≠ ⊥) (T : SYT μ) :
    isRem μ (T.toEquiv.symm ⟨μ.card - 1, by
      have hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
      omega⟩).1 := by
  have hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
  set top : Fin μ.card := ⟨μ.card - 1, by omega⟩
  set c := T.toEquiv.symm top
  have hTc : T.toEquiv c = top := T.toEquiv.apply_symm_apply top
  refine ⟨(YoungDiagram.mem_cells _).1 c.2, ?_, ?_⟩
  · intro h1
    have hlt := T.col_strict c.2 ((YoungDiagram.mem_cells _).2 h1) (Nat.lt_succ_self c.1.1)
    rw [show (⟨(c.1.1, c.1.2), c.2⟩ : μ.cells) = c from rfl, hTc] at hlt
    have hlt2 := (T.toEquiv ⟨(c.1.1 + 1, c.1.2), (YoungDiagram.mem_cells _).2 h1⟩).isLt
    change (μ.card - 1) < _ at hlt
    omega
  · intro h2
    have hlt := T.row_strict c.2 ((YoungDiagram.mem_cells _).2 h2) (Nat.lt_succ_self c.1.2)
    rw [show (⟨(c.1.1, c.1.2), c.2⟩ : μ.cells) = c from rfl, hTc] at hlt
    have hlt2 := (T.toEquiv ⟨(c.1.1, c.1.2 + 1), (YoungDiagram.mem_cells _).2 h2⟩).isLt
    change (μ.card - 1) < _ at hlt
    omega

private noncomputable def sytRestrict {μ : YoungDiagram} (hμ : μ ≠ ⊥) (T : SYT μ) :
    Σ v : remCorners μ, SYT (eraseCellRaw μ v.1) :=
  let hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
  let top : Fin μ.card := ⟨μ.card - 1, by omega⟩
  let c := T.toEquiv.symm top
  let hc_rem : isRem μ c.1 := syt_max_isRem hμ T
  let v : remCorners μ := ⟨c.1, mem_remCorners.2 hc_rem⟩
  let hcard : (eraseCellRaw μ v.1).card + 1 = μ.card := card_eraseCellRaw hc_rem
  ⟨v,
    { toEquiv :=
        { toFun := fun x =>
            have hx : x.1 ≠ c.1 ∧ x.1 ∈ μ :=
              (mem_eraseCellRaw hc_rem).1 ((YoungDiagram.mem_cells _).1 x.2)
            let y := T.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2 hx.2⟩
            have hy : y ≠ top := fun heq => by
              have := T.toEquiv.injective (heq.trans (T.toEquiv.apply_symm_apply top).symm)
              exact hx.1 (congrArg Subtype.val this)
            ⟨y.1, by
              have hyval : y.1 ≠ μ.card - 1 := fun h => hy (Fin.ext h)
              have hylt : y.1 < μ.card := y.2
              omega⟩
          invFun := fun k =>
            let z := T.toEquiv.symm ⟨k.1, by omega⟩
            have hzne : z.1 ≠ c.1 := fun heq => by
              have hz : z = c := Subtype.ext heq
              have := T.toEquiv.symm.injective hz
              have h1 : k.1 = μ.card - 1 := congrArg Fin.val this
              have hk := k.2
              omega
            ⟨z.1, (YoungDiagram.mem_cells _).2
              ((mem_eraseCellRaw hc_rem).2 ⟨hzne, (YoungDiagram.mem_cells _).1 z.2⟩)⟩
          left_inv := fun x => by
            apply Subtype.ext
            dsimp only
            have hx : x.1 ∈ μ.cells :=
              (YoungDiagram.mem_cells _).2
                ((mem_eraseCellRaw hc_rem).1 ((YoungDiagram.mem_cells _).1 x.2)).2
            have hsub : T.toEquiv.symm (T.toEquiv ⟨x.1, hx⟩) = ⟨x.1, hx⟩ :=
              T.toEquiv.symm_apply_apply ⟨x.1, hx⟩
            exact congrArg Subtype.val hsub
          right_inv := fun k => by
            apply Fin.ext
            dsimp only
            have hsub : T.toEquiv (T.toEquiv.symm ⟨k.1, by omega⟩) = ⟨k.1, by omega⟩ :=
              T.toEquiv.apply_symm_apply _
            exact congrArg Fin.val hsub }
      row_strict := fun h₁ h₂ hlt => by
        change (T.toEquiv _).1 < (T.toEquiv _).1
        exact T.row_strict _ _ hlt
      col_strict := fun h₁ h₂ hlt => by
        change (T.toEquiv _).1 < (T.toEquiv _).1
        exact T.col_strict _ _ hlt }⟩

private noncomputable def sytExtend {μ : YoungDiagram} (hμ : μ ≠ ⊥)
    (v : remCorners μ) (T' : SYT (eraseCellRaw μ v.1)) : SYT μ :=
  let hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
  let top : Fin μ.card := ⟨μ.card - 1, by omega⟩
  let hv : isRem μ v.1 := mem_remCorners.1 v.2
  let hcard : (eraseCellRaw μ v.1).card + 1 = μ.card := card_eraseCellRaw hv
  { toEquiv :=
      { toFun := fun x =>
          if hxv : x.1 = v.1 then top
          else
            let y := T'.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2
              ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)⟩
            ⟨y.1, by have := y.2; omega⟩
        invFun := fun k =>
          if hk : k.1 = μ.card - 1 then ⟨v.1, (YoungDiagram.mem_cells _).2 hv.1⟩
          else
            let z := T'.toEquiv.symm ⟨k.1, by have := k.2; omega⟩
            ⟨z.1, (YoungDiagram.mem_cells _).2
              ((mem_eraseCellRaw hv).1 ((YoungDiagram.mem_cells _).1 z.2)).2⟩
        left_inv := fun x => by
          apply Subtype.ext
          set f : μ.cells → Fin μ.card := fun x =>
            if hxv : x.1 = v.1 then top
            else
              let y := T'.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2
                ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)⟩
              ⟨y.1, by have := y.2; omega⟩
          change (if hk : (f x).1 = μ.card - 1 then
            (⟨v.1, (YoungDiagram.mem_cells _).2 hv.1⟩ : μ.cells) else _).1 = x.1
          by_cases hxv : x.1 = v.1
          · have hfx : (f x).1 = μ.card - 1 := by dsimp only [f]; rw [dif_pos hxv]
            rw [dif_pos hfx]
            exact hxv.symm
          · have hx' : x.1 ∈ (eraseCellRaw μ v.1).cells :=
              (YoungDiagram.mem_cells _).2
                ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)
            have hfx : (f x).1 = (T'.toEquiv ⟨x.1, hx'⟩).1 := by dsimp only [f]; rw [dif_neg hxv]
            have hlt : (T'.toEquiv ⟨x.1, hx'⟩).1 < (eraseCellRaw μ v.1).card :=
              (T'.toEquiv ⟨x.1, hx'⟩).2
            have hne : (f x).1 ≠ μ.card - 1 := by rw [hfx]; omega
            rw [dif_neg hne]
            have hflt : (f x).1 < (eraseCellRaw μ v.1).card := by rw [hfx]; exact hlt
            change (T'.toEquiv.symm ⟨(f x).1, hflt⟩).1 = x.1
            have hfin : (⟨(f x).1, hflt⟩ : Fin (eraseCellRaw μ v.1).card) = T'.toEquiv ⟨x.1, hx'⟩ :=
              Fin.ext hfx
            rw [hfin]
            exact congrArg Subtype.val (T'.toEquiv.symm_apply_apply ⟨x.1, hx'⟩)
        right_inv := fun k => by
          apply Fin.ext
          set g : Fin μ.card → μ.cells := fun k =>
            if hk : k.1 = μ.card - 1 then ⟨v.1, (YoungDiagram.mem_cells _).2 hv.1⟩
            else
              let z := T'.toEquiv.symm ⟨k.1, by have := k.2; omega⟩
              ⟨z.1, (YoungDiagram.mem_cells _).2
                ((mem_eraseCellRaw hv).1 ((YoungDiagram.mem_cells _).1 z.2)).2⟩
          change (if hxv : (g k).1 = v.1 then top else _).1 = k.1
          by_cases hk : k.1 = μ.card - 1
          · have hgk : (g k).1 = v.1 := by dsimp only [g]; rw [dif_pos hk]
            rw [dif_pos hgk]
            exact hk.symm
          · have hklt : k.1 < (eraseCellRaw μ v.1).card := by have := k.2; omega
            have hgk : (g k).1 = (T'.toEquiv.symm ⟨k.1, hklt⟩).1 := by
              dsimp only [g]; rw [dif_neg hk]
            have hzne : (g k).1 ≠ v.1 := by
              rw [hgk]
              exact ((mem_eraseCellRaw hv).1
                ((YoungDiagram.mem_cells _).1 (T'.toEquiv.symm ⟨k.1, hklt⟩).2)).1
            rw [dif_neg hzne]
            change (T'.toEquiv ⟨(g k).1, (YoungDiagram.mem_cells _).2
              ((mem_eraseCellRaw hv).2 ⟨hzne, (YoungDiagram.mem_cells _).1 (g k).2⟩)⟩).1 = k.1
            have hsub : (⟨(g k).1, (YoungDiagram.mem_cells _).2
                ((mem_eraseCellRaw hv).2 ⟨hzne, (YoungDiagram.mem_cells _).1 (g k).2⟩)⟩ :
                (eraseCellRaw μ v.1).cells) = T'.toEquiv.symm ⟨k.1, hklt⟩ :=
              Subtype.ext hgk
            rw [hsub]
            exact congrArg Fin.val (T'.toEquiv.apply_symm_apply ⟨k.1, hklt⟩) }
    row_strict := fun {i j₁ j₂} h₁ h₂ hlt => by
      have h1ne : (i, j₁) ≠ v.1 := fun heq => by
        have hmem : (v.1.1, v.1.2 + 1) ∈ μ := by
          have hup : (i, j₁ + 1) ∈ μ :=
            μ.up_left_mem (le_refl i) (by omega) ((YoungDiagram.mem_cells _).1 h₂)
          have hi : v.1.1 = i := (congrArg Prod.fst heq).symm
          have hj : v.1.2 = j₁ := (congrArg Prod.snd heq).symm
          rw [hi, hj]
          exact hup
        exact hv.2.2 hmem
      change (if hxv : (i, j₁) = v.1 then top else
        ⟨(T'.toEquiv ⟨(i, j₁), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 h₁⟩)⟩).1, _⟩) <
        (if hxv : (i, j₂) = v.1 then top else
        ⟨(T'.toEquiv ⟨(i, j₂), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 h₂⟩)⟩).1, _⟩)
      rw [dif_neg h1ne]
      by_cases h2ne : (i, j₂) = v.1
      · rw [dif_pos h2ne]
        change (T'.toEquiv _).1 < μ.card - 1
        have := (T'.toEquiv ⟨(i, j₁), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨h1ne, (YoungDiagram.mem_cells _).1 h₁⟩)⟩).2
        omega
      · rw [dif_neg h2ne]
        exact T'.row_strict _ _ hlt
    col_strict := fun {i₁ i₂ j} h₁ h₂ hlt => by
      have h1ne : (i₁, j) ≠ v.1 := fun heq => by
        have hmem : (v.1.1 + 1, v.1.2) ∈ μ := by
          have hup : (i₁ + 1, j) ∈ μ :=
            μ.up_left_mem (by omega) (le_refl j) ((YoungDiagram.mem_cells _).1 h₂)
          have hi : v.1.1 = i₁ := (congrArg Prod.fst heq).symm
          have hj : v.1.2 = j := (congrArg Prod.snd heq).symm
          rw [hi, hj]
          exact hup
        exact hv.2.1 hmem
      change (if hxv : (i₁, j) = v.1 then top else
        ⟨(T'.toEquiv ⟨(i₁, j), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 h₁⟩)⟩).1, _⟩) <
        (if hxv : (i₂, j) = v.1 then top else
        ⟨(T'.toEquiv ⟨(i₂, j), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 h₂⟩)⟩).1, _⟩)
      rw [dif_neg h1ne]
      by_cases h2ne : (i₂, j) = v.1
      · rw [dif_pos h2ne]
        change (T'.toEquiv _).1 < μ.card - 1
        have := (T'.toEquiv ⟨(i₁, j), (YoungDiagram.mem_cells _).2
          ((mem_eraseCellRaw hv).2 ⟨h1ne, (YoungDiagram.mem_cells _).1 h₁⟩)⟩).2
        omega
      · rw [dif_neg h2ne]
        exact T'.col_strict _ _ hlt }

private theorem sytExtend_toEquiv_val {μ : YoungDiagram} (hμ : μ ≠ ⊥)
    (v : remCorners μ) (T' : SYT (eraseCellRaw μ v.1)) (x : μ.cells) :
    ((sytExtend hμ v T').toEquiv x).1 =
      if hxv : x.1 = v.1 then μ.card - 1
      else (T'.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2
        ((mem_eraseCellRaw (mem_remCorners.1 v.2)).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)⟩).1 := by
  have hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
  have hv : isRem μ v.1 := mem_remCorners.1 v.2
  have hcard : (eraseCellRaw μ v.1).card + 1 = μ.card := card_eraseCellRaw hv
  change (if hxv : x.1 = v.1 then (⟨μ.card - 1, by omega⟩ : Fin μ.card)
    else ⟨(T'.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2
      ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)⟩).1,
      by have := (T'.toEquiv ⟨x.1, (YoungDiagram.mem_cells _).2
        ((mem_eraseCellRaw hv).2 ⟨hxv, (YoungDiagram.mem_cells _).1 x.2⟩)⟩).2; omega⟩).1 = _
  by_cases hxv : x.1 = v.1
  · rw [dif_pos hxv, dif_pos hxv]
  · rw [dif_neg hxv, dif_neg hxv]

private theorem sytExtend_symm_top {μ : YoungDiagram} (hμ : μ ≠ ⊥)
    (v : remCorners μ) (T' : SYT (eraseCellRaw μ v.1)) :
    ((sytExtend hμ v T').toEquiv.symm ⟨μ.card - 1, by
      have hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
      omega⟩).1 = v.1 := by
  have hv : isRem μ v.1 := mem_remCorners.1 v.2
  change (if hk : μ.card - 1 = μ.card - 1 then
    (⟨v.1, (YoungDiagram.mem_cells _).2 hv.1⟩ : μ.cells) else _).1 = v.1
  rw [dif_pos rfl]

private noncomputable def sytBranchEquiv {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    SYT μ ≃ Σ v : remCorners μ, SYT (eraseCellRaw μ v.1) where
  toFun := sytRestrict hμ
  invFun := fun p => sytExtend hμ p.1 p.2
  left_inv := fun T => by
    apply syt_ext
    ext x
    have hpos : 0 < μ.card := Nat.pos_of_ne_zero (fun h0 => hμ (eq_bot_iff_card_zero.2 h0))
    set top : Fin μ.card := ⟨μ.card - 1, by omega⟩
    rw [sytExtend_toEquiv_val hμ (sytRestrict hμ T).1 (sytRestrict hμ T).2 x]
    have hfst : (sytRestrict hμ T).1.1 = (T.toEquiv.symm top).1 := rfl
    by_cases hxv : x.1 = (sytRestrict hμ T).1.1
    · rw [dif_pos hxv]
      have hx : x = T.toEquiv.symm top := Subtype.ext (hxv.trans hfst)
      rw [hx, T.toEquiv.apply_symm_apply]
    · rw [dif_neg hxv]
      rfl
  right_inv := fun ⟨v, T'⟩ => by
    have hv : isRem μ v.1 := mem_remCorners.1 v.2
    have h1 : (sytRestrict hμ (sytExtend hμ v T')).1 = v := by
      apply Subtype.ext
      exact sytExtend_symm_top hμ v T'
    refine Sigma.ext h1 ?_
    have h2 : ∀ (w : remCorners μ) (hw : w = v) (S : SYT (eraseCellRaw μ w.1)),
        (∀ x : (eraseCellRaw μ v.1).cells,
          (S.toEquiv ⟨x.1, by rw [hw]; exact x.2⟩).1 = (T'.toEquiv x).1) →
        HEq S T' := by
      rintro w rfl S hS
      apply heq_of_eq
      apply syt_ext
      ext x
      exact hS x
    refine h2 _ h1 _ (fun x => ?_)
    have hxv : x.1 ≠ v.1 := ((mem_eraseCellRaw hv).1 ((YoungDiagram.mem_cells _).1 x.2)).1
    have hval := sytExtend_toEquiv_val hμ v T' ⟨x.1, (YoungDiagram.mem_cells _).2
      ((mem_eraseCellRaw hv).1 ((YoungDiagram.mem_cells _).1 x.2)).2⟩
    rw [dif_neg hxv] at hval
    exact hval

private theorem sytCount_branching {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    sytCount μ = ∑ v ∈ remCorners μ, sytCount (eraseCellRaw μ v) := by
  have : ∀ v : remCorners μ, Finite (SYT (eraseCellRaw μ v.1)) :=
    fun v => syt_finite (eraseCellRaw μ v.1)
  calc sytCount μ
      = Nat.card (SYT μ) := rfl
    _ = Nat.card (Σ v : remCorners μ, SYT (eraseCellRaw μ v.1)) :=
          Nat.card_congr (sytBranchEquiv hμ)
    _ = ∑ v : remCorners μ, Nat.card (SYT (eraseCellRaw μ v.1)) := by
          rw [Nat.card_sigma]
    _ = ∑ v ∈ remCorners μ, sytCount (eraseCellRaw μ v) := by
          change ∑ v : remCorners μ, sytCount (eraseCellRaw μ v.1) = _
          rw [Finset.sum_coe_sort (remCorners μ) (fun v => sytCount (eraseCellRaw μ v))]

/-! ### Section 3: Hook-length formula via 1D telescoping hook-walk -/

private theorem hookLen_pos {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : 1 ≤ hookLen μ c := by
  have hr : c.2 < μ.rowLen c.1 := μ.mem_iff_lt_rowLen.1 hc
  have hco : c.1 < μ.colLen c.2 := μ.mem_iff_lt_colLen.1 hc
  unfold hookLen
  omega

private theorem hookLen_eq_one_iff {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    hookLen μ c = 1 ↔ isRem μ c := by
  have hr : c.2 < μ.rowLen c.1 := μ.mem_iff_lt_rowLen.1 hc
  have hco : c.1 < μ.colLen c.2 := μ.mem_iff_lt_colLen.1 hc
  unfold hookLen isRem
  rw [μ.mem_iff_lt_colLen (i := c.1 + 1) (j := c.2),
    μ.mem_iff_lt_rowLen (i := c.1) (j := c.2 + 1)]
  constructor
  · intro h; refine ⟨hc, ?_, ?_⟩ <;> omega
  · rintro ⟨_, h1, h2⟩; omega

private theorem rowLen_of_isRem {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v) :
    μ.rowLen v.1 = v.2 + 1 := by
  have h1 : v.2 < μ.rowLen v.1 := μ.mem_iff_lt_rowLen.1 hv.1
  have h2 : ¬ (v.2 + 1 < μ.rowLen v.1) := fun h => hv.2.2 (μ.mem_iff_lt_rowLen.2 h)
  omega

private theorem colLen_of_isRem {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v) :
    μ.colLen v.2 = v.1 + 1 := by
  have h1 : v.1 < μ.colLen v.2 := μ.mem_iff_lt_colLen.1 hv.1
  have h2 : ¬ (v.1 + 1 < μ.colLen v.2) := fun h => hv.2.1 (μ.mem_iff_lt_colLen.2 h)
  omega

private theorem hookLen_sum_corner {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v)
    {i j : ℕ} (hi : i ≤ v.1) (hj : j ≤ v.2) :
    (hookLen μ (i, v.2) - 1) + (hookLen μ (v.1, j) - 1) = hookLen μ (i, j) - 1 := by
  have hmem_ib : (i, v.2) ∈ μ := μ.up_left_mem hi (le_refl _) hv.1
  have hmem_aj : (v.1, j) ∈ μ := μ.up_left_mem (le_refl _) hj hv.1
  have hmem_ij : (i, j) ∈ μ := μ.up_left_mem hi hj hv.1
  have hr1 : v.2 < μ.rowLen i := μ.mem_iff_lt_rowLen.1 hmem_ib
  have hc1 : v.1 < μ.colLen j := μ.mem_iff_lt_colLen.1 hmem_aj
  have hra : μ.rowLen v.1 = v.2 + 1 := rowLen_of_isRem hv
  have hcb : μ.colLen v.2 = v.1 + 1 := colLen_of_isRem hv
  unfold hookLen
  dsimp only
  omega

private theorem hookLen_gt_one_of_lt_row {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v)
    {i : ℕ} (hi : i < v.1) : 2 ≤ hookLen μ (i, v.2) := by
  have hmem : (i, v.2) ∈ μ := μ.up_left_mem (by omega) (le_refl _) hv.1
  have hr : v.2 < μ.rowLen i := μ.mem_iff_lt_rowLen.1 hmem
  have hc : μ.colLen v.2 = v.1 + 1 := colLen_of_isRem hv
  unfold hookLen; dsimp only; omega

private theorem hookLen_gt_one_of_lt_col {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v)
    {j : ℕ} (hj : j < v.2) : 2 ≤ hookLen μ (v.1, j) := by
  have hmem : (v.1, j) ∈ μ := μ.up_left_mem (le_refl _) (by omega) hv.1
  have hc : v.1 < μ.colLen j := μ.mem_iff_lt_colLen.1 hmem
  have hr : μ.rowLen v.1 = v.2 + 1 := rowLen_of_isRem hv
  unfold hookLen; dsimp only; omega

private theorem hookLen_lt_of_gt_row {μ : YoungDiagram} {i i' j : ℕ} (hmem : (i', j) ∈ μ)
    (hlt : i < i') : hookLen μ (i', j) < hookLen μ (i, j) := by
  have hmem0 : (i, j) ∈ μ := μ.up_left_mem (by omega) (le_refl _) hmem
  have hr0 : μ.rowLen i' ≤ μ.rowLen i := μ.rowLen_anti i i' (by omega)
  have hr1 : j < μ.rowLen i' := μ.mem_iff_lt_rowLen.1 hmem
  have hc1 : i' < μ.colLen j := μ.mem_iff_lt_colLen.1 hmem
  unfold hookLen; dsimp only; omega

private theorem hookLen_lt_of_gt_col {μ : YoungDiagram} {i j j' : ℕ} (hmem : (i, j') ∈ μ)
    (hlt : j < j') : hookLen μ (i, j') < hookLen μ (i, j) := by
  have hmem0 : (i, j) ∈ μ := μ.up_left_mem (le_refl _) (by omega) hmem
  have hc0 : μ.colLen j' ≤ μ.colLen j := μ.colLen_anti j j' (by omega)
  have hr1 : j' < μ.rowLen i := μ.mem_iff_lt_rowLen.1 hmem
  have hc1 : i < μ.colLen j' := μ.mem_iff_lt_colLen.1 hmem
  unfold hookLen; dsimp only; omega

/-- Explicit 1D telescoping probability used in the Greene–Nijenhuis–Wilf hook-walk factorization. -/
private noncomputable def oneDProb (g : ℕ → ℚ) (a i : ℕ) : ℚ :=
  if i = a then 1
  else if i < a then (g i - 1)⁻¹ * ∏ k ∈ Finset.Ioo i a, (g k / (g k - 1))
  else 0

private theorem sum_Ioc_oneDProb (g : ℕ → ℚ) (a : ℕ) (hg : ∀ k < a, g k ≠ 1) :
    ∀ i < a, ∑ i' ∈ Finset.Ioc i a, oneDProb g a i' =
      ∏ k ∈ Finset.Ioo i a, (g k / (g k - 1)) := by
  intro i hi
  obtain ⟨d, hd⟩ : ∃ d, a - i = d + 1 := ⟨a - i - 1, by omega⟩
  induction d generalizing i with
  | zero =>
    have hia : i + 1 = a := by omega
    have hIoc : Finset.Ioc i a = {a} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have hIoo : Finset.Ioo i a = ∅ := by
      ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hIoc, hIoo, Finset.sum_singleton, Finset.prod_empty, oneDProb, if_pos rfl]
  | succ d ih =>
    have hi1 : i + 1 < a := by omega
    have hIoc : Finset.Ioc i a = insert (i + 1) (Finset.Ioc (i + 1) a) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIoo : Finset.Ioo i a = insert (i + 1) (Finset.Ioo (i + 1) a) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih (i + 1) hi1 (by omega), hIoo,
      Finset.prod_insert (by simp)]
    rw [oneDProb, if_neg (by omega), if_pos hi1]
    have hne : g (i + 1) - 1 ≠ 0 := sub_ne_zero.2 (hg (i + 1) hi1)
    field_simp [hne]
    ring

private theorem sum_Ioc_oneDProb_eq_mul (g : ℕ → ℚ) (a : ℕ) (hg : ∀ k < a, g k ≠ 1)
    {i : ℕ} (hi : i < a) :
    ∑ i' ∈ Finset.Ioc i a, oneDProb g a i' = (g i - 1) * oneDProb g a i := by
  rw [sum_Ioc_oneDProb g a hg i hi, oneDProb, if_neg (by omega), if_pos hi]
  have hne : g i - 1 ≠ 0 := sub_ne_zero.2 (hg i hi)
  field_simp [hne]

private theorem sum_range_oneDProb (g : ℕ → ℚ) (a : ℕ) (hg : ∀ k < a, g k ≠ 1) :
    ∑ i ∈ Finset.range (a + 1), oneDProb g a i = ∏ k ∈ Finset.range a, (g k / (g k - 1)) := by
  rcases a with _ | a
  · simp [oneDProb]
  · have hsplit : Finset.range (a + 2) = insert 0 (Finset.Ioc 0 (a + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hsplit2 : Finset.range (a + 1) = insert 0 (Finset.Ioo 0 (a + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hsplit, Finset.sum_insert (by simp), sum_Ioc_oneDProb g (a + 1) hg 0 (by omega),
      oneDProb, if_neg (by omega), if_pos (by omega), hsplit2, Finset.prod_insert (by simp)]
    have hne : g 0 - 1 ≠ 0 := sub_ne_zero.2 (hg 0 (by omega))
    field_simp [hne]
    ring

private noncomputable def hookProb (μ : YoungDiagram) (c v : ℕ × ℕ) : ℚ :=
  oneDProb (fun i => (hookLen μ (i, v.2) : ℚ)) v.1 c.1 *
    oneDProb (fun j => (hookLen μ (v.1, j) : ℚ)) v.2 c.2

private theorem hookProb_eq_zero_of_gt_fst {μ : YoungDiagram} {c v : ℕ × ℕ} (h : v.1 < c.1) :
    hookProb μ c v = 0 := by
  unfold hookProb
  have h0 : oneDProb (fun i => (hookLen μ (i, v.2) : ℚ)) v.1 c.1 = 0 := by
    rw [oneDProb, if_neg (by omega), if_neg (by omega)]
  rw [h0, zero_mul]

private theorem hookProb_eq_zero_of_gt_snd {μ : YoungDiagram} {c v : ℕ × ℕ} (h : v.2 < c.2) :
    hookProb μ c v = 0 := by
  unfold hookProb
  have h0 : oneDProb (fun j => (hookLen μ (v.1, j) : ℚ)) v.2 c.2 = 0 := by
    rw [oneDProb, if_neg (by omega), if_neg (by omega)]
  rw [h0, mul_zero]

private theorem sum_cells_hookProb (μ : YoungDiagram) {v : ℕ × ℕ} (hv : isRem μ v) :
    ∑ c ∈ μ.cells, hookProb μ c v =
      (∏ k ∈ Finset.range v.1, ((hookLen μ (k, v.2) : ℚ) / ((hookLen μ (k, v.2) : ℚ) - 1))) *
      (∏ l ∈ Finset.range v.2, ((hookLen μ (v.1, l) : ℚ) / ((hookLen μ (v.1, l) : ℚ) - 1))) := by
  have hsub : Finset.range (v.1 + 1) ×ˢ Finset.range (v.2 + 1) ⊆ μ.cells := by
    intro c hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    exact (YoungDiagram.mem_cells _).2 (μ.up_left_mem (by omega) (by omega) hv.1)
  have hzero : ∀ c ∈ μ.cells, c ∉ Finset.range (v.1 + 1) ×ˢ Finset.range (v.2 + 1) →
      hookProb μ c v = 0 := by
    intro c _ hc
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hc
    rcases hc with h1 | h2
    · exact hookProb_eq_zero_of_gt_fst (by omega)
    · exact hookProb_eq_zero_of_gt_snd (by omega)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_product]
  have hfactor :
      ∑ i ∈ Finset.range (v.1 + 1), ∑ j ∈ Finset.range (v.2 + 1), hookProb μ (i, j) v =
      (∑ i ∈ Finset.range (v.1 + 1), oneDProb (fun k => (hookLen μ (k, v.2) : ℚ)) v.1 i) *
      (∑ j ∈ Finset.range (v.2 + 1), oneDProb (fun l => (hookLen μ (v.1, l) : ℚ)) v.2 j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hfactor]
  have hg1 : ∀ k < v.1, (hookLen μ (k, v.2) : ℚ) ≠ 1 := fun k hk => by
    have := hookLen_gt_one_of_lt_row hv hk
    exact_mod_cast (by omega : hookLen μ (k, v.2) ≠ 1)
  have hg2 : ∀ l < v.2, (hookLen μ (v.1, l) : ℚ) ≠ 1 := fun l hl => by
    have := hookLen_gt_one_of_lt_col hv hl
    exact_mod_cast (by omega : hookLen μ (v.1, l) ≠ 1)
  rw [sum_range_oneDProb _ v.1 hg1, sum_range_oneDProb _ v.2 hg2]

private theorem hookProb_recurrence (μ : YoungDiagram) {c v : ℕ × ℕ} (hc : c ∈ μ)
    (hgt : 1 < hookLen μ c) (hv : isRem μ v) :
    ((hookLen μ c : ℚ) - 1) * hookProb μ c v =
      (∑ i' ∈ Finset.Ioo c.1 (μ.colLen c.2), hookProb μ (i', c.2) v) +
      (∑ j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), hookProb μ (c.1, j') v) := by
  have hg1 : ∀ k < v.1, (hookLen μ (k, v.2) : ℚ) ≠ 1 := fun k hk => by
    have := hookLen_gt_one_of_lt_row hv hk
    exact_mod_cast (by omega : hookLen μ (k, v.2) ≠ 1)
  have hg2 : ∀ l < v.2, (hookLen μ (v.1, l) : ℚ) ≠ 1 := fun l hl => by
    have := hookLen_gt_one_of_lt_col hv hl
    exact_mod_cast (by omega : hookLen μ (v.1, l) ≠ 1)
  by_cases hle : c.1 ≤ v.1 ∧ c.2 ≤ v.2
  · have hcv : c ≠ v := fun heq => by
      subst heq
      have := (hookLen_eq_one_iff hc).2 hv
      omega
    have hdown :
        ∑ i' ∈ Finset.Ioo c.1 (μ.colLen c.2), hookProb μ (i', c.2) v =
        if c.1 < v.1 then
          ((hookLen μ (c.1, v.2) : ℚ) - 1) * hookProb μ c v
        else 0 := by
      split_ifs with hlt
      · have hcol_ge : v.1 < μ.colLen c.2 := by
          have := μ.colLen_anti c.2 v.2 hle.2
          have := colLen_of_isRem hv
          omega
        have hsub : Finset.Ioc c.1 v.1 ⊆ Finset.Ioo c.1 (μ.colLen c.2) := by
          intro x hx; simp only [Finset.mem_Ioc, Finset.mem_Ioo] at hx ⊢; omega
        have hzero : ∀ x ∈ Finset.Ioo c.1 (μ.colLen c.2), x ∉ Finset.Ioc c.1 v.1 →
            hookProb μ (x, c.2) v = 0 := by
          intro x hx hxnot
          simp only [Finset.mem_Ioo] at hx
          simp only [Finset.mem_Ioc, not_and_or, not_le] at hxnot
          have hgtv : v.1 < x := by omega
          exact hookProb_eq_zero_of_gt_fst hgtv
        rw [← Finset.sum_subset hsub hzero]
        unfold hookProb
        dsimp only
        rw [← Finset.sum_mul, sum_Ioc_oneDProb_eq_mul _ v.1 hg1 hlt, mul_assoc]
      · refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_Ioo] at hx
        exact hookProb_eq_zero_of_gt_fst (by omega)
    have hright :
        ∑ j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), hookProb μ (c.1, j') v =
        if c.2 < v.2 then
          ((hookLen μ (v.1, c.2) : ℚ) - 1) * hookProb μ c v
        else 0 := by
      split_ifs with hlt
      · have hrow_ge : v.2 < μ.rowLen c.1 := by
          have := μ.rowLen_anti c.1 v.1 hle.1
          have := rowLen_of_isRem hv
          omega
        have hsub : Finset.Ioc c.2 v.2 ⊆ Finset.Ioo c.2 (μ.rowLen c.1) := by
          intro x hx; simp only [Finset.mem_Ioc, Finset.mem_Ioo] at hx ⊢; omega
        have hzero : ∀ x ∈ Finset.Ioo c.2 (μ.rowLen c.1), x ∉ Finset.Ioc c.2 v.2 →
            hookProb μ (c.1, x) v = 0 := by
          intro x hx hxnot
          simp only [Finset.mem_Ioo] at hx
          simp only [Finset.mem_Ioc, not_and_or, not_le] at hxnot
          have hgtv : v.2 < x := by omega
          exact hookProb_eq_zero_of_gt_snd hgtv
        rw [← Finset.sum_subset hsub hzero]
        unfold hookProb
        dsimp only
        rw [← Finset.mul_sum, sum_Ioc_oneDProb_eq_mul _ v.2 hg2 hlt]
        ring
      · refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_Ioo] at hx
        exact hookProb_eq_zero_of_gt_snd (by omega)
    rw [hdown, hright]
    have hsum_nat := hookLen_sum_corner hv hle.1 hle.2
    have h1pos : 1 ≤ hookLen μ (c.1, v.2) := hookLen_pos (μ.up_left_mem hle.1 (le_refl _) hv.1)
    have h2pos : 1 ≤ hookLen μ (v.1, c.2) := hookLen_pos (μ.up_left_mem (le_refl _) hle.2 hv.1)
    have hsum_q : ((hookLen μ (c.1, v.2) : ℚ) - 1) + ((hookLen μ (v.1, c.2) : ℚ) - 1) =
        (hookLen μ c : ℚ) - 1 := by
      have hcast : ((hookLen μ (c.1, v.2) - 1 : ℕ) : ℚ) + ((hookLen μ (v.1, c.2) - 1 : ℕ) : ℚ) =
          ((hookLen μ c - 1 : ℕ) : ℚ) := by
        exact_mod_cast hsum_nat
      rw [Nat.cast_sub h1pos, Nat.cast_sub h2pos, Nat.cast_sub (by omega : 1 ≤ hookLen μ c)] at hcast
      simpa using hcast
    split_ifs with h1 h2 h2
    · rw [← add_mul, hsum_q]
    · have hc2 : c.2 = v.2 := by omega
      have h2eq : (hookLen μ (v.1, c.2) : ℚ) - 1 = 0 := by
        rw [hc2, (hookLen_eq_one_iff hv.1).2 hv]; norm_num
      rw [h2eq, add_zero] at hsum_q
      rw [hsum_q, add_zero]
    · have hc1 : c.1 = v.1 := by omega
      have h1eq : (hookLen μ (c.1, v.2) : ℚ) - 1 = 0 := by
        rw [hc1, (hookLen_eq_one_iff hv.1).2 hv]; norm_num
      rw [h1eq, zero_add] at hsum_q
      rw [hsum_q, zero_add]
    · exfalso; apply hcv; ext <;> omega
  · rw [not_and_or, not_le, not_le] at hle
    have hp0 : hookProb μ c v = 0 := by
      rcases hle with h1 | h2
      · exact hookProb_eq_zero_of_gt_fst h1
      · exact hookProb_eq_zero_of_gt_snd h2
    have hd0 : ∑ i' ∈ Finset.Ioo c.1 (μ.colLen c.2), hookProb μ (i', c.2) v = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_Ioo] at hx
      rcases hle with h1 | h2
      · exact hookProb_eq_zero_of_gt_fst (by omega)
      · exact hookProb_eq_zero_of_gt_snd h2
    have hr0 : ∑ j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), hookProb μ (c.1, j') v = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_Ioo] at hx
      rcases hle with h1 | h2
      · exact hookProb_eq_zero_of_gt_fst h1
      · exact hookProb_eq_zero_of_gt_snd (by omega)
    rw [hp0, mul_zero, hd0, hr0, add_zero]

private theorem sum_remCorners_hookProb (μ : YoungDiagram) :
    ∀ h : ℕ, ∀ c : ℕ × ℕ, c ∈ μ → hookLen μ c = h →
      ∑ v ∈ remCorners μ, hookProb μ c v = 1 := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro c hc hlen
    have hpos : 1 ≤ h := hlen ▸ hookLen_pos hc
    by_cases h1 : h = 1
    · have hrem : isRem μ c := (hookLen_eq_one_iff hc).1 (hlen.trans h1)
      have hmem : c ∈ remCorners μ := mem_remCorners.2 hrem
      rw [Finset.sum_eq_single c]
      · unfold hookProb oneDProb; simp
      · intro v hv hvc
        have hvrem := mem_remCorners.1 hv
        by_contra hne
        have hle1 : c.1 ≤ v.1 := by
          by_contra hgt; push Not at hgt
          exact hne (hookProb_eq_zero_of_gt_fst hgt)
        have hle2 : c.2 ≤ v.2 := by
          by_contra hgt; push Not at hgt
          exact hne (hookProb_eq_zero_of_gt_snd hgt)
        have hlt : c.1 < v.1 ∨ c.2 < v.2 := by
          by_contra hn; push Not at hn; apply hvc; ext <;> omega
        rcases hlt with hlt1 | hlt2
        · exact hrem.2.1 (μ.up_left_mem (by omega) hle2 hvrem.1)
        · exact hrem.2.2 (μ.up_left_mem hle1 (by omega) hvrem.1)
      · intro hcnot; exact absurd hmem hcnot
    · have hgt : 1 < hookLen μ c := by omega
      have hmul :
          ((hookLen μ c : ℚ) - 1) * (∑ v ∈ remCorners μ, hookProb μ c v) =
            (hookLen μ c : ℚ) - 1 := by
        rw [Finset.mul_sum]
        calc ∑ v ∈ remCorners μ, ((hookLen μ c : ℚ) - 1) * hookProb μ c v
            = ∑ v ∈ remCorners μ,
                ((∑ i' ∈ Finset.Ioo c.1 (μ.colLen c.2), hookProb μ (i', c.2) v) +
                 (∑ j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), hookProb μ (c.1, j') v)) :=
                Finset.sum_congr rfl fun v hv =>
                  hookProb_recurrence μ hc hgt (mem_remCorners.1 hv)
          _ = (∑ i' ∈ Finset.Ioo c.1 (μ.colLen c.2), ∑ v ∈ remCorners μ, hookProb μ (i', c.2) v) +
              (∑ j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), ∑ v ∈ remCorners μ, hookProb μ (c.1, j') v) := by
                rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := remCorners μ)]
          _ = (∑ _i' ∈ Finset.Ioo c.1 (μ.colLen c.2), (1 : ℚ)) +
              (∑ _j' ∈ Finset.Ioo c.2 (μ.rowLen c.1), (1 : ℚ)) := by
                congr 1
                · refine Finset.sum_congr rfl fun i' hi' => ?_
                  rw [Finset.mem_Ioo] at hi'
                  have hmem' : (i', c.2) ∈ μ := μ.mem_iff_lt_colLen.2 hi'.2
                  exact ih _ (hlen ▸ hookLen_lt_of_gt_row hmem' hi'.1) _ hmem' rfl
                · refine Finset.sum_congr rfl fun j' hj' => ?_
                  rw [Finset.mem_Ioo] at hj'
                  have hmem' : (c.1, j') ∈ μ := μ.mem_iff_lt_rowLen.2 hj'.2
                  exact ih _ (hlen ▸ hookLen_lt_of_gt_col hmem' hj'.1) _ hmem' rfl
          _ = (hookLen μ c : ℚ) - 1 := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo]
                have hr : c.2 < μ.rowLen c.1 := μ.mem_iff_lt_rowLen.1 hc
                have hco : c.1 < μ.colLen c.2 := μ.mem_iff_lt_colLen.1 hc
                have hnat : (μ.colLen c.2 - c.1 - 1) + (μ.rowLen c.1 - c.2 - 1) =
                    hookLen μ c - 1 := by
                  unfold hookLen; omega
                have hq : ((μ.colLen c.2 - c.1 - 1 : ℕ) : ℚ) +
                    ((μ.rowLen c.1 - c.2 - 1 : ℕ) : ℚ) = ((hookLen μ c - 1 : ℕ) : ℚ) := by
                  exact_mod_cast hnat
                rw [Nat.cast_sub (by omega : 1 ≤ hookLen μ c), Nat.cast_one] at hq
                exact hq
      have hne : (hookLen μ c : ℚ) - 1 ≠ 0 := by
        have : (1 : ℚ) < (hookLen μ c : ℚ) := by exact_mod_cast hgt
        linarith
      exact mul_left_cancel₀ hne (hmul.trans (mul_one _).symm)

private theorem rowLen_eraseCellRaw {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v) (i : ℕ) :
    (eraseCellRaw μ v).rowLen i = if i = v.1 then μ.rowLen i - 1 else μ.rowLen i := by
  split_ifs with hi
  · subst hi
    have hra := rowLen_of_isRem hv
    have hlt : ∀ j, j < (eraseCellRaw μ v).rowLen v.1 ↔ j < v.2 := by
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, mem_eraseCellRaw hv, YoungDiagram.mem_iff_lt_rowLen, hra]
      constructor
      · rintro ⟨hne, hj⟩
        have hjne : j ≠ v.2 := fun h => hne (by ext <;> simp [h])
        omega
      · intro hj
        exact ⟨fun h => by have := congrArg Prod.snd h; dsimp at this; omega, by omega⟩
    have heq : (eraseCellRaw μ v).rowLen v.1 = v.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd ((hlt _).2 h1) (lt_irrefl _)
      · exact absurd ((hlt _).1 h2) (lt_irrefl _)
    omega
  · have hlt : ∀ j, j < (eraseCellRaw μ v).rowLen i ↔ j < μ.rowLen i := by
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, mem_eraseCellRaw hv, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => hi (congrArg Prod.fst heq), h⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd ((hlt _).2 h1) (lt_irrefl _)
    · exact absurd ((hlt _).1 h2) (lt_irrefl _)

private theorem colLen_eraseCellRaw {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v) (j : ℕ) :
    (eraseCellRaw μ v).colLen j = if j = v.2 then μ.colLen j - 1 else μ.colLen j := by
  split_ifs with hj
  · subst hj
    have hcb := colLen_of_isRem hv
    have hlt : ∀ i, i < (eraseCellRaw μ v).colLen v.2 ↔ i < v.1 := by
      intro i
      rw [← YoungDiagram.mem_iff_lt_colLen, mem_eraseCellRaw hv, YoungDiagram.mem_iff_lt_colLen, hcb]
      constructor
      · rintro ⟨hne, hi⟩
        have hine : i ≠ v.1 := fun h => hne (by ext <;> simp [h])
        omega
      · intro hi
        exact ⟨fun h => by have := congrArg Prod.fst h; dsimp at this; omega, by omega⟩
    have heq : (eraseCellRaw μ v).colLen v.2 = v.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd ((hlt _).2 h1) (lt_irrefl _)
      · exact absurd ((hlt _).1 h2) (lt_irrefl _)
    omega
  · have hlt : ∀ i, i < (eraseCellRaw μ v).colLen j ↔ i < μ.colLen j := by
      intro i
      rw [← YoungDiagram.mem_iff_lt_colLen, mem_eraseCellRaw hv, YoungDiagram.mem_iff_lt_colLen]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => hj (congrArg Prod.snd heq), h⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd ((hlt _).2 h1) (lt_irrefl _)
    · exact absurd ((hlt _).1 h2) (lt_irrefl _)

private theorem hookLen_eraseCellRaw {μ : YoungDiagram} {v c : ℕ × ℕ} (hv : isRem μ v)
    (hc : c ∈ eraseCellRaw μ v) :
    hookLen (eraseCellRaw μ v) c =
      if c.1 = v.1 ∨ c.2 = v.2 then hookLen μ c - 1 else hookLen μ c := by
  have ⟨hcv, hcμ⟩ := (mem_eraseCellRaw hv).1 hc
  have hr : c.2 < μ.rowLen c.1 := μ.mem_iff_lt_rowLen.1 hcμ
  have hco : c.1 < μ.colLen c.2 := μ.mem_iff_lt_colLen.1 hcμ
  unfold hookLen
  rw [rowLen_eraseCellRaw hv, colLen_eraseCellRaw hv]
  by_cases h1 : c.1 = v.1 <;> by_cases h2 : c.2 = v.2
  · exfalso; apply hcv; ext <;> assumption
  · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1)]
    have hra := rowLen_of_isRem hv
    have hc2 : c.2 < v.2 := by
      have : c.2 < μ.rowLen v.1 := h1 ▸ hr
      have hc2ne : c.2 ≠ v.2 := h2
      omega
    have : μ.rowLen c.1 = v.2 + 1 := h1 ▸ hra
    omega
  · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]
    have hcb := colLen_of_isRem hv
    have hc1 : c.1 < v.1 := by
      have : c.1 < μ.colLen v.2 := h2 ▸ hco
      have hc1ne : c.1 ≠ v.1 := h1
      omega
    have : μ.colLen c.2 = v.1 + 1 := h2 ▸ hcb
    omega
  · rw [if_neg h1, if_neg h2, if_neg (by tauto)]

private theorem hookProd_eraseCellRaw {μ : YoungDiagram} {v : ℕ × ℕ} (hv : isRem μ v) :
    (∏ c ∈ μ.cells, (hookLen μ c : ℚ)) =
      (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) *
      (∏ k ∈ Finset.range v.1, ((hookLen μ (k, v.2) : ℚ) / ((hookLen μ (k, v.2) : ℚ) - 1))) *
      (∏ l ∈ Finset.range v.2, ((hookLen μ (v.1, l) : ℚ) / ((hookLen μ (v.1, l) : ℚ) - 1))) := by
  have hcells : μ.cells = insert v (eraseCellRaw μ v).cells := by
    ext x
    simp only [YoungDiagram.mem_cells, Finset.mem_insert, mem_eraseCellRaw hv]
    by_cases hx : x = v
    · subst hx; simp [hv.1]
    · simp [hx]
  have hvnot : v ∉ (eraseCellRaw μ v).cells := fun h =>
    ((mem_eraseCellRaw hv).1 ((YoungDiagram.mem_cells _).1 h)).1 rfl
  rw [hcells, Finset.prod_insert hvnot, (hookLen_eq_one_iff hv.1).2 hv, Nat.cast_one, one_mul]
  let S_row : Finset (ℕ × ℕ) := (Finset.range v.2).image (fun l => (v.1, l))
  let S_col : Finset (ℕ × ℕ) := (Finset.range v.1).image (fun k => (k, v.2))
  have hSr_sub : S_row ⊆ (eraseCellRaw μ v).cells := by
    intro c hc
    simp only [S_row, Finset.mem_image, Finset.mem_range] at hc
    rcases hc with ⟨l, hl, rfl⟩
    exact (YoungDiagram.mem_cells _).2 ((mem_eraseCellRaw hv).2
      ⟨fun h => by have := congrArg Prod.snd h; dsimp at this; omega,
       μ.up_left_mem (le_refl _) (by omega) hv.1⟩)
  have hSc_sub : S_col ⊆ (eraseCellRaw μ v).cells := by
    intro c hc
    simp only [S_col, Finset.mem_image, Finset.mem_range] at hc
    rcases hc with ⟨k, hk, rfl⟩
    exact (YoungDiagram.mem_cells _).2 ((mem_eraseCellRaw hv).2
      ⟨fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
       μ.up_left_mem (by omega) (le_refl _) hv.1⟩)
  have hdisj : Disjoint S_col S_row := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [S_col, S_row, Finset.mem_image, Finset.mem_range] at hc1 hc2
    rcases hc1 with ⟨k, hk, rfl⟩
    rcases hc2 with ⟨l, hl, heq⟩
    have := congrArg Prod.fst heq; dsimp at this; omega
  have hrat : ∀ c ∈ (eraseCellRaw μ v).cells,
      (hookLen μ c : ℚ) =
        (hookLen (eraseCellRaw μ v) c : ℚ) *
          (if c ∈ S_col ∪ S_row then (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1) else 1) := by
    intro c hc
    have hc' := (YoungDiagram.mem_cells _).1 hc
    have hmem_union : c ∈ S_col ∪ S_row ↔ c.1 = v.1 ∨ c.2 = v.2 := by
      simp only [Finset.mem_union, S_col, S_row, Finset.mem_image, Finset.mem_range]
      have ⟨hcv, hcμ⟩ := (mem_eraseCellRaw hv).1 hc'
      constructor
      · rintro (⟨k, _, rfl⟩ | ⟨l, _, rfl⟩)
        · right; rfl
        · left; rfl
      · rintro (h1 | h2)
        · right
          have hr := rowLen_of_isRem hv
          have : c.2 < μ.rowLen v.1 := h1 ▸ μ.mem_iff_lt_rowLen.1 hcμ
          have hc2ne : c.2 ≠ v.2 := fun h => hcv (by ext <;> assumption)
          exact ⟨c.2, by omega, by ext <;> simp [h1]⟩
        · left
          have hco := colLen_of_isRem hv
          have : c.1 < μ.colLen v.2 := h2 ▸ μ.mem_iff_lt_colLen.1 hcμ
          have hc1ne : c.1 ≠ v.1 := fun h => hcv (by ext <;> assumption)
          exact ⟨c.1, by omega, by ext <;> simp [h2]⟩
    rw [hookLen_eraseCellRaw hv hc']
    by_cases hcond : c.1 = v.1 ∨ c.2 = v.2
    · rw [if_pos hcond, if_pos (hmem_union.2 hcond)]
      have hge2 : 2 ≤ hookLen μ c := by
        rcases hcond with h1 | h2
        · have ⟨hcv, hcμ⟩ := (mem_eraseCellRaw hv).1 hc'
          have hr := rowLen_of_isRem hv
          have : c.2 < μ.rowLen v.1 := h1 ▸ μ.mem_iff_lt_rowLen.1 hcμ
          have hc2ne : c.2 ≠ v.2 := fun h => hcv (by ext <;> assumption)
          have := hookLen_gt_one_of_lt_col hv (j := c.2) (by omega)
          rwa [show (v.1, c.2) = c by ext <;> simp [h1]] at this
        · have ⟨hcv, hcμ⟩ := (mem_eraseCellRaw hv).1 hc'
          have hco := colLen_of_isRem hv
          have : c.1 < μ.colLen v.2 := h2 ▸ μ.mem_iff_lt_colLen.1 hcμ
          have hc1ne : c.1 ≠ v.1 := fun h => hcv (by ext <;> assumption)
          have := hookLen_gt_one_of_lt_row hv (i := c.1) (by omega)
          rwa [show (c.1, v.2) = c by ext <;> simp [h2]] at this
      have hne : (hookLen μ c : ℚ) - 1 ≠ 0 := by
        have : (1 : ℚ) < (hookLen μ c : ℚ) := by exact_mod_cast (by omega : 1 < hookLen μ c)
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ hookLen μ c), Nat.cast_one]
      field_simp [hne]
    · rw [if_neg hcond, if_neg (fun h => hcond (hmem_union.1 h)), mul_one]
  calc ∏ c ∈ (eraseCellRaw μ v).cells, (hookLen μ c : ℚ)
      = ∏ c ∈ (eraseCellRaw μ v).cells,
          ((hookLen (eraseCellRaw μ v) c : ℚ) *
            (if c ∈ S_col ∪ S_row then (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1) else 1)) :=
        Finset.prod_congr rfl hrat
    _ = (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) *
        (∏ c ∈ (eraseCellRaw μ v).cells,
          if c ∈ S_col ∪ S_row then (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1) else 1) :=
        Finset.prod_mul_distrib
    _ = (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) *
        (∏ c ∈ S_col ∪ S_row, (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1)) := by
          congr 1
          rw [← Finset.prod_filter]
          congr 1
          ext c
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => Finset.union_subset hSc_sub hSr_sub h
    _ = (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) *
        ((∏ c ∈ S_col, (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1)) *
         (∏ c ∈ S_row, (hookLen μ c : ℚ) / ((hookLen μ c : ℚ) - 1))) := by
          rw [Finset.prod_union hdisj]
    _ = (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) *
        (∏ k ∈ Finset.range v.1, ((hookLen μ (k, v.2) : ℚ) / ((hookLen μ (k, v.2) : ℚ) - 1))) *
        (∏ l ∈ Finset.range v.2, ((hookLen μ (v.1, l) : ℚ) / ((hookLen μ (v.1, l) : ℚ) - 1))) := by
          rw [Finset.prod_image (fun a _ b _ h => congrArg Prod.fst h),
            Finset.prod_image (fun a _ b _ h => congrArg Prod.snd h), mul_assoc]

/-- The Hook-Length Formula for every `YoungDiagram`. -/
private theorem hook_length_formula (μ : YoungDiagram) :
    sytCount μ * (∏ c ∈ μ.cells, hookLen μ c) = μ.card.factorial := by
  suffices hq : ∀ n : ℕ, ∀ μ : YoungDiagram, μ.card = n →
      (sytCount μ : ℚ) = (μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ)) by
    have h := hq μ.card μ rfl
    have hprod_pos : (0 : ℚ) < ∏ c ∈ μ.cells, (hookLen μ c : ℚ) := by
      apply Finset.prod_pos
      intro c hc
      have := hookLen_pos ((YoungDiagram.mem_cells _).1 hc)
      exact_mod_cast (by omega : 0 < hookLen μ c)
    have hmul : (sytCount μ : ℚ) * (∏ c ∈ μ.cells, (hookLen μ c : ℚ)) = (μ.card.factorial : ℚ) := by
      rw [h, div_mul_cancel₀ _ (ne_of_gt hprod_pos)]
    exact_mod_cast hmul
  intro n
  induction n with
  | zero =>
    intro μ hμ
    have hbot : μ = ⊥ := eq_bot_iff_card_zero.2 hμ
    subst hbot
    simp [sytCount_bot, YoungDiagram.card]
  | succ n ih =>
    intro μ hμ
    have hne : μ ≠ ⊥ := fun h0 => by rw [h0, eq_bot_iff_card_zero.1 rfl] at hμ; omega
    have hprod_ne : (∏ c ∈ μ.cells, (hookLen μ c : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.2
      intro c hc
      have := hookLen_pos ((YoungDiagram.mem_cells _).1 hc)
      exact_mod_cast (by omega : hookLen μ c ≠ 0)
    rw [sytCount_branching hne, Nat.cast_sum]
    have hterm : ∀ v ∈ remCorners μ,
        (sytCount (eraseCellRaw μ v) : ℚ) =
          ((μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ))) *
            ((∑ c ∈ μ.cells, hookProb μ c v) / (μ.card : ℚ)) := by
      intro v hv
      have hvrem := mem_remCorners.1 hv
      have hcard' : (eraseCellRaw μ v).card = n := by
        have := card_eraseCellRaw hvrem; omega
      rw [ih (eraseCellRaw μ v) hcard', sum_cells_hookProb μ hvrem, hookProd_eraseCellRaw hvrem]
      have hfac : (μ.card.factorial : ℚ) = (μ.card : ℚ) * ((eraseCellRaw μ v).card.factorial : ℚ) := by
        rw [hμ, hcard', Nat.factorial_succ]
        push_cast; ring
      have hμ_ne : (μ.card : ℚ) ≠ 0 := by rw [hμ]; positivity
      have hprod'_ne : (∏ c ∈ (eraseCellRaw μ v).cells, (hookLen (eraseCellRaw μ v) c : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro c hc
        have := hookLen_pos ((YoungDiagram.mem_cells _).1 hc)
        exact_mod_cast (by omega : hookLen (eraseCellRaw μ v) c ≠ 0)
      have h1_ne : (∏ k ∈ Finset.range v.1,
          ((hookLen μ (k, v.2) : ℚ) / ((hookLen μ (k, v.2) : ℚ) - 1))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro k hk
        rw [Finset.mem_range] at hk
        have hge := hookLen_gt_one_of_lt_row hvrem hk
        have hq : (1 : ℚ) < (hookLen μ (k, v.2) : ℚ) := by
          exact_mod_cast (by omega : 1 < hookLen μ (k, v.2))
        exact div_ne_zero (by linarith) (by linarith)
      have h2_ne : (∏ l ∈ Finset.range v.2,
          ((hookLen μ (v.1, l) : ℚ) / ((hookLen μ (v.1, l) : ℚ) - 1))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro l hl
        rw [Finset.mem_range] at hl
        have hge := hookLen_gt_one_of_lt_col hvrem hl
        have hq : (1 : ℚ) < (hookLen μ (v.1, l) : ℚ) := by
          exact_mod_cast (by omega : 1 < hookLen μ (v.1, l))
        exact div_ne_zero (by linarith) (by linarith)
      rw [hfac]
      field_simp [hμ_ne, hprod'_ne, h1_ne, h2_ne]
    calc ∑ v ∈ remCorners μ, (sytCount (eraseCellRaw μ v) : ℚ)
        = ∑ v ∈ remCorners μ,
            ((μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ))) *
              ((∑ c ∈ μ.cells, hookProb μ c v) / (μ.card : ℚ)) :=
          Finset.sum_congr rfl hterm
      _ = ((μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ))) *
            ((∑ v ∈ remCorners μ, ∑ c ∈ μ.cells, hookProb μ c v) / (μ.card : ℚ)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = ((μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ))) *
            ((∑ c ∈ μ.cells, ∑ v ∈ remCorners μ, hookProb μ c v) / (μ.card : ℚ)) := by
          rw [Finset.sum_comm]
      _ = ((μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ))) *
            ((∑ _c ∈ μ.cells, (1 : ℚ)) / (μ.card : ℚ)) := by
          congr 2
          refine Finset.sum_congr rfl fun c hc =>
            sum_remCorners_hookProb μ (hookLen μ c) c ((YoungDiagram.mem_cells _).1 hc) rfl
      _ = (μ.card.factorial : ℚ) / (∏ c ∈ μ.cells, (hookLen μ c : ℚ)) := by
          have hμ_ne : (μ.card : ℚ) ≠ 0 := by rw [hμ]; positivity
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          change _ * ((μ.card : ℚ) / (μ.card : ℚ)) = _
          rw [div_self hμ_ne, mul_one]

/-! ### Section 4: Corner polynomial balance, content-weighted branching, and main identity -/

private noncomputable def cellPoly (c : ℕ × ℕ) : Polynomial ℤ :=
  Polynomial.X + Polynomial.C ((c.2 : ℤ) - c.1)

private noncomputable def contentProd (μ : YoungDiagram) : Polynomial ℤ :=
  ∏ c ∈ μ.cells, cellPoly c

private theorem contentProd_addCellRaw {μ : YoungDiagram} {u : ℕ × ℕ} (hu : isAdd μ u) :
    contentProd (addCellRaw μ u) = contentProd μ * cellPoly u := by
  unfold contentProd
  have hcells : (addCellRaw μ u).cells = insert u μ.cells := by
    simp [addCellRaw, dif_pos hu, addCell]
  have hunot : u ∉ μ.cells := fun h => hu.1 ((YoungDiagram.mem_cells _).1 h)
  rw [hcells, Finset.prod_insert hunot, mul_comm]

private theorem corner_balance_step {μ : YoungDiagram} {u : ℕ × ℕ} (hu : isAdd μ u) :
    (∑ c ∈ addCorners (addCellRaw μ u), cellPoly c -
      ∑ c ∈ remCorners (addCellRaw μ u), cellPoly c) =
    (∑ c ∈ addCorners μ, cellPoly c - ∑ c ∈ remCorners μ, cellPoly c) := by
  set μ' := addCellRaw μ u
  have hmem_μ' : ∀ x, x ∈ μ' ↔ x = u ∨ x ∈ μ := fun x => mem_addCellRaw hu
  -- Define a finite ambient box containing all four corner sets
  let box : Finset (ℕ × ℕ) :=
    Finset.range (μ'.colLen 0 + 1) ×ˢ Finset.range (μ'.rowLen 0 + 1)
  have hsub_add' : addCorners μ' ⊆ box := Finset.filter_subset _ _
  have hsub_add : addCorners μ ⊆ box := by
    intro c hc
    have h1 := Finset.filter_subset _ _ hc
    simp only [box, Finset.mem_product, Finset.mem_range] at h1 ⊢
    have hle : μ ≤ μ' := fun x hx => (hmem_μ' x).2 (Or.inr hx)
    have hc0 : μ.colLen 0 ≤ μ'.colLen 0 := by
      by_contra hlt; push Not at hlt
      have : (μ'.colLen 0, 0) ∈ μ := μ.mem_iff_lt_colLen.2 hlt
      have : (μ'.colLen 0, 0) ∈ μ' := hle this
      exact absurd (μ'.mem_iff_lt_colLen.1 this) (lt_irrefl _)
    have hr0 : μ.rowLen 0 ≤ μ'.rowLen 0 := by
      by_contra hlt; push Not at hlt
      have : (0, μ'.rowLen 0) ∈ μ := μ.mem_iff_lt_rowLen.2 hlt
      have : (0, μ'.rowLen 0) ∈ μ' := hle this
      exact absurd (μ'.mem_iff_lt_rowLen.1 this) (lt_irrefl _)
    omega
  have hsub_rem' : remCorners μ' ⊆ box := by
    intro c hc
    have hcm := (mem_remCorners.1 hc).1
    simp only [box, Finset.mem_product, Finset.mem_range]
    have h1 : c.1 < μ'.colLen 0 := μ'.mem_iff_lt_colLen.1 (μ'.up_left_mem (le_refl _) (Nat.zero_le _) hcm)
    have h2 : c.2 < μ'.rowLen 0 := μ'.mem_iff_lt_rowLen.1 (μ'.up_left_mem (Nat.zero_le _) (le_refl _) hcm)
    omega
  have hsub_rem : remCorners μ ⊆ box := by
    intro c hc
    have hcm := (mem_remCorners.1 hc).1
    have hcm' : c ∈ μ' := (hmem_μ' c).2 (Or.inr hcm)
    simp only [box, Finset.mem_product, Finset.mem_range]
    have h1 : c.1 < μ'.colLen 0 := μ'.mem_iff_lt_colLen.1 (μ'.up_left_mem (le_refl _) (Nat.zero_le _) hcm')
    have h2 : c.2 < μ'.rowLen 0 := μ'.mem_iff_lt_rowLen.1 (μ'.up_left_mem (Nat.zero_le _) (le_refl _) hcm')
    omega
  -- Rewrite the difference as a single sum over `box`
  let Δ : ℕ × ℕ → Polynomial ℤ := fun c =>
    (if c ∈ addCorners μ' then cellPoly c else 0) -
    (if c ∈ remCorners μ' then cellPoly c else 0) -
    ((if c ∈ addCorners μ then cellPoly c else 0) -
     (if c ∈ remCorners μ then cellPoly c else 0))
  suffices hΔ : ∑ c ∈ box, Δ c = 0 by
    have h1 : ∑ c ∈ box, (if c ∈ addCorners μ' then cellPoly c else 0) =
        ∑ c ∈ addCorners μ', cellPoly c := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_add']
    have h2 : ∑ c ∈ box, (if c ∈ remCorners μ' then cellPoly c else 0) =
        ∑ c ∈ remCorners μ', cellPoly c := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_rem']
    have h3 : ∑ c ∈ box, (if c ∈ addCorners μ then cellPoly c else 0) =
        ∑ c ∈ addCorners μ, cellPoly c := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_add]
    have h4 : ∑ c ∈ box, (if c ∈ remCorners μ then cellPoly c else 0) =
        ∑ c ∈ remCorners μ, cellPoly c := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_rem]
    simp only [Δ, Finset.sum_sub_distrib, h1, h2, h3, h4] at hΔ
    exact sub_eq_zero.1 hΔ
  -- Identify the at most 5 cells where `Δ` can be nonzero
  let S : Finset (ℕ × ℕ) :=
    {u, (u.1, u.2 + 1), (u.1 + 1, u.2)} ∪
      (if 0 < u.1 then {(u.1 - 1, u.2)} else ∅) ∪
      (if 0 < u.2 then {(u.1, u.2 - 1)} else ∅)
  have hS_sub : S ⊆ box := by
    have hu_in : u ∈ μ' := (hmem_μ' u).2 (Or.inl rfl)
    have hu1 : u.1 < μ'.colLen 0 := μ'.mem_iff_lt_colLen.1 (μ'.up_left_mem (le_refl _) (Nat.zero_le _) hu_in)
    have hu2 : u.2 < μ'.rowLen 0 := μ'.mem_iff_lt_rowLen.1 (μ'.up_left_mem (Nat.zero_le _) (le_refl _) hu_in)
    intro c hc
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, box,
      Finset.mem_product, Finset.mem_range] at hc ⊢
    rcases hc with ((rfl | rfl | rfl) | h4) | h5
    · omega
    · omega
    · omega
    · split_ifs at h4 with hpos
      · rw [Finset.mem_singleton] at h4; subst h4; dsimp; omega
      · exact absurd h4 (Finset.notMem_empty _)
    · split_ifs at h5 with hpos
      · rw [Finset.mem_singleton] at h5; subst h5; dsimp; omega
      · exact absurd h5 (Finset.notMem_empty _)
  have hzero : ∀ c ∈ box, c ∉ S → Δ c = 0 := by
    intro c _ hcS
    have hcu : c ≠ u := fun h => hcS (by simp [S, h])
    have hcR : c ≠ (u.1, u.2 + 1) := fun h => hcS (by simp [S, h])
    have hcD : c ≠ (u.1 + 1, u.2) := fun h => hcS (by simp [S, h])
    have hcU : 0 < u.1 → c ≠ (u.1 - 1, u.2) := fun hpos h => hcS (by simp [S, hpos, h])
    have hcL : 0 < u.2 → c ≠ (u.1, u.2 - 1) := fun hpos h => hcS (by simp [S, hpos, h])
    have hadd_iff : c ∈ addCorners μ' ↔ c ∈ addCorners μ := by
      simp only [mem_addCorners, isAdd, hmem_μ']
      have h1 : (c.1 - 1, c.2) ≠ u := fun h => by
        rcases Nat.eq_zero_or_pos c.1 with h0 | hpos
        · have : u.1 = 0 := by have := congrArg Prod.fst h; dsimp at this; omega
          have : u.2 = c.2 := (congrArg Prod.snd h).symm
          exact hcu (by ext <;> omega)
        · exact hcD (by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> dsimp at * <;> omega)
      have h2 : (c.1, c.2 - 1) ≠ u := fun h => by
        rcases Nat.eq_zero_or_pos c.2 with h0 | hpos
        · have : u.2 = 0 := by have := congrArg Prod.snd h; dsimp at this; omega
          have : u.1 = c.1 := (congrArg Prod.fst h).symm
          exact hcu (by ext <;> omega)
        · exact hcR (by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> dsimp at * <;> omega)
      simp [hcu, h1, h2]
    have hrem_iff : c ∈ remCorners μ' ↔ c ∈ remCorners μ := by
      simp only [mem_remCorners, isRem, hmem_μ']
      have h1 : (c.1 + 1, c.2) ≠ u := fun h => by
        have hpos : 0 < u.1 := by have := congrArg Prod.fst h; dsimp at this; omega
        exact hcU hpos (by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> dsimp at * <;> omega)
      have h2 : (c.1, c.2 + 1) ≠ u := fun h => by
        have hpos : 0 < u.2 := by have := congrArg Prod.snd h; dsimp at this; omega
        exact hcL hpos (by ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> dsimp at * <;> omega)
      simp [hcu, h1, h2]
    simp only [Δ, hadd_iff, hrem_iff, sub_self]
  rw [← Finset.sum_subset hS_sub hzero]
  -- Evaluate `Δ` on each of the pieces of `S`
  have hΔ_u : Δ u = -2 * cellPoly u := by
    have h1 : u ∉ addCorners μ' := fun h => (mem_addCorners.1 h).1 ((hmem_μ' u).2 (Or.inl rfl))
    have h2 : u ∈ remCorners μ' := mem_remCorners.2 (isRem_addCellRaw hu)
    have h3 : u ∈ addCorners μ := mem_addCorners.2 hu
    have h4 : u ∉ remCorners μ := fun h => hu.1 (mem_remCorners.1 h).1
    simp only [Δ, h1, h2, h3, h4, ↓reduceIte]
    ring
  have hpair_right :
      Δ (u.1, u.2 + 1) + (if 0 < u.1 then Δ (u.1 - 1, u.2) else 0) =
        Polynomial.X + Polynomial.C ((u.2 : ℤ) - u.1 + 1) := by
    have hR_not_μ : (u.1, u.2 + 1) ∉ μ := fun h => hu.1 (μ.up_left_mem (le_refl _) (by omega) h)
    have hR_not_μ' : (u.1, u.2 + 1) ∉ μ' := fun h => by
      rcases (hmem_μ' _).1 h with heq | hm
      · have := congrArg Prod.snd heq; dsimp at this; omega
      · exact hR_not_μ hm
    have hR_not_add : (u.1, u.2 + 1) ∉ addCorners μ := fun h => by
      rcases (mem_addCorners.1 h).2.2 with h0 | hm
      · dsimp at h0; omega
      · dsimp at hm; exact hu.1 hm
    have hR_not_rem : (u.1, u.2 + 1) ∉ remCorners μ := fun h => hR_not_μ (mem_remCorners.1 h).1
    have hR_not_rem' : (u.1, u.2 + 1) ∉ remCorners μ' := fun h => hR_not_μ' (mem_remCorners.1 h).1
    by_cases hpos : 0 < u.1
    · rw [if_pos hpos]
      have hU_in_μ : (u.1 - 1, u.2) ∈ μ := hu.2.1.resolve_left (by omega)
      have hU_in_μ' : (u.1 - 1, u.2) ∈ μ' := (hmem_μ' _).2 (Or.inr hU_in_μ)
      have hU_not_add : (u.1 - 1, u.2) ∉ addCorners μ := fun h => (mem_addCorners.1 h).1 hU_in_μ
      have hU_not_add' : (u.1 - 1, u.2) ∉ addCorners μ' := fun h => (mem_addCorners.1 h).1 hU_in_μ'
      have hU_not_rem' : (u.1 - 1, u.2) ∉ remCorners μ' := fun h => by
        have h1 := (mem_remCorners.1 h).2.1
        dsimp at h1
        rw [show u.1 - 1 + 1 = u.1 by omega] at h1
        exact h1 ((hmem_μ' u).2 (Or.inl rfl))
      by_cases hUR : (u.1 - 1, u.2 + 1) ∈ μ
      · have hR_add' : (u.1, u.2 + 1) ∈ addCorners μ' := by
          rw [mem_addCorners]
          refine ⟨hR_not_μ', Or.inr ((hmem_μ' _).2 (Or.inr hUR)),
            Or.inr ((hmem_μ' u).2 (Or.inl rfl))⟩
        have hU_not_rem : (u.1 - 1, u.2) ∉ remCorners μ := fun h =>
          (mem_remCorners.1 h).2.2 hUR
        simp only [Δ, hR_add', hR_not_rem', hR_not_add, hR_not_rem, hU_not_add', hU_not_rem',
          hU_not_add, hU_not_rem, ↓reduceIte, sub_zero, add_zero]
        unfold cellPoly; dsimp
        congr 1; congr 1; ring
      · have hR_not_add' : (u.1, u.2 + 1) ∉ addCorners μ' := fun h => by
          rcases (mem_addCorners.1 h).2.1 with h0 | hm
          · dsimp at h0; omega
          · rcases (hmem_μ' _).1 hm with heq | hm'
            · have := congrArg Prod.fst heq; dsimp at this; omega
            · exact hUR hm'
        have hU_rem : (u.1 - 1, u.2) ∈ remCorners μ := by
          rw [mem_remCorners]
          refine ⟨hU_in_μ, ?_, hUR⟩
          dsimp; rw [show u.1 - 1 + 1 = u.1 by omega]; exact hu.1
        simp only [Δ, hR_not_add', hR_not_rem', hR_not_add, hR_not_rem, hU_not_add', hU_not_rem',
          hU_not_add, hU_rem, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add, zero_add]
        unfold cellPoly; dsimp
        rw [Nat.cast_sub (by omega : 1 ≤ u.1), Nat.cast_one]
        have h1 : Polynomial.C ((u.2 : ℤ) - ((u.1 : ℤ) - 1)) =
            Polynomial.C ((u.2 : ℤ) - (u.1 : ℤ) + 1) := by congr 1; ring
        rw [h1]
    · rw [if_neg hpos, add_zero]
      have hu10 : u.1 = 0 := by omega
      have hR_add' : (u.1, u.2 + 1) ∈ addCorners μ' := by
        rw [mem_addCorners]
        exact ⟨hR_not_μ', Or.inl hu10, Or.inr ((hmem_μ' u).2 (Or.inl rfl))⟩
      simp only [Δ, hR_add', hR_not_rem', hR_not_add, hR_not_rem, ↓reduceIte, sub_zero]
      unfold cellPoly; dsimp
      congr 1; congr 1; ring
  have hpair_down :
      Δ (u.1 + 1, u.2) + (if 0 < u.2 then Δ (u.1, u.2 - 1) else 0) =
        Polynomial.X + Polynomial.C ((u.2 : ℤ) - u.1 - 1) := by
    have hD_not_μ : (u.1 + 1, u.2) ∉ μ := fun h => hu.1 (μ.up_left_mem (by omega) (le_refl _) h)
    have hD_not_μ' : (u.1 + 1, u.2) ∉ μ' := fun h => by
      rcases (hmem_μ' _).1 h with heq | hm
      · have := congrArg Prod.fst heq; dsimp at this; omega
      · exact hD_not_μ hm
    have hD_not_add : (u.1 + 1, u.2) ∉ addCorners μ := fun h => by
      rcases (mem_addCorners.1 h).2.1 with h0 | hm
      · dsimp at h0; omega
      · dsimp at hm; exact hu.1 hm
    have hD_not_rem : (u.1 + 1, u.2) ∉ remCorners μ := fun h => hD_not_μ (mem_remCorners.1 h).1
    have hD_not_rem' : (u.1 + 1, u.2) ∉ remCorners μ' := fun h => hD_not_μ' (mem_remCorners.1 h).1
    by_cases hpos : 0 < u.2
    · rw [if_pos hpos]
      have hL_in_μ : (u.1, u.2 - 1) ∈ μ := hu.2.2.resolve_left (by omega)
      have hL_in_μ' : (u.1, u.2 - 1) ∈ μ' := (hmem_μ' _).2 (Or.inr hL_in_μ)
      have hL_not_add : (u.1, u.2 - 1) ∉ addCorners μ := fun h => (mem_addCorners.1 h).1 hL_in_μ
      have hL_not_add' : (u.1, u.2 - 1) ∉ addCorners μ' := fun h => (mem_addCorners.1 h).1 hL_in_μ'
      have hL_not_rem' : (u.1, u.2 - 1) ∉ remCorners μ' := fun h => by
        have h1 := (mem_remCorners.1 h).2.2
        dsimp at h1
        rw [show u.2 - 1 + 1 = u.2 by omega] at h1
        exact h1 ((hmem_μ' u).2 (Or.inl rfl))
      by_cases hDL : (u.1 + 1, u.2 - 1) ∈ μ
      · have hD_add' : (u.1 + 1, u.2) ∈ addCorners μ' := by
          rw [mem_addCorners]
          refine ⟨hD_not_μ', Or.inr ((hmem_μ' u).2 (Or.inl rfl)),
            Or.inr ((hmem_μ' _).2 (Or.inr hDL))⟩
        have hL_not_rem : (u.1, u.2 - 1) ∉ remCorners μ := fun h =>
          (mem_remCorners.1 h).2.1 hDL
        simp only [Δ, hD_add', hD_not_rem', hD_not_add, hD_not_rem, hL_not_add', hL_not_rem',
          hL_not_add, hL_not_rem, ↓reduceIte, sub_zero, add_zero]
        unfold cellPoly; dsimp
        congr 1; congr 1; ring
      · have hD_not_add' : (u.1 + 1, u.2) ∉ addCorners μ' := fun h => by
          rcases (mem_addCorners.1 h).2.2 with h0 | hm
          · dsimp at h0; omega
          · rcases (hmem_μ' _).1 hm with heq | hm'
            · have := congrArg Prod.snd heq; dsimp at this; omega
            · exact hDL hm'
        have hL_rem : (u.1, u.2 - 1) ∈ remCorners μ := by
          rw [mem_remCorners]
          refine ⟨hL_in_μ, hDL, ?_⟩
          dsimp; rw [show u.2 - 1 + 1 = u.2 by omega]; exact hu.1
        simp only [Δ, hD_not_add', hD_not_rem', hD_not_add, hD_not_rem, hL_not_add', hL_not_rem',
          hL_not_add, hL_rem, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add, zero_add]
        unfold cellPoly; dsimp
        rw [Nat.cast_sub (by omega : 1 ≤ u.2), Nat.cast_one]
        congr 1; congr 1; ring
    · rw [if_neg hpos, add_zero]
      have hu20 : u.2 = 0 := by omega
      have hD_add' : (u.1 + 1, u.2) ∈ addCorners μ' := by
        rw [mem_addCorners]
        exact ⟨hD_not_μ', Or.inr ((hmem_μ' u).2 (Or.inl rfl)), Or.inl hu20⟩
      simp only [Δ, hD_add', hD_not_rem', hD_not_add, hD_not_rem, ↓reduceIte, sub_zero]
      unfold cellPoly; dsimp
      congr 1; congr 1; ring
  have hsum_S : ∑ c ∈ S, Δ c =
      Δ u + (Δ (u.1, u.2 + 1) + (if 0 < u.1 then Δ (u.1 - 1, u.2) else 0)) +
        (Δ (u.1 + 1, u.2) + (if 0 < u.2 then Δ (u.1, u.2 - 1) else 0)) := by
    have hd1 : Disjoint ({u, (u.1, u.2 + 1), (u.1 + 1, u.2)} : Finset (ℕ × ℕ))
        (if 0 < u.1 then {(u.1 - 1, u.2)} else ∅) := by
      split_ifs with hpos
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Prod.fst h; dsimp at this; omega)
      · exact Finset.disjoint_empty_right _
    have hd2 : Disjoint (({u, (u.1, u.2 + 1), (u.1 + 1, u.2)} : Finset (ℕ × ℕ)) ∪
        (if 0 < u.1 then ({(u.1 - 1, u.2)} : Finset (ℕ × ℕ)) else ∅))
        (if 0 < u.2 then ({(u.1, u.2 - 1)} : Finset (ℕ × ℕ)) else ∅) := by
      by_cases hpos2 : 0 < u.2
      · rw [if_pos hpos2, Finset.disjoint_singleton_right]
        by_cases hpos1 : 0 < u.1
        · rw [if_pos hpos1]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
          · intro h; have := congrArg Prod.fst h; dsimp at this; omega
          · intro h; have := congrArg Prod.fst h; dsimp at this; omega
        · rw [if_neg hpos1]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            or_false, not_or]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
          · intro h; have := congrArg Prod.snd h; dsimp at this; omega
          · intro h; have := congrArg Prod.fst h; dsimp at this; omega
      · rw [if_neg hpos2]
        exact Finset.disjoint_empty_right _
    have h3 : ∑ c ∈ ({u, (u.1, u.2 + 1), (u.1 + 1, u.2)} : Finset (ℕ × ℕ)), Δ c =
        Δ u + Δ (u.1, u.2 + 1) + Δ (u.1 + 1, u.2) := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp only [Finset.mem_singleton]
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · intro h; have := congrArg Prod.snd h; dsimp at this; omega
        · intro h; have := congrArg Prod.fst h; dsimp at this; omega
    have h4 : ∑ c ∈ (if 0 < u.1 then ({(u.1 - 1, u.2)} : Finset (ℕ × ℕ)) else ∅), Δ c =
        if 0 < u.1 then Δ (u.1 - 1, u.2) else 0 := by
      split_ifs <;> simp
    have h5 : ∑ c ∈ (if 0 < u.2 then ({(u.1, u.2 - 1)} : Finset (ℕ × ℕ)) else ∅), Δ c =
        if 0 < u.2 then Δ (u.1, u.2 - 1) else 0 := by
      split_ifs <;> simp
    rw [Finset.sum_union hd2, Finset.sum_union hd1, h3, h4, h5]
    ring
  rw [hsum_S, hΔ_u, hpair_right, hpair_down]
  unfold cellPoly
  have hc1 : Polynomial.C ((u.2 : ℤ) - u.1 + 1) = Polynomial.C ((u.2 : ℤ) - u.1) + 1 := by
    rw [map_add, map_one]
  have hc2 : Polynomial.C ((u.2 : ℤ) - u.1 - 1) = Polynomial.C ((u.2 : ℤ) - u.1) - 1 := by
    rw [map_sub, map_one]
  rw [hc1, hc2]
  ring

/-- Corner polynomial balance: `∑_{u ∈ Add μ} (X + c(u)) - ∑_{v ∈ Rem μ} (X + c(v)) = X`. -/
private theorem addCorners_sub_remCorners_poly (μ : YoungDiagram) :
    ∑ c ∈ addCorners μ, cellPoly c - ∑ c ∈ remCorners μ, cellPoly c = Polynomial.X := by
  suffices h : ∀ n : ℕ, ∀ μ : YoungDiagram, μ.card = n →
      ∑ c ∈ addCorners μ, cellPoly c - ∑ c ∈ remCorners μ, cellPoly c = Polynomial.X from
    h μ.card μ rfl
  intro n
  induction n with
  | zero =>
    intro μ hμ
    have hbot : μ = ⊥ := eq_bot_iff_card_zero.2 hμ
    subst hbot
    have hadd : addCorners ⊥ = {(0, 0)} := by
      ext c
      simp only [mem_addCorners, isAdd, Finset.mem_singleton, YoungDiagram.notMem_bot,
        not_false_eq_true, true_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩; ext <;> assumption
      · rintro rfl; exact ⟨rfl, rfl⟩
    have hrem : remCorners ⊥ = ∅ := by
      ext c; simp [mem_remCorners, isRem]
    rw [hadd, hrem, Finset.sum_singleton, Finset.sum_empty, sub_zero]
    simp [cellPoly]
  | succ n ih =>
    intro μ hμ
    have hne : μ ≠ ⊥ := fun h0 => by rw [h0, eq_bot_iff_card_zero.1 rfl] at hμ; omega
    obtain ⟨v, hv⟩ := remCorners_nonempty hne
    have hvrem := mem_remCorners.1 hv
    set μ0 := eraseCellRaw μ v
    have hcard0 : μ0.card = n := by dsimp only [μ0]; have := card_eraseCellRaw hvrem; omega
    have hu : isAdd μ0 v := isAdd_eraseCellRaw hvrem
    have hrec : addCellRaw μ0 v = μ := addCellRaw_eraseCellRaw hvrem
    rw [← hrec, corner_balance_step hu]
    exact ih μ0 hcard0

private theorem corner_commute_iff {μ : YoungDiagram} {u v : ℕ × ℕ} (huv : u ≠ v) :
    (u ∈ addCorners μ ∧ v ∈ remCorners (addCellRaw μ u)) ↔
    (v ∈ remCorners μ ∧ u ∈ addCorners (eraseCellRaw μ v)) := by
  simp only [mem_addCorners, mem_remCorners]
  constructor
  · rintro ⟨hu, hv⟩
    have hv_in : v ∈ μ := by
      rcases (mem_addCellRaw hu).1 hv.1 with h | h
      · exact absurd h.symm huv
      · exact h
    have hv_rem : isRem μ v := by
      refine ⟨hv_in, fun h => hv.2.1 ((mem_addCellRaw hu).2 (Or.inr h)),
        fun h => hv.2.2 ((mem_addCellRaw hu).2 (Or.inr h))⟩
    refine ⟨hv_rem, ?_, ?_, ?_⟩
    · intro h; exact hu.1 ((mem_eraseCellRaw hv_rem).1 h).2
    · rcases hu.2.1 with h0 | hm
      · left; exact h0
      · right
        rw [mem_eraseCellRaw hv_rem]
        refine ⟨fun heq => hv.2.1 ?_, hm⟩
        have : (v.1 + 1, v.2) = u := by
          ext
          · have := congrArg Prod.fst heq; dsimp at this
            have hu1 : 0 < u.1 := by
              by_contra h0; push Not at h0
              have hu0 : u.1 = 0 := by omega
              have : v = u := by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at * <;> omega
              exact huv this.symm
            omega
          · exact (congrArg Prod.snd heq).symm
        rw [this]; exact (mem_addCellRaw hu).2 (Or.inl rfl)
    · rcases hu.2.2 with h0 | hm
      · left; exact h0
      · right
        rw [mem_eraseCellRaw hv_rem]
        refine ⟨fun heq => hv.2.2 ?_, hm⟩
        have : (v.1, v.2 + 1) = u := by
          ext
          · exact (congrArg Prod.fst heq).symm
          · have := congrArg Prod.snd heq; dsimp at this
            have hu2 : 0 < u.2 := by
              by_contra h0; push Not at h0
              have hu0 : u.2 = 0 := by omega
              have : v = u := by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at * <;> omega
              exact huv this.symm
            omega
        rw [this]; exact (mem_addCellRaw hu).2 (Or.inl rfl)
  · rintro ⟨hv, hu⟩
    have hu_not_μ : u ∉ μ := fun hm => hu.1 ((mem_eraseCellRaw hv).2 ⟨huv, hm⟩)
    have hu_add : isAdd μ u :=
      ⟨hu_not_μ,
       hu.2.1.imp id (fun hm => ((mem_eraseCellRaw hv).1 hm).2),
       hu.2.2.imp id (fun hm => ((mem_eraseCellRaw hv).1 hm).2)⟩
    refine ⟨hu_add, (mem_addCellRaw hu_add).2 (Or.inr hv.1), ?_, ?_⟩
    · intro h
      rcases (mem_addCellRaw hu_add).1 h with heq | hm
      · rcases hu.2.1 with h0 | hm'
        · have := congrArg Prod.fst heq; dsimp at this; omega
        · have hveq : (u.1 - 1, u.2) = v := by
            ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at * <;> omega
          rw [hveq] at hm'
          exact ((mem_eraseCellRaw hv).1 hm').1 rfl
      · exact hv.2.1 hm
    · intro h
      rcases (mem_addCellRaw hu_add).1 h with heq | hm
      · rcases hu.2.2 with h0 | hm'
        · have := congrArg Prod.snd heq; dsimp at this; omega
        · have hveq : (u.1, u.2 - 1) = v := by
            ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at * <;> omega
          rw [hveq] at hm'
          exact ((mem_eraseCellRaw hv).1 hm').1 rfl
      · exact hv.2.2 hm

private theorem erase_add_comm {μ : YoungDiagram} {u v : ℕ × ℕ} (huv : u ≠ v)
    (hu : isAdd μ u) (hv : isRem (addCellRaw μ u) v) :
    eraseCellRaw (addCellRaw μ u) v = addCellRaw (eraseCellRaw μ v) u := by
  have ⟨hv', hu'⟩ := (corner_commute_iff huv).1 ⟨mem_addCorners.2 hu, mem_remCorners.2 hv⟩
  have hv_rem := mem_remCorners.1 hv'
  have hu_add := mem_addCorners.1 hu'
  ext x
  simp only [YoungDiagram.mem_cells]
  rw [mem_eraseCellRaw hv, mem_addCellRaw hu, mem_addCellRaw hu_add, mem_eraseCellRaw hv_rem]
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · by_cases hxv : x = v
    · subst hxv; simp [huv.symm]
    · simp [hxu, hxv]

/-- Content-weighted branching identity:
`∑_{u ∈ Add μ} d(μ + u) (X + c(u)) = (|μ| + 1) X d(μ)` in `ℤ[X]`. -/
private theorem sum_addCorners_sytCount_mul_cellPoly (μ : YoungDiagram) :
    ∑ u ∈ addCorners μ, Polynomial.C (sytCount (addCellRaw μ u) : ℤ) * cellPoly u =
      Polynomial.C (((μ.card + 1 : ℕ) : ℤ) * (sytCount μ : ℤ)) * Polynomial.X := by
  suffices h : ∀ n : ℕ, ∀ μ : YoungDiagram, μ.card = n →
      ∑ u ∈ addCorners μ, Polynomial.C (sytCount (addCellRaw μ u) : ℤ) * cellPoly u =
        Polynomial.C (((μ.card + 1 : ℕ) : ℤ) * (sytCount μ : ℤ)) * Polynomial.X from
    h μ.card μ rfl
  intro n
  induction n with
  | zero =>
    intro μ hμ
    have hbot : μ = ⊥ := eq_bot_iff_card_zero.2 hμ
    subst hbot
    have hadd : addCorners ⊥ = {(0, 0)} := by
      ext c
      simp only [mem_addCorners, isAdd, Finset.mem_singleton, YoungDiagram.notMem_bot,
        not_false_eq_true, true_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩; ext <;> assumption
      · rintro rfl; exact ⟨rfl, rfl⟩
    have h00 : isAdd ⊥ (0, 0) := mem_addCorners.1 (by rw [hadd]; simp)
    have hcard1 : (addCellRaw ⊥ (0, 0)).card = 1 := by
      rw [card_addCellRaw h00]; simp [YoungDiagram.card]
    have hne1 : addCellRaw ⊥ (0, 0) ≠ ⊥ := fun h0 => by
      rw [h0, eq_bot_iff_card_zero.1 rfl] at hcard1; omega
    have hrem1 : remCorners (addCellRaw ⊥ (0, 0)) = {(0, 0)} := by
      ext c
      simp only [mem_remCorners, isRem, mem_addCellRaw h00, YoungDiagram.notMem_bot, or_false,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
          fun h => by have := congrArg Prod.snd h; dsimp at this; omega⟩
    have hsyt1 : sytCount (addCellRaw ⊥ (0, 0)) = 1 := by
      rw [sytCount_branching hne1, hrem1, Finset.sum_singleton, eraseCellRaw_addCellRaw h00,
        sytCount_bot]
    rw [hadd, Finset.sum_singleton, hsyt1, sytCount_bot]
    simp [cellPoly, YoungDiagram.card]
  | succ n ih =>
    intro μ hμ
    have hne : μ ≠ ⊥ := fun h0 => by rw [h0, eq_bot_iff_card_zero.1 rfl] at hμ; omega
    -- Expand `sytCount (addCellRaw μ u)` by the branching rule
    have hexpand :
        ∑ u ∈ addCorners μ, Polynomial.C (sytCount (addCellRaw μ u) : ℤ) * cellPoly u =
        (Polynomial.C (sytCount μ : ℤ) * ∑ u ∈ addCorners μ, cellPoly u) +
        ∑ u ∈ addCorners μ, ∑ v ∈ (remCorners (addCellRaw μ u)).erase u,
          Polynomial.C (sytCount (eraseCellRaw (addCellRaw μ u) v) : ℤ) * cellPoly u := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_add := mem_addCorners.1 hu
      have hne' : addCellRaw μ u ≠ ⊥ := fun h0 => by
        have := card_addCellRaw hu_add
        rw [h0, eq_bot_iff_card_zero.1 rfl] at this; omega
      have hu_rem : u ∈ remCorners (addCellRaw μ u) := mem_remCorners.2 (isRem_addCellRaw hu_add)
      rw [sytCount_branching hne', ← Finset.add_sum_erase _ _ hu_rem,
        eraseCellRaw_addCellRaw hu_add, Nat.cast_add, map_add, add_mul, Nat.cast_sum, map_sum,
        Finset.sum_mul]
    -- Swap the double sum via `corner_commute_iff`
    have hswap :
        ∑ u ∈ addCorners μ, ∑ v ∈ (remCorners (addCellRaw μ u)).erase u,
          Polynomial.C (sytCount (eraseCellRaw (addCellRaw μ u) v) : ℤ) * cellPoly u =
        ∑ v ∈ remCorners μ, ∑ u ∈ (addCorners (eraseCellRaw μ v)).erase v,
          Polynomial.C (sytCount (addCellRaw (eraseCellRaw μ v) u) : ℤ) * cellPoly u := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
        have huv : p.1 ≠ p.2 := hp.2.1.symm
        have ⟨hv, hu⟩ := (corner_commute_iff huv).1 ⟨hp.1, hp.2.2⟩
        exact ⟨hv, huv, hu⟩
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_erase] at hq ⊢
        have huv : q.2 ≠ q.1 := hq.2.1
        have ⟨hu, hv⟩ := (corner_commute_iff huv).2 ⟨hq.1, hq.2.2⟩
        exact ⟨hu, huv.symm, hv⟩
      · intro p _; rfl
      · intro q _; rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_erase] at hp
        rw [erase_add_comm hp.2.1.symm (mem_addCorners.1 hp.1) (mem_remCorners.1 hp.2.2)]
    -- Apply IH to each `eraseCellRaw μ v`
    have hinner :
        ∑ v ∈ remCorners μ, ∑ u ∈ (addCorners (eraseCellRaw μ v)).erase v,
          Polynomial.C (sytCount (addCellRaw (eraseCellRaw μ v) u) : ℤ) * cellPoly u =
        Polynomial.C ((μ.card : ℤ) * (sytCount μ : ℤ)) * Polynomial.X -
          Polynomial.C (sytCount μ : ℤ) * ∑ v ∈ remCorners μ, cellPoly v := by
      have hterm : ∀ v ∈ remCorners μ,
          ∑ u ∈ (addCorners (eraseCellRaw μ v)).erase v,
            Polynomial.C (sytCount (addCellRaw (eraseCellRaw μ v) u) : ℤ) * cellPoly u =
          Polynomial.C ((μ.card : ℤ) * (sytCount (eraseCellRaw μ v) : ℤ)) * Polynomial.X -
            Polynomial.C (sytCount μ : ℤ) * cellPoly v := by
        intro v hv
        have hv_rem := mem_remCorners.1 hv
        have hv_add : v ∈ addCorners (eraseCellRaw μ v) :=
          mem_addCorners.2 (isAdd_eraseCellRaw hv_rem)
        have hcard0 : (eraseCellRaw μ v).card = n := by
          have := card_eraseCellRaw hv_rem; omega
        have hih := ih (eraseCellRaw μ v) hcard0
        rw [← Finset.add_sum_erase _ _ hv_add, addCellRaw_eraseCellRaw hv_rem] at hih
        have hcard_eq : (eraseCellRaw μ v).card + 1 = μ.card := card_eraseCellRaw hv_rem
        rw [hcard_eq] at hih
        exact eq_sub_of_add_eq' hih
      calc ∑ v ∈ remCorners μ, ∑ u ∈ (addCorners (eraseCellRaw μ v)).erase v,
              Polynomial.C (sytCount (addCellRaw (eraseCellRaw μ v) u) : ℤ) * cellPoly u
          = ∑ v ∈ remCorners μ,
              (Polynomial.C ((μ.card : ℤ) * (sytCount (eraseCellRaw μ v) : ℤ)) * Polynomial.X -
                Polynomial.C (sytCount μ : ℤ) * cellPoly v) :=
            Finset.sum_congr rfl hterm
        _ = (∑ v ∈ remCorners μ,
              Polynomial.C ((μ.card : ℤ) * (sytCount (eraseCellRaw μ v) : ℤ)) * Polynomial.X) -
            (∑ v ∈ remCorners μ, Polynomial.C (sytCount μ : ℤ) * cellPoly v) :=
            Finset.sum_sub_distrib _ _
        _ = Polynomial.C ((μ.card : ℤ) * (sytCount μ : ℤ)) * Polynomial.X -
            Polynomial.C (sytCount μ : ℤ) * ∑ v ∈ remCorners μ, cellPoly v := by
            congr 1
            · rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← Nat.cast_sum,
                ← sytCount_branching hne]
            · rw [← Finset.mul_sum]
    rw [hexpand, hswap, hinner]
    have hbal := addCorners_sub_remCorners_poly μ
    calc Polynomial.C (sytCount μ : ℤ) * ∑ u ∈ addCorners μ, cellPoly u +
            (Polynomial.C ((μ.card : ℤ) * (sytCount μ : ℤ)) * Polynomial.X -
              Polynomial.C (sytCount μ : ℤ) * ∑ v ∈ remCorners μ, cellPoly v)
        = Polynomial.C (sytCount μ : ℤ) *
            (∑ u ∈ addCorners μ, cellPoly u - ∑ v ∈ remCorners μ, cellPoly v) +
            Polynomial.C ((μ.card : ℤ) * (sytCount μ : ℤ)) * Polynomial.X := by ring
      _ = Polynomial.C (sytCount μ : ℤ) * Polynomial.X +
            Polynomial.C ((μ.card : ℤ) * (sytCount μ : ℤ)) * Polynomial.X := by rw [hbal]
      _ = Polynomial.C (((μ.card + 1 : ℕ) : ℤ) * (sytCount μ : ℤ)) * Polynomial.X := by
          push_cast; simp only [map_mul, map_add, map_one]; ring

/-! ### Section 5: Bijection with `partitions r` and identification of `dim`, `hooks`, `contents` -/

private theorem mem_partsAux {f n m : ℕ} (hfn : n ≤ f) {t : List ℕ} :
    t ∈ partsAux f n m ↔
      t.SortedGE ∧ (∀ x ∈ t, 0 < x) ∧ (∀ x ∈ t, x ≤ m) ∧ t.sum = n := by
  induction f generalizing n m t with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [partsAux, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.sortedGE_iff_pairwise.2 List.Pairwise.nil, by simp, by simp, by simp⟩
    · rintro ⟨_, hpos, _, hsum⟩
      cases t with
      | nil => rfl
      | cons a tl =>
        have ha := hpos a (by simp)
        simp only [List.sum_cons] at hsum
        omega
  | succ f ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [partsAux, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨List.sortedGE_iff_pairwise.2 List.Pairwise.nil, by simp, by simp, by simp⟩
      · rintro ⟨_, hpos, _, hsum⟩
        cases t with
        | nil => rfl
        | cons a tl =>
          have ha := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          omega
    · simp only [partsAux, if_neg hn0, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨k, hk, t', ht', rfl⟩
        have hle : n - (k + 1) ≤ f := by omega
        have ⟨hsort, hpos, hbound, hsum⟩ := (ih hle).1 ht'
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact List.sortedGE_iff_pairwise.2
            (List.pairwise_cons.2 ⟨fun y hy => hbound y hy, List.sortedGE_iff_pairwise.1 hsort⟩)
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · omega
          · exact hpos x hx'
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · omega
          · exact le_trans (hbound x hx') (by omega)
        · simp only [List.sum_cons, hsum]; omega
      · rintro ⟨hsort, hpos, hbound, hsum⟩
        cases t with
        | nil => simp at hsum; omega
        | cons a tl =>
          have ha_pos : 0 < a := hpos a (by simp)
          have ha_le_m : a ≤ m := hbound a (by simp)
          simp only [List.sum_cons] at hsum
          have hsort' := List.pairwise_cons.1 (List.sortedGE_iff_pairwise.1 hsort)
          refine ⟨a - 1, by omega, tl, ?_, by congr 1; omega⟩
          rw [ih (by omega)]
          refine ⟨List.sortedGE_iff_pairwise.2 hsort'.2,
            fun x hx => hpos x (List.mem_cons_of_mem a hx),
            fun x hx => by have := hsort'.1 x hx; omega, by omega⟩

private theorem nodup_partsAux (f n m : ℕ) : (partsAux f n m).Nodup := by
  induction f generalizing n m with
  | zero =>
    unfold partsAux
    split_ifs <;> simp
  | succ f ih =>
    unfold partsAux
    split_ifs with hn0
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => (ih (n - (k + 1)) (k + 1)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine List.Pairwise.imp (fun {k₁ k₂} hne => ?_) (List.nodup_range (n := min m n))
      intro t ht1 ht2
      simp only [List.mem_map] at ht1 ht2
      rcases ht1 with ⟨t₁, _, rfl⟩
      rcases ht2 with ⟨t₂, _, heq⟩
      have := (List.cons.inj heq).1
      omega

private theorem mem_partitions {r : ℕ} {t : List ℕ} :
    t ∈ partitions r ↔ t.SortedGE ∧ (∀ x ∈ t, 0 < x) ∧ t.sum = r := by
  unfold partitions
  rw [mem_partsAux (le_refl r)]
  constructor
  · rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, fun x hx => ?_, h4⟩
    have := List.le_sum_of_mem hx
    omega

private theorem nodup_partitions (r : ℕ) : (partitions r).Nodup :=
  nodup_partsAux r r r

private instance decEqYoungDiagram : DecidableEq YoungDiagram :=
  fun a b => decidable_of_iff (a.cells = b.cells)
    ⟨fun h => YoungDiagram.ext h, fun h => congrArg YoungDiagram.cells h⟩

private def ofPart (t : List ℕ) : YoungDiagram :=
  if h : t.SortedGE then YoungDiagram.ofRowLens t h else ⊥

private def youngDiagrams (r : ℕ) : Finset YoungDiagram :=
  ((partitions r).map ofPart).toFinset

private theorem sum_range_getD_eq_sum (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, List.sum_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
    ring

private theorem card_eq_sum_rowLens (μ : YoungDiagram) : μ.card = μ.rowLens.sum := by
  have hdisj : μ.cells = (Finset.range μ.rowLens.length).biUnion (fun i => μ.row i) := by
    ext c
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff, YoungDiagram.length_rowLens]
    constructor
    · intro hc
      exact ⟨c.1, μ.mem_iff_lt_colLen.1 (μ.up_left_mem (le_refl _) (Nat.zero_le _) hc), hc, rfl⟩
    · rintro ⟨i, _, hc, _⟩; exact hc
  rw [YoungDiagram.card, hdisj, Finset.card_biUnion]
  · calc ∑ i ∈ Finset.range μ.rowLens.length, (μ.row i).card
        = ∑ i ∈ Finset.range μ.rowLens.length, μ.rowLens.getD i 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [← μ.rowLen_eq_card, List.getD_eq_getElem _ _ hi, YoungDiagram.get_rowLens]
      _ = μ.rowLens.sum := sum_range_getD_eq_sum μ.rowLens
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hij ((YoungDiagram.mem_row_iff.1 hc1).2.symm.trans (YoungDiagram.mem_row_iff.1 hc2).2)

private theorem mem_youngDiagrams {r : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagrams r ↔ μ.card = r := by
  simp only [youngDiagrams, List.mem_toFinset, List.mem_map, mem_partitions]
  constructor
  · rintro ⟨t, ⟨hsort, hpos, hsum⟩, rfl⟩
    simp only [ofPart, dif_pos hsort]
    rw [card_eq_sum_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos, hsum]
  · intro hcard
    refine ⟨μ.rowLens, ⟨μ.rowLens_sorted, fun x hx => μ.pos_of_mem_rowLens x hx,
      (card_eq_sum_rowLens μ).symm.trans hcard⟩, ?_⟩
    simp only [ofPart, dif_pos μ.rowLens_sorted, YoungDiagram.ofRowLens_to_rowLens_eq_self]

private theorem countP_rowLens_eq_colLen (μ : YoungDiagram) (j : ℕ) :
    μ.rowLens.countP (fun x => decide (j < x)) = μ.colLen j := by
  have hlen : μ.rowLens.length = μ.colLen 0 := μ.length_rowLens
  have hcount : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.countP p = ((Finset.range l.length).filter (fun i => p (l.getD i 0) = true)).card := by
    intro l p
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.countP_cons, List.length_cons, ih]
      have hsplit : Finset.range (tl.length + 1) =
          insert 0 ((Finset.range tl.length).image Nat.succ) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        rcases k with _ | k
        · simp
        · simp only [Nat.add_lt_add_iff_right, Nat.succ_ne_zero, false_or, Nat.succ_eq_add_one]
          constructor
          · intro h; exact ⟨k, h, rfl⟩
          · rintro ⟨m, hm, hm'⟩; omega
      rw [hsplit, Finset.filter_insert]
      have hget0 : (a :: tl).getD 0 0 = a := rfl
      rw [hget0]
      have himg : ((Finset.range tl.length).image Nat.succ).filter
            (fun i => p ((a :: tl).getD i 0) = true) =
          ((Finset.range tl.length).filter (fun i => p (tl.getD i 0) = true)).image Nat.succ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨m, hm, rfl⟩, hp⟩; exact ⟨m, ⟨hm, hp⟩, rfl⟩
        · rintro ⟨m, ⟨hm, hp⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hp⟩
      rw [himg]
      have hcard_img :
          (((Finset.range tl.length).filter (fun i => p (tl.getD i 0) = true)).image Nat.succ).card =
          ((Finset.range tl.length).filter (fun i => p (tl.getD i 0) = true)).card :=
        Finset.card_image_of_injective _ Nat.succ_injective
      by_cases hpa : p a = true
      · rw [if_pos hpa, if_pos hpa, Finset.card_insert_of_notMem (by simp), hcard_img]
      · rw [if_neg hpa, if_neg hpa, hcard_img, add_zero]
  rw [hcount]
  have hfilt :
      (Finset.range μ.rowLens.length).filter (fun i => decide (j < μ.rowLens.getD i 0) = true) =
        Finset.range (μ.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hj⟩
      rw [List.getD_eq_getElem _ _ hi, YoungDiagram.get_rowLens] at hj
      exact μ.mem_iff_lt_colLen.1 (μ.mem_iff_lt_rowLen.2 hj)
    · intro hi
      have hmem : (i, j) ∈ μ := μ.mem_iff_lt_colLen.2 hi
      have hi0 : i < μ.rowLens.length := by
        rw [hlen]; exact μ.mem_iff_lt_colLen.1 (μ.up_left_mem (le_refl _) (Nat.zero_le _) hmem)
      refine ⟨hi0, ?_⟩
      rw [List.getD_eq_getElem _ _ hi0, YoungDiagram.get_rowLens]
      exact μ.mem_iff_lt_rowLen.1 hmem
  rw [hfilt, Finset.card_range]

private theorem list_prod_flatMap {α β : Type*} [CommMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).prod = (l.map (fun a => (g a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem list_prod_range_map {β : Type*} [CommMonoid β] (n : ℕ) (g : ℕ → β) :
    ((List.range n).map g).prod = ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Finset.prod_range_succ]

private theorem prod_cells_eq_flatMap {α : Type*} [CommMonoid α] (μ : YoungDiagram)
    (f : ℕ → ℕ → α) :
    ((List.range μ.rowLens.length).flatMap (fun i =>
      (List.range (μ.rowLens.getD i 0)).map (fun j => f i j))).prod =
    ∏ c ∈ μ.cells, f c.1 c.2 := by
  have hdisj : μ.cells = (Finset.range μ.rowLens.length).biUnion (fun i => μ.row i) := by
    ext c
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff, YoungDiagram.length_rowLens]
    constructor
    · intro hc
      exact ⟨c.1, μ.mem_iff_lt_colLen.1 (μ.up_left_mem (le_refl _) (Nat.zero_le _) hc), hc, rfl⟩
    · rintro ⟨i, _, hc, _⟩; exact hc
  rw [hdisj, Finset.prod_biUnion]
  · rw [list_prod_flatMap, list_prod_range_map]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ hi, YoungDiagram.get_rowLens, μ.row_eq_prod,
      Finset.prod_product, Finset.prod_singleton, list_prod_range_map]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hij ((YoungDiagram.mem_row_iff.1 hc1).2.symm.trans (YoungDiagram.mem_row_iff.1 hc2).2)

private theorem hooks_prod_eq (μ : YoungDiagram) :
    (hooks μ.rowLens).prod = ∏ c ∈ μ.cells, hookLen μ c := by
  unfold hooks
  have hcongr :
      ((List.range μ.rowLens.length).flatMap (fun i =>
        (List.range (μ.rowLens.getD i 0)).map (fun j =>
          μ.rowLens.getD i 0 - j + μ.rowLens.countP (fun x => decide (j < x)) - i - 1))) =
      ((List.range μ.rowLens.length).flatMap (fun i =>
        (List.range (μ.rowLens.getD i 0)).map (fun j => hookLen μ (i, j)))) := by
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    refine List.map_congr_left fun j _ => ?_
    rw [List.getD_eq_getElem _ _ hi, YoungDiagram.get_rowLens, countP_rowLens_eq_colLen]
    rfl
  rw [hcongr, prod_cells_eq_flatMap]

private theorem dim_rowLens_eq_sytCount (μ : YoungDiagram) :
    dim μ.rowLens = sytCount μ := by
  unfold dim
  rw [← card_eq_sum_rowLens, hooks_prod_eq, ← hook_length_formula μ]
  have hpos : 0 < ∏ c ∈ μ.cells, hookLen μ c := by
    apply Finset.prod_pos
    intro c hc
    have := hookLen_pos ((YoungDiagram.mem_cells _).1 hc)
    omega
  exact Nat.mul_div_cancel _ hpos

private theorem contents_prod_eq (μ : YoungDiagram) :
    ((contents μ.rowLens).map (fun c => Polynomial.X + Polynomial.C c)).prod = contentProd μ := by
  unfold contents contentProd cellPoly
  rw [List.map_flatMap]
  have hcongr :
      ((List.range μ.rowLens.length).flatMap (fun i =>
        ((List.range (μ.rowLens.getD i 0)).map (fun j => (j : ℤ) - i)).map
          (fun c => Polynomial.X + Polynomial.C c))) =
      ((List.range μ.rowLens.length).flatMap (fun i =>
        (List.range (μ.rowLens.getD i 0)).map
          (fun j : ℕ => Polynomial.X + Polynomial.C ((j : ℤ) - (i : ℤ))))) := by
    refine List.flatMap_congr fun i _ => ?_
    simp only [List.map_map, List.bind_eq_flatMap, List.pure_def]
    induction (List.range (μ.rowLens.getD i 0)) with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.singleton_append, List.map_cons,
        Function.comp_apply, ih]
  rw [hcongr]
  exact prod_cells_eq_flatMap μ (fun i j => Polynomial.X + Polynomial.C ((j : ℤ) - (i : ℤ)))

/-- Main polynomial identity on `youngDiagrams r` by a 4-line induction on `r`. -/
private theorem sum_youngDiagrams_contentProd (r : ℕ) :
    ∑ μ ∈ youngDiagrams r, Polynomial.C ((sytCount μ : ℤ) ^ 2) * contentProd μ =
      Polynomial.C (r.factorial : ℤ) * Polynomial.X ^ r := by
  induction r with
  | zero =>
    have h0 : youngDiagrams 0 = {⊥} := by
      ext μ; simp [mem_youngDiagrams, eq_bot_iff_card_zero]
    rw [h0, Finset.sum_singleton, sytCount_bot]
    simp [contentProd]
  | succ r ih =>
    have hexpand :
        ∑ ν ∈ youngDiagrams (r + 1), Polynomial.C ((sytCount ν : ℤ) ^ 2) * contentProd ν =
        ∑ ν ∈ youngDiagrams (r + 1), ∑ v ∈ remCorners ν,
          Polynomial.C ((sytCount ν : ℤ) * (sytCount (eraseCellRaw ν v) : ℤ)) *
            (contentProd (eraseCellRaw ν v) * cellPoly v) := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hcard := mem_youngDiagrams.1 hν
      have hne : ν ≠ ⊥ := fun h0 => by rw [h0, eq_bot_iff_card_zero.1 rfl] at hcard; omega
      have hbr := sytCount_branching hne
      calc Polynomial.C ((sytCount ν : ℤ) ^ 2) * contentProd ν
          = Polynomial.C ((sytCount ν : ℤ) *
              ∑ v ∈ remCorners ν, (sytCount (eraseCellRaw ν v) : ℤ)) * contentProd ν := by
              rw [sq]; congr 2; rw [hbr, Nat.cast_sum]
        _ = ∑ v ∈ remCorners ν,
              Polynomial.C ((sytCount ν : ℤ) * (sytCount (eraseCellRaw ν v) : ℤ)) *
                contentProd ν := by
              rw [Finset.mul_sum, map_sum, Finset.sum_mul]
        _ = ∑ v ∈ remCorners ν,
              Polynomial.C ((sytCount ν : ℤ) * (sytCount (eraseCellRaw ν v) : ℤ)) *
                (contentProd (eraseCellRaw ν v) * cellPoly v) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              have hv_rem := mem_remCorners.1 hv
              have hcp := contentProd_addCellRaw (isAdd_eraseCellRaw hv_rem)
              rw [addCellRaw_eraseCellRaw hv_rem] at hcp
              rw [hcp]
    have hbiject :
        ∑ ν ∈ youngDiagrams (r + 1), ∑ v ∈ remCorners ν,
          Polynomial.C ((sytCount ν : ℤ) * (sytCount (eraseCellRaw ν v) : ℤ)) *
            (contentProd (eraseCellRaw ν v) * cellPoly v) =
        ∑ μ ∈ youngDiagrams r, ∑ u ∈ addCorners μ,
          Polynomial.C ((sytCount (addCellRaw μ u) : ℤ) * (sytCount μ : ℤ)) *
            (contentProd μ * cellPoly u) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨eraseCellRaw p.1 p.2, p.2⟩)
        (fun q => ⟨addCellRaw q.1 q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, mem_youngDiagrams, mem_remCorners, mem_addCorners] at hp ⊢
        have hcard := card_eraseCellRaw hp.2
        exact ⟨by omega, isAdd_eraseCellRaw hp.2⟩
      · intro q hq
        simp only [Finset.mem_sigma, mem_youngDiagrams, mem_remCorners, mem_addCorners] at hq ⊢
        have hcard := card_addCellRaw hq.2
        exact ⟨by omega, isRem_addCellRaw hq.2⟩
      · intro p hp
        simp only [Finset.mem_sigma, mem_remCorners] at hp
        exact Sigma.ext (addCellRaw_eraseCellRaw hp.2) HEq.rfl
      · intro q hq
        simp only [Finset.mem_sigma, mem_addCorners] at hq
        exact Sigma.ext (eraseCellRaw_addCellRaw hq.2) HEq.rfl
      · intro p hp
        simp only [Finset.mem_sigma, mem_remCorners] at hp
        rw [addCellRaw_eraseCellRaw hp.2]
    rw [hexpand, hbiject]
    calc ∑ μ ∈ youngDiagrams r, ∑ u ∈ addCorners μ,
            Polynomial.C ((sytCount (addCellRaw μ u) : ℤ) * (sytCount μ : ℤ)) *
              (contentProd μ * cellPoly u)
        = ∑ μ ∈ youngDiagrams r,
            (Polynomial.C (sytCount μ : ℤ) * contentProd μ) *
              (∑ u ∈ addCorners μ, Polynomial.C (sytCount (addCellRaw μ u) : ℤ) * cellPoly u) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_mul]; ring
      _ = ∑ μ ∈ youngDiagrams r,
            (Polynomial.C (sytCount μ : ℤ) * contentProd μ) *
              (Polynomial.C (((r + 1 : ℕ) : ℤ) * (sytCount μ : ℤ)) * Polynomial.X) := by
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [sum_addCorners_sytCount_mul_cellPoly μ, mem_youngDiagrams.1 hμ]
      _ = Polynomial.C ((r + 1 : ℕ) : ℤ) * Polynomial.X *
            (∑ μ ∈ youngDiagrams r, Polynomial.C ((sytCount μ : ℤ) ^ 2) * contentProd μ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [map_mul, sq, map_mul]; ring
      _ = Polynomial.C ((r + 1 : ℕ) : ℤ) * Polynomial.X *
            (Polynomial.C (r.factorial : ℤ) * Polynomial.X ^ r) := by rw [ih]
      _ = Polynomial.C ((r + 1).factorial : ℤ) * Polynomial.X ^ (r + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, map_mul, pow_succ']; ring

private theorem partitions_sum_eq_youngDiagrams_sum {α : Type*} [AddCommMonoid α] (r : ℕ)
    (f : List ℕ → α) :
    ((partitions r).map f).sum = ∑ μ ∈ youngDiagrams r, f μ.rowLens := by
  have hinj : Set.InjOn ofPart {t | t ∈ partitions r} := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ⟨hs1, hp1, _⟩ := mem_partitions.1 ht₁
    have ⟨hs2, hp2, _⟩ := mem_partitions.1 ht₂
    simp only [ofPart, dif_pos hs1, dif_pos hs2] at heq
    have h := congrArg YoungDiagram.rowLens heq
    rwa [YoungDiagram.rowLens_ofRowLens_eq_self hp1,
      YoungDiagram.rowLens_ofRowLens_eq_self hp2] at h
  have hlist_fin : ((partitions r).map f).sum = ∑ t ∈ (partitions r).toFinset, f t := by
    have hnd := nodup_partitions r
    generalize partitions r = l at hnd
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  rw [hlist_fin]
  refine Finset.sum_nbij' ofPart YoungDiagram.rowLens ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [List.mem_toFinset] at ht
    exact List.mem_toFinset.2 (List.mem_map_of_mem ht)
  · intro μ hμ
    rw [List.mem_toFinset, mem_partitions]
    exact ⟨μ.rowLens_sorted, fun x hx => μ.pos_of_mem_rowLens x hx,
      (card_eq_sum_rowLens μ).symm.trans (mem_youngDiagrams.1 hμ)⟩
  · intro t ht
    rw [List.mem_toFinset] at ht
    have ⟨hs, hp, _⟩ := mem_partitions.1 ht
    simp only [ofPart, dif_pos hs, YoungDiagram.rowLens_ofRowLens_eq_self hp]
  · intro μ _
    simp only [ofPart, dif_pos μ.rowLens_sorted, YoungDiagram.ofRowLens_to_rowLens_eq_self]
  · intro t ht
    rw [List.mem_toFinset] at ht
    have ⟨hs, hp, _⟩ := mem_partitions.1 ht
    simp only [ofPart, dif_pos hs, YoungDiagram.rowLens_ofRowLens_eq_self hp]

private theorem part2_poly (r : ℕ) :
    ((partitions r).map (fun t =>
      Polynomial.C ((dim t : ℤ) ^ 2) *
        ((contents t).map (fun c => Polynomial.X + Polynomial.C c)).prod)).sum
      = Polynomial.C (r.factorial : ℤ) * Polynomial.X ^ r := by
  rw [partitions_sum_eq_youngDiagrams_sum]
  calc ∑ μ ∈ youngDiagrams r,
          Polynomial.C ((dim μ.rowLens : ℤ) ^ 2) *
            ((contents μ.rowLens).map (fun c => Polynomial.X + Polynomial.C c)).prod
      = ∑ μ ∈ youngDiagrams r, Polynomial.C ((sytCount μ : ℤ) ^ 2) * contentProd μ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [dim_rowLens_eq_sytCount, contents_prod_eq]
    _ = Polynomial.C (r.factorial : ℤ) * Polynomial.X ^ r :=
        sum_youngDiagrams_contentProd r

private theorem part2_int (r : ℕ) (N : ℤ) :
    ((partitions r).map (fun t =>
      ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = (r.factorial : ℤ) * N ^ r := by
  have h := congrArg (Polynomial.eval N) (part2_poly r)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [← h]
  have heval_list : ∀ (l : List (Polynomial ℤ)), (l.sum).eval N = (l.map (Polynomial.eval N)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih => simp [ih]
  have heval_prod : ∀ (cs : List ℤ),
      ((cs.map (fun c => Polynomial.X + Polynomial.C c)).prod).eval N =
        (cs.map (fun c => N + c)).prod := by
    intro cs
    induction cs with
    | nil => simp
    | cons c tl ih =>
      simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, ih]
  rw [heval_list, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, heval_prod]

private theorem part1 (r : ℕ) (_ : r ≤ 10) (N : ℤ) :
    ((partitions r).map (fun t =>
      ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = (r.factorial : ℤ) * N ^ r :=
  part2_int r N

private theorem part3_sum_sq (r : ℕ) :
    ((partitions r).map (fun t => (dim t) ^ 2)).sum = r.factorial := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff r) (part2_poly r)
  rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
  have hcoeff_sum :
      (((partitions r).map (fun t =>
        Polynomial.C ((dim t : ℤ) ^ 2) *
          ((contents t).map (fun c => Polynomial.X + Polynomial.C c)).prod)).sum).coeff r =
      (((partitions r).map (fun t => (dim t) ^ 2)).sum : ℤ) := by
    rw [partitions_sum_eq_youngDiagrams_sum, partitions_sum_eq_youngDiagrams_sum,
      Polynomial.finsetSum_coeff, Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [contents_prod_eq, Polynomial.coeff_C_mul]
    have hmonic : (contentProd μ).Monic := by
      unfold contentProd cellPoly
      exact Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)
    have hdeg : (contentProd μ).natDegree = r := by
      have hcard := mem_youngDiagrams.1 hμ
      unfold contentProd cellPoly
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)]
      have h1 : ∀ c ∈ μ.cells, (Polynomial.X + Polynomial.C ((c.2 : ℤ) - c.1)).natDegree = 1 :=
        fun c _ => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      exact hcard
    have hlead : (contentProd μ).coeff r = 1 := by
      rw [← hdeg]; exact hmonic.leadingCoeff
    rw [hlead, mul_one]
    push_cast; rfl
  rw [hcoeff_sum] at h
  exact_mod_cast h

end OMA.P_mo_406762_c2

open OMA.S_mo_406762_c2 OMA.P_mo_406762_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406762_c2.main :=
  ⟨part1, ⟨part2_poly, part2_int⟩, ⟨hook_length_formula, part3_sum_sq⟩⟩
