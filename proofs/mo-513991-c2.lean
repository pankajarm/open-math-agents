import OMAStatements.S_mo_513991_c2
import Mathlib

namespace W0_513991

open OMA.S_mo_513991_c2

/-- The set of places where `x` and `y` differ. -/
def D {k : ℕ} (x y : Fin (k + 1) → ℕ) : Set ℕ := {i : ℕ | ∃ h : i < k + 1, x ⟨i, h⟩ ≠ y ⟨i, h⟩}

lemma D_nonempty {k : ℕ} {x y : Fin (k + 1) → ℕ} (hxy : x ≠ y) : (D x y).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact ⟨i.val, i.isLt, by simpa using hi⟩

lemma col_mem {k : ℕ} {x y : Fin (k + 1) → ℕ} (hxy : x ≠ y) : col x y ∈ D x y :=
  Nat.sInf_mem (D_nonempty hxy)

lemma col_lt {k : ℕ} {x y : Fin (k + 1) → ℕ} (hxy : x ≠ y) : col x y < k + 1 :=
  (col_mem hxy).choose

lemma col_ne {k : ℕ} {x y : Fin (k + 1) → ℕ} (hxy : x ≠ y) :
    x ⟨col x y, col_lt hxy⟩ ≠ y ⟨col x y, col_lt hxy⟩ := by
  have h := (col_mem hxy).choose_spec
  simpa using h

lemma col_ne' {k : ℕ} {x y : Fin (k + 1) → ℕ} (hxy : x ≠ y) (c : ℕ) (hc : col x y = c)
    (h : c < k + 1) : x ⟨c, h⟩ ≠ y ⟨c, h⟩ := by
  subst hc; exact col_ne hxy

lemma D_symm {k : ℕ} (x y : Fin (k + 1) → ℕ) : D x y = D y x := by
  ext i; exact ⟨fun ⟨h, hne⟩ => ⟨h, hne.symm⟩, fun ⟨h, hne⟩ => ⟨h, hne.symm⟩⟩

lemma col_symm {k : ℕ} (x y : Fin (k + 1) → ℕ) : col x y = col y x := by
  unfold col; rw [show {i : ℕ | ∃ h : i < k + 1, x ⟨i, h⟩ ≠ y ⟨i, h⟩} = D x y from rfl,
    show {i : ℕ | ∃ h : i < k + 1, y ⟨i, h⟩ ≠ x ⟨i, h⟩} = D y x from rfl, D_symm]

lemma col_pos {k : ℕ} {x y : Fin (k + 1) → ℕ} (hx : InW 2 k x) (hy : InW 2 k y) (hxy : x ≠ y) :
    1 ≤ col x y := by
  rcases Nat.eq_zero_or_pos (col x y) with h0 | h
  · exfalso
    have hne := col_ne' hxy 0 h0 (by omega)
    apply hne
    have h1 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
    rw [h1, hx.1, hy.1]
  · exact h

end W0_513991

theorem OMA.solution : type_of% @OMA.S_mo_513991_c2.main := by
  classical
  constructor
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · intro x y hx hy hxy
      exact ⟨W0_513991.col_symm x y, W0_513991.col_pos hx hy hxy,
        Nat.lt_succ_iff.mp (W0_513991.col_lt hxy)⟩
    · intro x y z hx hy hz hxy hyz hxz ⟨h1, h2⟩
      -- at the common colour all three tuples pairwise differ, impossible with only two values
      have hlt : OMA.S_mo_513991_c2.col x y < k + 1 := W0_513991.col_lt hxy
      have e1 := W0_513991.col_ne' hxy _ rfl hlt
      have e2 := W0_513991.col_ne' hyz _ h1.symm hlt
      have e3 := W0_513991.col_ne' hxz _ (h1.trans h2).symm hlt
      have bx := hx.2.1 ⟨OMA.S_mo_513991_c2.col x y, hlt⟩
      have by' := hy.2.1 ⟨OMA.S_mo_513991_c2.col x y, hlt⟩
      have bz := hz.2.1 ⟨OMA.S_mo_513991_c2.col x y, hlt⟩
      omega
    · intro x y hx hy hxy
      have hlt : OMA.S_mo_513991_c2.col x y < k + 1 := W0_513991.col_lt hxy
      have hne := W0_513991.col_ne hxy
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [OMA.S_mo_513991_c2.vcol, dif_pos hlt]
      · exact hne
      · exact hx.2.1 _
      · exact hy.2.1 _
  · have hW : ∀ a : Fin 3 → ℕ, a 0 = 0 → (∀ i, a i < 3) →
        (∀ i : Fin 3, 0 < i.val →
          a i ≤ (Finset.univ.filter fun l : Fin 3 => l < i).sup a + 1) →
        OMA.S_mo_513991_c2.InW 3 2 a := fun a h1 h2 h3 => ⟨h1, h2, h3⟩
    have hcol : ∀ x y : Fin 3 → ℕ, x 0 = y 0 → x 1 = y 1 → x 2 ≠ y 2 →
        OMA.S_mo_513991_c2.col x y = 2 := by
      intro x y h0 h1 h2
      have hxy : x ≠ y := fun h => h2 (by rw [h])
      have hmem : (2 : ℕ) ∈ W0_513991.D x y := ⟨by omega, by simpa using h2⟩
      have hlb : ∀ b ∈ W0_513991.D x y, 2 ≤ b := by
        rintro b ⟨hb, hne⟩
        by_contra hlt
        interval_cases b
        · exact hne (by simpa using h0)
        · exact hne (by simpa using h1)
      have : OMA.S_mo_513991_c2.col x y = sInf (W0_513991.D x y) := rfl
      rw [this]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf (W0_513991.D_nonempty hxy) hlb)
    refine ⟨hW _ rfl (by decide) (by decide), hW _ rfl (by decide) (by decide),
      hW _ rfl (by decide) (by decide), by decide, by decide, by decide,
      hcol _ _ rfl rfl (by decide), hcol _ _ rfl rfl (by decide), hcol _ _ rfl rfl (by decide)⟩
