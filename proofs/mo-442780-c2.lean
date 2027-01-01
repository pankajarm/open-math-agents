import OMAStatements.S_mo_442780_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_442780_c2

theorem OMA.solution : type_of% @OMA.S_mo_442780_c2.main := by
  intro X c F χ h0 hb hc hm ht
  obtain ⟨b, hb⟩ := hb
  have supp : ∀ s u f, (∀ t, F s u t f = f) ↔ ∀ k, freq s u k ≠ 0 → c f k = 0 := by
    intro s u f
    constructor
    · intro h k hk
      have e := ht s u (b / freq s u k) f k
      rw [h, div_mul_cancel₀ _ hk] at e
      have p : (χ b - 1) * c f k = 0 := by rw [sub_mul, ← e, one_mul, sub_self]
      exact (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr hb)
    · intro h t
      apply hc
      funext k
      rw [ht]
      by_cases hk : freq s u k = 0
      · rw [hk, mul_zero, h0, one_mul]
      · rw [h k hk, mul_zero]
  have criterion : ∀ s u, ergodic c (F s u) ↔
      ∀ k : Mode, k ≠ (0,0,0) → freq s u k ≠ 0 := by
    intro s u
    constructor
    · intro he k hk hz
      obtain ⟨f,hf⟩ := hm k
      have fix : ∀ t, F s u t f = f := by
        apply (supp s u f).mpr
        intro j hj
        exact (hf j).trans (if_neg (show j ≠ k by rintro rfl; exact hj hz))
      have e := he f fix k hk
      rw [hf, if_pos rfl] at e
      exact one_ne_zero e
    · intro h f hf k hk
      exact (supp _ _ _).mp hf k (h k hk)
  refine ⟨supp, criterion, ?_, ?_, ?_⟩
  · apply (Set.countable_range fun p : ℤ × ℤ => -(p.1:ℝ) / p.2).mono
    rintro s ⟨i,j,hj,he⟩
    refine ⟨(i,j), ?_⟩
    dsimp
    exact (div_eq_iff (Int.cast_ne_zero.mpr hj)).mpr (by linarith)
  · rintro s ⟨i,j,hj,he⟩ u hu
    have hne : (i,j,(0:ℤ)) ≠ (0,0,0) := by
      intro h
      exact hj (congrArg (fun p : Mode => p.2.1) h)
    exact (criterion _ _).mp hu _ hne (by simp [freq,he])
  · intro s hs
    apply (Set.countable_range fun k : Mode =>
      -((k.1:ℝ) + k.2.1*s) / k.2.2).mono
    intro u hu
    by_contra hx
    apply hu
    apply (criterion s u).mpr
    rintro ⟨i,j,l⟩ hne hz
    dsimp [freq] at hz
    by_cases hl : l = 0
    · subst l
      simp only [Int.cast_zero, zero_mul, add_zero] at hz
      by_cases hj : j = 0
      · subst j
        simp at hz
        exact hne (by rw [hz])
      · exact hs ⟨i,j,hj,hz⟩
    · apply hx
      refine ⟨(i,j,l), ?_⟩
      dsimp
      exact (div_eq_iff (Int.cast_ne_zero.mpr hl)).mpr (by linarith)
