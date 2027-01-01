import OMAStatements.S_mo_279690_c2
import Mathlib

namespace W3fMo279690

open OMA.S_mo_279690_c2

theorem card_le (n : ℕ) (R : Fin n → Fin n → Bool) :
    Fintype.card (Matchings n R) ≤ Fintype.card (CoverMatchings n R) := by
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) ?_
  intro x y h
  apply Subtype.ext
  have := congrArg (fun z : CoverMatchings n R => z.1) h
  simpa using this

theorem no_matching {n : ℕ} (hn : Odd n) (R : Fin n → Fin n → Bool) :
    Fintype.card (Matchings n R) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, -, hinv, hne⟩ := x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f : Function.End (Fin n) := (⇑σ : Fin n → Fin n) with hfdef
  have hff : f * f = 1 := by
    funext i
    exact hinv i
  have hf : f ^ 2 ^ 1 = 1 := by
    simpa [pow_succ] using hff
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := Fin n) hf
  have hempty : Fintype.card (Function.fixedPoints f) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun y => hne y.1 y.2⟩
  rw [hempty, Fintype.card_fin] at hmod
  have hdvd : 2 ∣ n := (Nat.modEq_zero_iff_dvd).mp hmod
  obtain ⟨k, hk⟩ := hn
  omega

theorem cover_nonempty {m : ℕ} (hm : 1 ≤ m) :
    0 < Fintype.card (CoverMatchings (m + 1) (fun i j => decide (i ≠ j))) := by
  rw [Fintype.card_pos_iff]
  refine ⟨⟨finRotate (m + 1), fun i => ?_⟩⟩
  simp only [decide_eq_true_eq, ne_eq]
  intro h
  rw [finRotate_apply] at h
  have h1 : (1 : Fin (m + 1)) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa [add_comm] using this
  rw [Fin.one_eq_zero_iff] at h1
  omega

end W3fMo279690

open W3fMo279690 OMA.S_mo_279690_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_279690_c2.main := by
  refine ⟨card_le, ⟨no_matching (by decide) _, by decide⟩, fun n hn hn2 => ⟨no_matching hn _, ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact cover_nonempty (by omega)
