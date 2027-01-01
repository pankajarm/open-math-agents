import OMAStatements.S_opg_a_gold_grabbing_game_c2
import Mathlib

namespace GGPf
open OMA.S_opg_a_gold_grabbing_game_c2

theorem alt_right (g : ℕ → ℕ) (len : ℕ) : ∀ l : ℕ,
    alt g l (len + 1) = alt g l len + (-1) ^ len * (g (l + len) : ℤ) := by
  induction len with
  | zero => intro l; simp [alt]
  | succ len ih =>
    intro l
    have h1 : alt g l (len + 1 + 1) = (g l : ℤ) - alt g (l + 1) (len + 1) := rfl
    have h2 : alt g l (len + 1) = (g l : ℤ) - alt g (l + 1) len := rfl
    rw [h1, ih (l + 1), h2, pow_succ]
    have h3 : l + 1 + len = l + (len + 1) := by ring
    rw [h3]
    ring

theorem bounds (g : ℕ → ℕ) (len : ℕ) : ∀ l : ℕ,
    (Even len → alt g l len ≤ val g l len ∧ -alt g l len ≤ val g l len) ∧
    (Odd len → val g l len ≤ alt g l len) := by
  induction len with
  | zero => intro l; simp [alt, val]
  | succ len ih =>
    intro l
    have hv : val g l (len + 1) =
        max ((g l : ℤ) - val g (l + 1) len) ((g (l + len) : ℤ) - val g l len) := rfl
    have ha : alt g l (len + 1) = (g l : ℤ) - alt g (l + 1) len := rfl
    have hr := alt_right g len l
    rcases Nat.even_or_odd len with he | ho
    · have hodd : Odd (len + 1) := he.add_one
      have hne : ¬ Even (len + 1) := Nat.not_even_iff_odd.2 hodd
      have hpow : (-1 : ℤ) ^ len = 1 := he.neg_one_pow
      obtain ⟨h1, -⟩ := (ih (l + 1)).1 he
      obtain ⟨-, h2⟩ := (ih l).1 he
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      rw [hv]
      apply max_le
      · rw [ha]; linarith
      · rw [hr, hpow]; linarith
    · have hev : Even (len + 1) := ho.add_one
      have hpow : (-1 : ℤ) ^ len = -1 := ho.neg_one_pow
      have h1 := (ih (l + 1)).2 ho
      have h2 := (ih l).2 ho
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hev (Nat.not_even_iff_odd.2 h)⟩
      · rw [hv]
        apply le_max_of_le_left
        rw [ha]; linarith
      · rw [hv]
        apply le_max_of_le_right
        rw [hr, hpow]; linarith

end GGPf

theorem OMA.solution : type_of% @OMA.S_opg_a_gold_grabbing_game_c2.main := by
  refine ⟨fun g n hn => ?_, fun g n hn => (GGPf.bounds g n 0).2 hn⟩
  obtain ⟨h1, h2⟩ := (GGPf.bounds g n 0).1 hn
  have habs : |OMA.S_opg_a_gold_grabbing_game_c2.alt g 0 n| ≤
      OMA.S_opg_a_gold_grabbing_game_c2.val g 0 n := abs_le.2 ⟨by linarith, h1⟩
  refine ⟨habs, le_trans (abs_nonneg _) habs, fun hne => lt_of_lt_of_le (abs_pos.2 hne) habs⟩
