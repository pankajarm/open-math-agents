import OMAStatements.S_mo_456218_c2
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Logic.Encodable.Pi

open OMA.S_mo_456218_c2

open Filter

private theorem separate {a b n z : ℕ}
    (h : a*n < z ∧ z < a*n+n) (g : b*n < z ∧ z < b*n+n) :
    a = b := by
  rcases lt_trichotomy a b with h' | h' | h'
  · have e := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at e
    omega
  · exact h'
  · have e := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at e
    omega

theorem OMA.solution : type_of% @OMA.S_mo_456218_c2.main := by
  intro I U H hH
  let code := fun (b : ℕ → Bool) n => Encodable.encode (fun j : Fin n => b j.val)
  let x := fun b i => code b (H i) * H i
  let y := fun b i => x b i + H i
  have gaps : ∀ b, longGap U (x b) (y b) := by
    intro b n
    exact (hH n).mono (fun i h => Nat.add_lt_add_left h (x b i))
  have middle : ∀ b, ∃ z, inside U (x b) (y b) z := by
    intro b
    refine ⟨fun i => x b i + 1, ?_⟩
    exact (hH 1).mono (fun i h => ⟨Nat.lt_succ_self _, Nat.add_lt_add_left h (x b i)⟩)
  have disj : ∀ b c z, inside U (x b) (y b) z → inside U (x c) (y c) z → b = c := by
    intro b c z hz hw
    funext n
    unfold inside at hz hw
    obtain ⟨i, h, h₁, h₂⟩ := ((hH n).and (hz.and hw)).exists
    have e : code b (H i) = code c (H i) := separate h₁ h₂
    exact congrFun (Encodable.encode_injective e) ⟨n,h⟩
  refine ⟨⟨x,y,gaps,middle,disj⟩, ?_⟩
  intro D d hd
  let hit := fun b => hd _ _ (gaps b)
  refine ⟨fun b => Classical.choose (hit b), ?_⟩
  intro b c h
  have hb := Classical.choose_spec (hit b)
  change Classical.choose (hit b) = Classical.choose (hit c) at h
  rw [h] at hb
  exact disj _ _ _ hb (Classical.choose_spec (hit c))
