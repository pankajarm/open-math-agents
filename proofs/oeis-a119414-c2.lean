import OMAStatements.S_oeis_a119414_c2
import Mathlib.Init

open OMA.S_oeis_a119414_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a119414_c2.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide, by decide +kernel, ?_, ?_⟩
  · let f : V → Fin 4 := fun i =>
      match i.val with
      | 0 | 2 | 5 | 7 => 0
      | 1 | 3 | 6 | 8 => 1
      | 4 | 9 => 2
      | _ => 3
    exact ⟨f, by decide +kernel⟩
  rintro ⟨f, proper⟩
  let g (x y : V) := if f x = f 10 then f y else f x
  have avoid : ∀ x y, adj y 10 → g x y ≠ f 10 := by
    intro x y hy
    unfold g
    split
    · exact proper y 10 hy
    · assumption
  have edge : ∀ a b c d, adj a b → adj a d → adj c b → adj c 10 → g a c ≠ g b d := by
    intro a b c d ab ad cb _
    unfold g
    by_cases ha : f a = f 10
    · rw [if_pos ha]
      have hb : f b ≠ f 10 := fun h => proper a b ab (ha.trans h.symm)
      rw [if_neg hb]
      exact proper c b cb
    rw [if_neg ha]
    split
    · exact proper a d ad
    · exact proper a b ab
  have odd : ∀ a b c d e z : Fin 3, a ≠ z → b ≠ z → c ≠ z → d ≠ z → e ≠ z →
      a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    have step : ∀ a b c z : Fin 3, a ≠ z → b ≠ z → c ≠ z → a ≠ b → b ≠ c → a = c := by
      decide +kernel
    intro a b c d e z az bz cz dz ez ab bc cd de ea
    have ac := step a b c z az bz cz ab bc
    have ce := step c d e z cz dz ez cd de
    exact ea (ac.trans ce).symm
  exact odd (g 0 5) (g 1 6) (g 2 7) (g 3 8) (g 4 9) (f 10)
    (avoid _ _ (by decide)) (avoid _ _ (by decide)) (avoid _ _ (by decide))
    (avoid _ _ (by decide)) (avoid _ _ (by decide))
    (edge _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (edge _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (edge _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (edge _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (edge _ _ _ _ (by decide) (by decide) (by decide) (by decide))
