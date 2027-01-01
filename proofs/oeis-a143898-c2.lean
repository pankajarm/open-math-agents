import OMAStatements.S_oeis_a143898_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a143898_c2

private theorem window :
    ∀ i : Fin 41, Nat.Prime (1130+i.val) →
      1130+i.val = 1151 ∨ 1130+i.val = 1153 ∨ 1130+i.val = 1163 := by
  decide +kernel

private theorem classify (p : Nat) (hp : p.Prime) (hl : 1130 ≤ p) (hu : p ≤ 1170) :
    p = 1151 ∨ p = 1153 ∨ p = 1163 := by
  have h := window ⟨p-1130,by omega⟩
  change Nat.Prime (1130+(p-1130)) → _ at h
  simp only [Nat.add_sub_of_le hl] at h
  exact h hp

theorem OMA.solution : type_of% @OMA.S_oeis_a143898_c2.main := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ?_,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · intro p hp
    constructor
    · rintro ⟨h,hu⟩
      have hl : 1130 ≤ p := by
        by_cases he : p ≤ 1129
        · have hh := Nat.pow_le_pow_left he 42
          have ht : (1129:Nat)^42 < 94^65 := by decide +kernel
          exact False.elim (Nat.not_le_of_gt ht (Nat.le_trans h hh))
        · omega
      have := classify p hp hl (by omega)
      omega
    · rintro rfl
      decide +kernel
  · intro p hp
    constructor
    · rintro ⟨hl,h⟩
      have hu : p ≤ 1170 := by
        by_cases he : 1171 ≤ p
        · have hh := Nat.pow_le_pow_left he 73
          have ht : (96:Nat)^113 < 1171^73 := by decide +kernel
          exact False.elim (Nat.not_le_of_gt ht (Nat.le_trans hh h))
        · omega
      exact classify p hp (by omega) hu
    · rintro (rfl|rfl|rfl) <;> decide +kernel
