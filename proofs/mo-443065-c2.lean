import OMAStatements.S_mo_443065_c2
import Mathlib

namespace GL443065

open OMA.S_mo_443065_c2 Modal

/-- Two-world frame: `false` sees `true`; the atom `p` holds only at `false`. -/
def sem (p : ℕ) : Modal → Bool → Prop
  | atom q, w => q = p ∧ w = false
  | bot, _ => False
  | imp a b, w => sem p a w → sem p b w
  | box a, w => ∀ v, (w = false ∧ v = true) → sem p a v

theorem sound (p : ℕ) {a : Modal} (h : Derivable a) : ∀ w, sem p a w := by
  induction h with
  | impK a b => intro w ha _; exact ha
  | impS a b c => intro w h1 h2 ha; exact h1 ha (h2 ha)
  | classical a b =>
    intro w h1 hb
    by_contra ha
    exact h1 ha hb
  | normal a b => intro w h1 h2 v hv; exact h1 v hv (h2 v hv)
  | loeb a =>
    intro w h1 v hv
    obtain ⟨rfl, rfl⟩ := hv
    apply h1 true ⟨rfl, rfl⟩
    intro u hu
    exact absurd hu.1 (by decide)
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w v _; exact ih v

theorem not_der (p : ℕ) : ¬ Derivable (imp (atom p) (box (atom p))) := by
  intro h
  have := sound p h false ⟨rfl, rfl⟩ true ⟨rfl, rfl⟩
  exact absurd this.2 (by decide)

end GL443065

theorem OMA.solution : type_of% @OMA.S_mo_443065_c2.main := by
  refine ⟨GL443065.not_der, ?_⟩
  intro T ν p hconst s hs t _
  exact (hconst s t).mp hs
