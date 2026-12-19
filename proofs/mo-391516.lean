import OMAStatements.S_mo_391516
import Mathlib
-- Credit: @pankajarm

open scoped Manifold

namespace OMA.X283w2D

open OMA.S_mo_391516

lemma arith (c l : Fin 7 → ℕ) (d h : ℕ) (hh : 0 < h)
    (hc : alt c = bettiEuler h 0) (hl : alt l = bettiEuler h 0)
    (he : ∀ i, Nonempty (Fin (l i) ≃ Fin (c i) × Fin d)) : d = 1 := by
  have hli : ∀ i, l i = c i * d := by
    intro i
    obtain ⟨e⟩ := he i
    simpa using Fintype.card_congr e
  have : alt l = (d : ℤ) * alt c := by
    unfold alt; simp only [hli]; push_cast; ring
  rw [this, hc] at hl
  unfold bettiEuler at hl
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have : ((d : ℤ) - 1) * (2 * h) = 0 := by push_cast at hl; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · omega
  · omega

end OMA.X283w2D

theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ hex hloc hh hg hcov
  obtain ⟨x0, hx0⟩ := hex
  have hconst : ∀ x, J x = J x0 := fun x => hJ.apply_eq_of_compactSpace x x0
  have hlh : IsLocalHomeomorph f := fun x => hloc x (by rw [hconst]; exact hx0)
  have hc : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hlh
  refine ⟨hc, ?_⟩
  obtain ⟨c, l, h1, h2, h3⟩ := hcov hc
  subst hg
  exact OMA.X283w2D.arith c l d h hh h1 h2 h3
