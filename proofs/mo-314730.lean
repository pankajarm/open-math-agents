import OMAStatements.S_mo_314730
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w1A
open OMA.S_mo_314730

theorem hyp_comm {G : Type} [Mul G] (t : Fin 5 → G)
    (hA : ∀ a b c : G, (a*b)*c = a*(b*c))
    (h0 : hyp t * t 0 = t 0 * hyp t)
    (hu : ∀ i : Fin 4, t i.succ * up t = up t * t i.castSucc)
    (hd : ∀ i : Fin 4, t i.castSucc * down t = down t * t i.succ) :
    ∀ i, hyp t * t i = t i * hyp t := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  unfold hyp
  rw [← hA, hA (up t), ← hd j, ← hA, ← hu j]

theorem rho_vals {G : Type} [Mul G] (t : Fin 5 → G) (ρ : G → V → V)
    (hm : ∀ a b v, ρ (a*b) v = ρ a (ρ b v)) (ht : ∀ i v, ρ (t i) v = trans i v) (v : V) :
    ρ (hyp t) v = trans 0 (trans 1 (trans 2 (trans 3 (trans 4
      (trans 4 (trans 3 (trans 2 (trans 1 (trans 0 v))))))))) := by
  simp only [hyp, up, down, hm, ht]

theorem solution' : type_of% @OMA.S_mo_314730.main := by
  intro G _ e t ρ hA hc h0 hu hd he hm ht
  have hv := rho_vals t ρ hm ht
  intro h g
  have hcen : ∀ y, h * y = y * h := hc h (hyp_comm t hA h0 hu hd)
  have r1 : ρ h (1,0,0,0) = (-1,0,0,0) := by rw [hv]; decide
  have r2 : ρ h (0,1,0,0) = (0,-1,0,0) := by rw [hv]; decide
  have r3 : ρ g (1,0,0,0) = (1,0,0,0) := by rw [ht]; decide
  have r4 : ρ g (0,1,0,0) = (1,1,0,0) := by rw [ht]; decide
  have r5 : ρ (h*g) (1,0,0,0) = (-1,0,0,0) := by rw [hm, r3, r1]
  have r6 : ρ (h*g) (0,1,0,0) = (-1,-1,0,0) := by rw [hm, r4, hv]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H; have := he (1,0,0,0); rw [← H, r1] at this; exact absurd this (by decide)
  · intro H; have := he (0,1,0,0); rw [← H, r4] at this; exact absurd this (by decide)
  · intro H; have := he (1,0,0,0); rw [← H, r5] at this; exact absurd this (by decide)
  · intro H; have := r1; rw [H, r3] at this; exact absurd this (by decide)
  · intro H; have := r2; rw [H, r6] at this; exact absurd this (by decide)
  · intro H; have := r3; rw [H, r5] at this; exact absurd this (by decide)
  · intro C tw act hinj hcan htw hact x
    have hx : ∀ x, act h x = x := by
      intro x
      apply hinj
      apply hcan _ _ h
      rw [htw, hcen]
    refine ⟨hx x, by rw [hact, hx], fun P => ?_⟩
    rw [hact, hx, hx]
    cases P x <;> cases P (act g x) <;> rfl

end OMA.X244w1A

theorem OMA.solution : type_of% @OMA.S_mo_314730.main := OMA.X244w1A.solution'
