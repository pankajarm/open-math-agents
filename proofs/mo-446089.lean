import OMAStatements.S_mo_446089
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_446089

theorem x173_act_zero {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
    (g : G) : M.act g 0 = 0 := by
  have h := M.act_add g 0 0
  simp only [add_zero] at h
  have h2 : M.act g 0 + M.act g 0 - M.act g 0 = M.act g 0 - M.act g 0 := by rw [← h]
  simpa using h2

theorem x173_act_sub {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
    (g : G) (a b : H) : M.act g (a - b) = M.act g a - M.act g b := by
  have h := M.act_add g (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem x173_sol :
    (∀ (g : Nat) (γ : SurfHom g),
      (∀ x y, pushShear γ (bundleAdd x y) = bundleAdd (pushShear γ x) (pushShear γ y)) ∧
      (∀ x, pushShear (fun i => -γ i) (pushShear γ x) = x) ∧
      (∀ x, pushShear γ (pushShear (fun i => -γ i) x) = x) ∧
      pushShear (fun i => -γ i) (trivVerticalEuler g) =
        (2 - 2 * (g : Int), fun i => (2 * (g : Int) - 2) * γ i)) ∧
    (∀ g : Nat, 1 < g →
      ∃ γ : SurfHom g,
        pushShear (fun i => -γ i) (trivVerticalEuler g) ≠ trivVerticalEuler g) ∧
    (∀ {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
      (k : G → H) (v : H),
      IsCrossedHom M k →
      (IsCrossedHom M (fun g => k g + (M.act g v - v)) ∧
       ∀ h : G, CoinvEq M h (k h + (M.act h v - v)) (k h))) ∧
    (∀ {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
      (k : G → H) (h : G),
      (∀ v : H, M.act h v = v) → k h ≠ 0 → ¬ IsPrincipalCrossedHom M k) ∧
    (∀ (g : Nat) (γ : SurfHom g),
      ∃ w : SurfHom g, ∀ i, (2 * (g : Int) - 2) * γ i = (-w i) - w i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [pushShear, bundleAdd]
      refine Prod.ext rfl ?_
      funext i
      simp only
      ring
    · intro x
      simp only [pushShear]
      refine Prod.ext rfl ?_
      funext i
      simp only
      ring
    · intro x
      simp only [pushShear]
      refine Prod.ext rfl ?_
      funext i
      simp only
      ring
    · simp only [pushShear, trivVerticalEuler]
      refine Prod.ext rfl ?_
      funext i
      simp only
      ring
  · intro g hg
    refine ⟨fun _ => 1, ?_⟩
    intro h
    have h2 := congrArg (fun z => z.2 ⟨0, by omega⟩) h
    simp only [pushShear, trivVerticalEuler] at h2
    omega
  · intro G _ H _ M k v hk
    refine ⟨?_, ?_⟩
    · intro g h
      simp only
      rw [hk g h, M.act_add, x173_act_sub, M.act_mul]
      abel
    · intro h
      exact ⟨v, by abel⟩
  · intro G _ H _ M k h hh hk hp
    obtain ⟨v, hv⟩ := hp
    apply hk
    rw [hv h, hh v, sub_self]
  · intro g γ
    refine ⟨fun i => -((g : Int) - 1) * γ i, ?_⟩
    intro i
    ring

end OMA.S_mo_446089

theorem OMA.solution : type_of% @OMA.S_mo_446089.main := OMA.S_mo_446089.x173_sol
