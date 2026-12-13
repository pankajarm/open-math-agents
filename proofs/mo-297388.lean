import OMAStatements.S_mo_297388
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_297388

theorem cd_aux (L : Type) [LieRing L] [LieAlgebra ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L)
    (hθ : ∀ x : L, θ (θ x) = x) :
      (∀ x : L, ∃! p : {a : L // θ a = a} × {b : L // θ b = -b}, x = p.1.1 + p.2.1) ∧
      inCartanDual θ (0 : L × L) ∧
      (∀ u v : L × L, inCartanDual θ u → inCartanDual θ v → inCartanDual θ (u + v)) ∧
      (∀ (c : ℝ) (u : L × L), inCartanDual θ u → inCartanDual θ (c • u)) ∧
      (∀ u v : L × L, inCartanDual θ u → inCartanDual θ v →
        inCartanDual θ (complexBracket u v)) := by
  have hlie : ∀ x y : L, θ ⁅x, y⁆ = ⁅θ x, θ y⁆ := fun x y => θ.map_lie x y
  have hsm : ∀ (c : ℝ) (x : L), θ (c • x) = c • θ x := fun c x => map_smul θ c x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have ha : θ ((1 / 2 : ℝ) • (x + θ x)) = (1 / 2 : ℝ) • (x + θ x) := by
      rw [hsm, map_add, hθ, add_comm]
    have hb : θ ((1 / 2 : ℝ) • (x - θ x)) = -((1 / 2 : ℝ) • (x - θ x)) := by
      rw [hsm, map_sub, hθ, ← smul_neg, neg_sub]
    refine ⟨(⟨_, ha⟩, ⟨_, hb⟩), ?_, ?_⟩
    · simp only
      rw [← smul_add]
      rw [show x + θ x + (x - θ x) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]
      norm_num
    · rintro ⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩ hx
      simp only at hx
      have hx' : θ x = a - b := by rw [hx, map_add, ha', hb', sub_eq_add_neg]
      have e1 : x + θ x = (2 : ℝ) • a := by rw [hx', hx, two_smul]; abel
      have e2 : x - θ x = (2 : ℝ) • b := by rw [hx', hx, two_smul]; abel
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp only
        rw [e1, smul_smul]; norm_num
      · simp only
        rw [e2, smul_smul]; norm_num
  · exact ⟨map_zero θ, by simp⟩
  · rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, map_add, hu1, hv1]
    · simp only [Prod.snd_add, map_add, hu2, hv2, neg_add]
  · rintro c u ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, hsm, hu1]
    · simp only [Prod.smul_snd, hsm, hu2, smul_neg]
  · rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨?_, ?_⟩
    · simp only [complexBracket, map_sub, hlie, hu1, hu2, hv1, hv2, lie_neg, neg_lie, neg_neg]
    · simp only [complexBracket, map_add, hlie, hu1, hu2, hv1, hv2, lie_neg, neg_lie, neg_add]

end OMA.S_mo_297388

theorem OMA.solution : type_of% @OMA.S_mo_297388.main := OMA.S_mo_297388.cd_aux
