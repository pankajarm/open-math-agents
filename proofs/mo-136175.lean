import OMAStatements.S_mo_136175
import Mathlib
-- Credit: @pankajarm

namespace OMA.X279w1A

theorem part1 (k : Type) [Field k] (x y : k) :
    (∃ u z : k, u + x * y + z = 0 ∧ z = 0 ∧ u = 0) ↔ x = 0 ∨ y = 0 := by
  constructor
  · rintro ⟨u, z, h, hz, hu⟩
    subst hz hu
    exact mul_eq_zero.mp (by simpa using h)
  · intro h
    refine ⟨0, 0, ?_, rfl, rfl⟩
    rcases h with h | h <;> simp [h]

theorem part2 (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (q : K)
      (F : V →ₗ[K] V) (G : W →ₗ[K] W)
      (r : V →ₗ[K] K × K) (δ : W →ₗ[K] K)
      (h1 : Function.Exact (0 : K →ₗ[K] V) r)
      (h2 : Function.Exact r (fun t : K × K => t.1 - t.2))
      (h3 : Function.Exact (0 : K →ₗ[K] W) δ)
      (h4 : Function.Exact δ (0 : K →ₗ[K] K))
      (hF : ∀ v, r (F v) = r v) (hG : ∀ u, δ (G u) = δ u) :
      (∀ w : ℤ, ¬ OMA.S_mo_136175.purityTest q F G (-4) 3 w) ∧
      (∀ w : ℤ, ¬ OMA.S_mo_136175.purityTest q ((q ^ (2 : ℤ)) • G)
        ((q ^ (-2 : ℤ)) • F) 3 (-4) w) := by
  have rinj : ∀ a b, r a = r b → a = b := by
    intro a b hab
    have : r (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := (h1 (a - b)).mp this
    have : a - b = 0 := by rw [← hc]; rfl
    exact sub_eq_zero.mp this
  have dinj : ∀ a b, δ a = δ b → a = b := by
    intro a b hab
    have : δ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := (h3 (a - b)).mp this
    have : a - b = 0 := by rw [← hc]; rfl
    exact sub_eq_zero.mp this
  obtain ⟨v, hv⟩ : ∃ v, r v = ((1 : K), (1 : K)) := (h2 _).mp (by simp)
  obtain ⟨u, hu⟩ : ∃ u, δ u = (1 : K) := (h4 _).mp (by simp)
  have v0 : v ≠ 0 := by
    rintro rfl; simp [Prod.ext_iff] at hv
  have u0 : u ≠ 0 := by
    rintro rfl; simp at hu
  have Fv : F v = v := rinj _ _ (hF v)
  have Gu : G u = u := dinj _ _ (hG u)
  constructor
  · rintro w ⟨hA, hB⟩
    have a := hA 0 v v0 (by simp [Fv])
    have b := hB 0 u u0 (by simp [Gu])
    omega
  · rintro w ⟨hA, hB⟩
    have a := hA 2 u u0 (by simp [Gu])
    have b := hB (-2) v v0 (by simp [Fv])
    omega

end OMA.X279w1A

theorem OMA.solution : type_of% @OMA.S_mo_136175.main :=
  ⟨OMA.X279w1A.part1, OMA.X279w1A.part2⟩
