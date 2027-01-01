import OMAStatements.S_mo_372201_c2
import Mathlib

namespace MarkedBundles372201

open OMA.S_mo_372201_c2

variable {Γ G : Type} [Group Γ] [Group G] {n : ℕ}

theorem rep_one {F : Fin n → Fin n → Γ → G} (hF : IsRep F) (i : Fin n) : F i i 1 = 1 := by
  have h := hF i i i 1 1
  rw [mul_one] at h
  have : F i i 1 * F i i 1 = F i i 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel this

theorem rep_formula {F : Fin (n + 1) → Fin (n + 1) → Γ → G} (hF : IsRep F) (i j : Fin (n + 1)) (γ : Γ) :
    F i j γ = F 0 j 1 * F 0 0 γ * (F 0 i 1)⁻¹ := by
  have h1 := hF 0 0 j 1 γ
  have h2 := hF 0 i j γ 1
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [← h1, h2]
  group

/-- The vertex representation at the base point. -/
def vertexHom {F : Fin (n + 1) → Fin (n + 1) → Γ → G} (hF : IsRep F) : Γ →* G where
  toFun γ := F 0 0 γ
  map_one' := rep_one hF 0
  map_mul' γ δ := hF 0 0 0 γ δ

def ofData (ρ : Γ →* G) (h : Fin (n + 1) → G) : Fin (n + 1) → Fin (n + 1) → Γ → G :=
  fun i j γ => h j * ρ γ * (h i)⁻¹

theorem ofData_isRep (ρ : Γ →* G) (h : Fin (n + 1) → G) : IsRep (ofData ρ h) := by
  intro i j k γ δ
  simp only [ofData, map_mul]
  group

theorem gauge_isRep (g : Fin n → G) {F : Fin n → Fin n → Γ → G} (hF : IsRep F) :
    IsRep (gauge g F) := by
  intro i j k γ δ
  simp only [OMA.S_mo_372201_c2.gauge, hF i j k γ δ]
  group

def equivData : {F : Fin (n + 1) → Fin (n + 1) → Γ → G // IsRep F} ≃
    (Γ →* G) × {h : Fin (n + 1) → G // h 0 = 1} where
  toFun F := (vertexHom F.2, ⟨fun j => F.1 0 j 1, rep_one F.2 0⟩)
  invFun p := ⟨ofData p.1 p.2.1, ofData_isRep p.1 p.2.1⟩
  left_inv F := by
    apply Subtype.ext
    funext i j γ
    simp only [ofData, vertexHom, MonoidHom.coe_mk, OneHom.coe_mk]
    exact (rep_formula F.2 i j γ).symm
  right_inv p := by
    obtain ⟨ρ, h, h0⟩ := p
    ext γ
    · simp [vertexHom, ofData, h0]
    · simp [ofData, h0]

end MarkedBundles372201

open MarkedBundles372201 in
theorem OMA.solution : type_of% @OMA.S_mo_372201_c2.main := by
  intro Γ G _ _ s
  refine ⟨⟨equivData, ?_⟩, ?_, ?_, ?_⟩
  · intro F i j γ
    refine ⟨rep_formula F.2 i j γ, rfl⟩
  · intro g F hF
    exact gauge_isRep g hF
  · intro F F' hF hF'
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g 0, fun γ => rfl⟩
    · rintro ⟨c, hc⟩
      refine ⟨fun i => F' 0 i 1 * c * (F 0 i 1)⁻¹, ?_⟩
      funext i j γ
      simp only [OMA.S_mo_372201_c2.gauge]
      rw [rep_formula hF i j γ, rep_formula hF' i j γ, hc γ]
      group
  · intro F hF
    refine ⟨?_, ?_⟩
    · intro i j hij γ x
      refine ⟨Function.update 1 j (x * (F i j γ)⁻¹), ?_⟩
      simp [OMA.S_mo_372201_c2.gauge, Function.update_of_ne hij]
    · intro i γ g
      exact ⟨⟨g i, (g i)⁻¹, by group, by group⟩ , by
        simp only [OMA.S_mo_372201_c2.gauge, SemiconjBy]
        group⟩
