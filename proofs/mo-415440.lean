import OMAStatements.S_mo_415440
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    refine ⟨?_, ?_⟩
    · show commutator P = ⊤ ↔ Subsingleton (P ⧸ commutator P)
      rw [QuotientGroup.subsingleton_iff]
    · intro h A _ φ
      ext x
      have hx : x ∈ commutator P := by rw [h]; exact Subgroup.mem_top x
      have := Abelianization.commutator_subset_ker φ hx
      simpa using this
  · intro P G Q H _ _ _ _ i q hiq α
    ext p
    have : i p ∈ q.ker := by rw [← hiq]; exact ⟨p, rfl⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply]
    rw [MonoidHom.mem_ker] at this
    rw [this, map_one]
  · intro P G Q _ _ _ i q hi hiq
    exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hiq)⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      e1 e2 e3 e1' e2' e3' c1 c2 c3 c4 hα hβ hδ hε
    have C1 : ∀ a, β (f₁ a) = f₂ (α a) := fun a => DFunLike.congr_fun c1 a
    have C2 : ∀ b, γ (g₁ b) = g₂ (β b) := fun b => DFunLike.congr_fun c2 b
    have C3 : ∀ c, δ (h₁ c) = h₂ (γ c) := fun c => DFunLike.congr_fun c3 c
    have C4 : ∀ d, ε (k₁ d) = k₂ (δ d) := fun d => DFunLike.congr_fun c4 d
    -- exactness helpers
    have ex1 : ∀ b, g₁ b = 1 ↔ ∃ a, f₁ a = b := by
      intro b; rw [← MonoidHom.mem_ker, ← e1]; rfl
    have ex2 : ∀ c, h₁ c = 1 ↔ ∃ b, g₁ b = c := by
      intro c; rw [← MonoidHom.mem_ker, ← e2]; rfl
    have ex3 : ∀ d, k₁ d = 1 ↔ ∃ c, h₁ c = d := by
      intro d; rw [← MonoidHom.mem_ker, ← e3]; rfl
    have ex1' : ∀ b, g₂ b = 1 ↔ ∃ a, f₂ a = b := by
      intro b; rw [← MonoidHom.mem_ker, ← e1']; rfl
    have ex2' : ∀ c, h₂ c = 1 ↔ ∃ b, g₂ b = c := by
      intro c; rw [← MonoidHom.mem_ker, ← e2']; rfl
    have ex3' : ∀ d, k₂ d = 1 ↔ ∃ c, h₂ c = d := by
      intro d; rw [← MonoidHom.mem_ker, ← e3']; rfl
    refine ⟨?_, ?_⟩
    · -- injectivity
      rw [injective_iff_map_eq_one]
      intro c hc
      have h1 : h₁ c = 1 := by
        apply hδ.1
        rw [C3, hc, map_one, map_one]
      obtain ⟨b, rfl⟩ := (ex2 c).1 h1
      have h2 : g₂ (β b) = 1 := by rw [← C2, hc]
      obtain ⟨a₂, ha₂⟩ := (ex1' _).1 h2
      obtain ⟨a₁, rfl⟩ := hα a₂
      have : f₁ a₁ = b := by
        apply hβ.1
        rw [C1, ha₂]
      rw [← this]
      exact (ex1 _).2 ⟨a₁, rfl⟩
    · -- surjectivity
      intro c₂
      obtain ⟨d₁, hd₁⟩ := hδ.2 (h₂ c₂)
      have hk : k₁ d₁ = 1 := by
        apply hε
        rw [C4, hd₁, map_one]
        exact (ex3' _).2 ⟨c₂, rfl⟩
      obtain ⟨c₁, rfl⟩ := (ex3 _).1 hk
      have hh : h₂ ((γ c₁)⁻¹ * c₂) = 1 := by
        rw [map_mul, map_inv, ← C3, hd₁, inv_mul_cancel]
      obtain ⟨b₂, hb₂⟩ := (ex2' _).1 hh
      obtain ⟨b₁, rfl⟩ := hβ.2 b₂
      refine ⟨c₁ * g₁ b₁, ?_⟩
      rw [map_mul, C2, hb₂, mul_inv_cancel_left]
