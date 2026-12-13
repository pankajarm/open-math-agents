import OMAStatements.S_mo_206747
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w5B

theorem part1 (N : ℕ) (ν : EuclideanSpace ℝ (Fin (N + 1))) (hν : ‖ν‖ = 1) :
    ∃ Φ : ((Submodule.span ℝ {ν})ᗮ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)),
        (∀ (v : (Submodule.span ℝ {ν})ᗮ) (t : ℝ),
          Φ (v, t) = (v : EuclideanSpace ℝ (Fin (N + 1))) + t • ν) ∧
        (∀ x : EuclideanSpace ℝ (Fin (N + 1)),
          (Φ.symm x).2 = inner ℝ x ν ∧
          ((Φ.symm x).1 : EuclideanSpace ℝ (Fin (N + 1))) = x - (inner ℝ x ν) • ν) := by
  have hνν : inner ℝ ν ν = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hmem : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      x - (inner ℝ x ν) • ν ∈ (Submodule.span ℝ {ν})ᗮ := by
    intro x
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_right, inner_smul_right, hνν, real_inner_comm]
    ring
  have hperp : ∀ v : (Submodule.span ℝ {ν})ᗮ,
      inner ℝ (v : EuclideanSpace ℝ (Fin (N + 1))) ν = 0 := by
    intro v
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 v.2
  let Φ : ((Submodule.span ℝ {ν})ᗮ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    { toFun := fun p => (p.1 : EuclideanSpace ℝ (Fin (N + 1))) + p.2 • ν
      map_add' := by
        rintro ⟨v, t⟩ ⟨w, s⟩
        simp only [Prod.mk_add_mk, Submodule.coe_add, add_smul]
        abel
      map_smul' := by
        rintro c ⟨v, t⟩
        simp only [Prod.smul_mk, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, smul_add,
          mul_smul]
      invFun := fun x => (⟨x - (inner ℝ x ν) • ν, hmem x⟩, inner ℝ x ν)
      left_inv := by
        rintro ⟨v, t⟩
        have h1 : inner ℝ ((v : EuclideanSpace ℝ (Fin (N + 1))) + t • ν) ν = t := by
          rw [inner_add_left, inner_smul_left, hperp v, hνν]
          simp
        simp only [h1]
        ext
        · simp
        · rfl
      right_inv := by
        intro x
        simp }
  refine ⟨Φ, fun v t => rfl, fun x => ⟨rfl, rfl⟩⟩

theorem part2 (B G P : Type) [Group B] [Group G] [Group P]
    (ι : B ≃* G) (i₁ i₂ : G →* P)
    (hc : i₁.comp ι.toMonoidHom = i₂.comp ι.toMonoidHom)
    (hu : ∀ (H : Type) [Group H] (f₁ f₂ : G →* H),
        f₁.comp ι.toMonoidHom = f₂.comp ι.toMonoidHom →
        ∃! φ : P →* H, φ.comp i₁ = f₁ ∧ φ.comp i₂ = f₂) :
    i₁ = i₂ ∧ ∃ e : P ≃* G, e.symm.toMonoidHom = i₁ := by
  have h12 : i₁ = i₂ := by
    ext g
    have := DFunLike.congr_fun hc (ι.symm g)
    simpa using this
  refine ⟨h12, ?_⟩
  obtain ⟨φ, ⟨hφ1, _⟩, _⟩ := hu G (MonoidHom.id G) (MonoidHom.id G) rfl
  obtain ⟨ψ, _, huniq⟩ := hu P i₁ i₁ rfl
  have ha : i₁.comp φ = ψ := huniq _ ⟨by rw [MonoidHom.comp_assoc, hφ1]; rfl,
    by rw [MonoidHom.comp_assoc, ← h12, hφ1]; rfl⟩
  have hb : MonoidHom.id P = ψ := huniq _ ⟨by ext; rfl, by rw [← h12]; ext; rfl⟩
  have h2 : i₁.comp φ = MonoidHom.id P := ha.trans hb.symm
  exact ⟨φ.toMulEquiv i₁ h2 hφ1, rfl⟩

theorem solB : type_of% @OMA.S_mo_206747.main := by
  refine ⟨fun N ν hν => part1 N ν hν, ?_⟩
  intro B G P _ _ _ ι i₁ i₂ hc hu
  exact part2 B G P ι i₁ i₂ hc hu

end OMA.X199w5B

theorem OMA.solution : type_of% @OMA.S_mo_206747.main := OMA.X199w5B.solB
