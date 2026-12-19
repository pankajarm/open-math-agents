import OMAStatements.S_mo_338041
import Mathlib

open OMA.S_mo_338041
open scoped RealInnerProductSpace

lemma W45_curve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → E) (O : Set ℝ) (hO : IsOpen O) (h0 : (0:ℝ) ∈ O) (hγ : ContDiffOn ℝ 2 γ O)
    (hmax : IsLocalMax (fun t => ⟪γ t, γ t⟫) 0) :
    ⟪γ 0, deriv γ 0⟫ = 0 ∧ ⟪deriv γ 0, deriv γ 0⟫ + ⟪γ 0, deriv (deriv γ) 0⟫ ≤ 0 := by
  have hd : ∀ t ∈ O, HasDerivAt γ (deriv γ t) t := fun t ht =>
    ((hγ.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds ht)).hasDerivAt
  have hγ' : ContDiffOn ℝ 1 (deriv γ) O := hγ.deriv_of_isOpen hO (by norm_num)
  have hd2 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    ((hγ'.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds h0)).hasDerivAt
  set φ : ℝ → ℝ := fun t => ⟪γ t, γ t⟫ with hφ
  have hφd : ∀ t ∈ O, HasDerivAt φ (⟪γ t, deriv γ t⟫ + ⟪deriv γ t, γ t⟫) t := fun t ht =>
    (hd t ht).inner ℝ (hd t ht)
  have hφ0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have h1 : ⟪γ 0, deriv γ 0⟫ = 0 := by
    have := (hφd 0 h0).deriv
    rw [hφ0, real_inner_comm (γ 0) (deriv γ 0)] at this
    linarith
  refine ⟨h1, ?_⟩
  by_contra hcon
  replace hcon := not_le.mp hcon
  have hev : deriv φ =ᶠ[nhds 0] fun t => 2 * ⟪γ t, deriv γ t⟫ := by
    filter_upwards [hO.mem_nhds h0] with t ht
    rw [(hφd t ht).deriv, real_inner_comm (γ t) (deriv γ t)]
    ring
  have hψ : HasDerivAt (fun t => 2 * ⟪γ t, deriv γ t⟫)
      (2 * (⟪γ 0, deriv (deriv γ) 0⟫ + ⟪deriv γ 0, deriv γ 0⟫)) 0 :=
    ((hd 0 h0).inner ℝ hd2).const_mul 2
  have hdd : deriv (deriv φ) 0 = 2 * (⟪γ 0, deriv (deriv γ) 0⟫ + ⟪deriv γ 0, deriv γ 0⟫) := by
    rw [hev.deriv_eq]
    exact hψ.deriv
  have hmin : IsLocalMin φ 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; linarith) hφ0
      (hφd 0 h0).differentiableAt.continuousAt
  have hconst : φ =ᶠ[nhds 0] fun _ => φ 0 := by
    filter_upwards [hmin, hmax] with t ht1 ht2
    exact le_antisymm ht2 ht1
  have hz : deriv φ =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]
    simp
  have : deriv (deriv φ) 0 = 0 := by
    rw [hz.deriv_eq]
    simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  rintro ⟨s, hne, hs, hH⟩
  obtain ⟨p, hp, hmax⟩ := hs.exists_isMaxOn hne continuous_norm.continuousOn
  obtain ⟨U, V, X, hU, hU0, hV, hpV, hX0, -, hXU, hXc, -, hu1, hv1, huv, a, b, hab⟩ := hH p hp
  have key : ∀ g : ℝ → ℝ × ℝ, ContDiff ℝ 2 g → g 0 = (0, 0) →
      ⟪X (g 0), deriv (fun t => X (g t)) 0⟫ = 0 ∧
      ⟪deriv (fun t => X (g t)) 0, deriv (fun t => X (g t)) 0⟫ +
        ⟪X (g 0), deriv (deriv (fun t => X (g t))) 0⟫ ≤ 0 := by
    intro g hg hg0
    apply W45_curve (fun t => X (g t)) (g ⁻¹' U) (hU.preimage hg.continuous)
      (by simp [hg0, hU0]) (hXc.comp hg.contDiffOn (fun t ht => ht))
    have hev : ∀ᶠ t in nhds (0:ℝ), g t ∈ U :=
      hg.continuous.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hU.mem_nhds hU0)
    filter_upwards [hev] with t ht
    have hts : X (g t) ∈ s := by
      have : X (g t) ∈ X '' U := ⟨g t, ht, rfl⟩
      rw [hXU] at this
      exact this.1
    have h1 := hmax hts
    have h2 : ‖X (g t)‖ ≤ ‖X (g 0)‖ := by
      rw [hg0, hX0]
      exact h1
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have k1 := key (fun t => (t, 0)) (by fun_prop) rfl
  have k2 := key (fun t => (0, t)) (by fun_prop) rfl
  simp only [hX0] at k1 k2
  change ⟪p, deriv (firstCurve X) 0⟫ = 0 ∧ ⟪deriv (firstCurve X) 0, deriv (firstCurve X) 0⟫ +
      ⟪p, deriv (deriv (firstCurve X)) 0⟫ ≤ 0 at k1
  change ⟪p, deriv (secondCurve X) 0⟫ = 0 ∧ ⟪deriv (secondCurve X) 0, deriv (secondCurve X) 0⟫ +
      ⟪p, deriv (deriv (secondCurve X)) 0⟫ ≤ 0 at k2
  rw [real_inner_self_eq_norm_sq, hu1] at k1
  rw [real_inner_self_eq_norm_sq, hv1] at k2
  have hsum : ⟪p, deriv (deriv (firstCurve X)) 0 + deriv (deriv (secondCurve X)) 0⟫ = 0 := by
    rw [hab, inner_add_right, inner_smul_right, inner_smul_right, k1.1, k2.1]
    ring
  rw [inner_add_right] at hsum
  linarith [k1.2, k2.2]
