import OMAStatements.S_mo_187697_c2
import Mathlib

namespace P_mo_187697


instance cpt (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  apply isCompact_iff_compactSpace.1
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0:ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := Fin n → Fin n → ℂ) hK ?_ ?_
  · have : ((Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) =
        {A | star A * A = 1} ∩ {A | A * star A = 1} := by
      ext A; exact Unitary.mem_iff
    change IsClosed (X := Matrix (Fin n) (Fin n) ℂ) _
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  · intro A hA i _ j _
    simpa using entry_norm_bound_of_unitary hA i j

theorem close_one {n : ℕ} (p : ℕ) (hp : 0 < p) :
    ∃ U : Set (Matrix.unitaryGroup (Fin n) ℂ), IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U, g ^ p = 1 → g = 1 := by
  have hc : Continuous fun g : Matrix.unitaryGroup (Fin n) ℂ =>
      (∑ k ∈ Finset.range p, (g : Matrix (Fin n) (Fin n) ℂ) ^ k).det := by
    fun_prop
  refine ⟨_, isOpen_compl_singleton.preimage hc (t := {0}ᶜ), ?_, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, OneMemClass.coe_one, one_pow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast hp.ne')
  · intro g hg h
    have h1 := geom_sum_mul (g : Matrix (Fin n) (Fin n) ℂ) p
    have h2 : (g : Matrix (Fin n) (Fin n) ℂ) ^ p = 1 := by
      rw [← SubmonoidClass.coe_pow, h]; rfl
    rw [h2, sub_self] at h1
    have h4 : (g : Matrix (Fin n) (Fin n) ℂ) - 1 = 0 := by
      have hu : IsUnit (∑ k ∈ Finset.range p, (g : Matrix (Fin n) (Fin n) ℂ) ^ k) := by
        rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.2 hg
      exact (hu.mul_right_eq_zero).1 h1
    exact Subtype.ext (sub_eq_zero.1 h4)

theorem fin_range {n : ℕ} (p : ℕ) (hp : 0 < p) (S : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hS : ∀ g ∈ S, g ^ p = 1) : Finite S := by
  obtain ⟨U, hU, h1, hU2⟩ := close_one (n := n) p hp
  have hd : DiscreteTopology S := by
    apply discreteTopology_of_isOpen_singleton_one
    have : ({1} : Set S) = (Subtype.val) ⁻¹' U := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact h1
      · intro hx; exact Subtype.ext (hU2 _ hx (hS _ x.2))
    rw [this]; exact hU.preimage continuous_subtype_val
  have hc : IsClosed (S : Set (Matrix.unitaryGroup (Fin n) ℂ)) := Subgroup.isClosed_of_discrete
  have : CompactSpace S := isCompact_iff_compactSpace.1 hc.isCompact
  exact finite_of_compact_of_discrete

theorem expo {G : Type} [Group G] [Infinite G] (p : ℕ) (hp : p.Prime)
    (hG : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) (g : G) : g ^ p = 1 := by
  by_cases h0 : g = 1
  · simp [h0]
  have hb : Subgroup.zpowers g ≠ ⊥ := by simpa using h0
  by_cases ht : Subgroup.zpowers g = ⊤
  · exfalso
    have hinf : Infinite (Subgroup.zpowers g) := by
      rw [ht]; exact (Subgroup.topEquiv (G := G)).toEquiv.infinite_iff.2 inferInstance
    have ho : ¬ IsOfFinOrder g := by
      exact infinite_zpowers.1 (Set.infinite_coe_iff.1 hinf)
    have ho2 : ¬ IsOfFinOrder (g ^ 2) := by
      rw [isOfFinOrder_pow]; simp [ho]
    have hi2 : (Subgroup.zpowers (g^2) : Set G).Infinite := infinite_zpowers.2 ho2
    have hb2 : Subgroup.zpowers (g^2) ≠ ⊥ := by
      intro h; rw [h] at hi2; simp at hi2
    have ht2 : Subgroup.zpowers (g^2) ≠ ⊤ := by
      intro h
      have : g ∈ Subgroup.zpowers (g^2) := by rw [h]; trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
      have h5 : g ^ (2 * k) = g ^ (1:ℤ) := by rw [_root_.zpow_mul]; simpa using hk
      have := injective_zpow_iff_not_isOfFinOrder.2 ho h5
      omega
    have := hG _ hb2 ht2
    have hf : Finite (Subgroup.zpowers (g^2)) := Nat.finite_of_card_ne_zero (by rw [this]; exact hp.ne_zero)
    exact hi2 (Set.toFinite _)
  · have := hG _ hb ht
    rw [Nat.card_zpowers] at this
    rw [← this]; exact pow_orderOf_eq_one g

theorem X0 : ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Infinite G],
    (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) →
    ∀ (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (g : G), ρ g = 1 := by
  intro p hp G _ _ hG n ρ g
  have hf : Finite ρ.range := fin_range p hp.pos _ (by
    rintro _ ⟨x, rfl⟩; rw [← map_pow, expo p hp hG, map_one])
  have hk : Infinite ρ.ker := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have : Finite (G ⧸ ρ.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).symm.toEquiv
    have : Finite G := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := ρ.ker)).symm
    exact not_finite G
  have : ρ.ker = ⊤ := by
    by_contra ht
    have hb : ρ.ker ≠ ⊥ := by
      intro h; rw [h] at hk; exact not_finite (⊥ : Subgroup G)
    have h1 := hG _ hb ht
    rw [Nat.card_eq_zero_of_infinite] at h1
    exact hp.ne_zero h1.symm
  have hg : g ∈ ρ.ker := by rw [this]; trivial
  exact hg

theorem T : (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Infinite G],
      (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) →
      ∀ (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (g : G), ρ g = 1) ∧
    (∀ (m : ℕ), 0 < m → ∀ (G : Type) [Group G], (∀ g : G, g ^ m = 1) →
      ∀ (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ), Finite ρ.range) := by
  refine ⟨X0, ?_⟩
  intro m hm G _ hG n ρ
  exact fin_range m hm _ (by rintro _ ⟨x, rfl⟩; rw [← map_pow, hG, map_one])

end P_mo_187697

theorem OMA.solution : type_of% @OMA.S_mo_187697_c2.main := P_mo_187697.T
