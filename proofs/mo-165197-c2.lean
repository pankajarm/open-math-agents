import OMAStatements.S_mo_165197_c2
import Mathlib

namespace P_mo_165197

open OMA.S_mo_165197_c2

theorem sesymm {G V W : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ G V} {σ : Representation ℝ G W} (h : SphereEquiv ρ σ) : SphereEquiv σ ρ := by
  obtain ⟨f, f', A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨f', f, B, A, h2, h1, h4, h3, h6, h5, h8, h7, h10, h9⟩

theorem ray {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (v : V) (hv : v ≠ 0) :
    IsPreconnected (insert (OnePoint.infty) (Set.range fun t : ℝ => ((t • v : V) : OnePoint V))) := by
  have hc : Continuous fun t : ℝ => ((t • v : V) : OnePoint V) := OnePoint.continuous_coe.comp (by fun_prop)
  refine (isPreconnected_range hc).subset_closure (Set.subset_insert _ _) ?_
  refine Set.insert_subset ?_ subset_closure
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have ht : Filter.Tendsto (fun t : ℝ => t • v) Filter.atTop (Filter.coclosedCompact V) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul]
    exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.2 hv) tendsto_norm_atTop_atTop
  exact mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp ht) (Filter.Eventually.of_forall fun t => ⟨t, rfl⟩)

theorem half {G V W : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ G V} {σ : Representation ℝ G W} (h : SphereEquiv ρ σ) (H : Set G)
    (hv : ∃ v ≠ 0, ∀ g ∈ H, ρ g v = v) : ∃ w ≠ 0, ∀ g ∈ H, σ g w = w := by
  obtain ⟨f, f', A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  by_contra hw
  push Not at hw
  obtain ⟨v, hv0, hv⟩ := hv
  let P : Set (OnePoint W) := {OnePoint.infty, ((0 : W) : OnePoint W)}
  have hP : ∀ y : OnePoint W, (∀ g ∈ H, act σ g y = y) → y ∈ P := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w =>
      right
      by_contra h0
      have h0 : w ≠ 0 := fun e => h0 (by rw [e]; rfl)
      obtain ⟨g, hg, hne⟩ := hw w h0
      exact hne (OnePoint.coe_injective (hy g hg))
  have Pc : ∀ S : Set (OnePoint W), S ⊆ P → IsPreconnected S → S.Subsingleton := by
    intro S hS hc
    by_contra hn
    rw [Set.not_subsingleton_iff] at hn
    exact hc.infinite_of_nontrivial hn ((Set.toFinite P).subset hS)
  have fixf : ∀ x : OnePoint V, (∀ g ∈ H, act ρ g x = x) → f x = f OnePoint.infty := by
    have line : ∀ u : V, u ≠ 0 → (∀ g ∈ H, ρ g u = u) → ∀ t : ℝ, f ((t • u : V) : OnePoint V) = f OnePoint.infty := by
      intro u hu0 hu t
      refine Pc _ ?_ ((ray u hu0).image f h1.continuousOn) ⟨_, Or.inr ⟨t, rfl⟩, rfl⟩ ⟨_, Or.inl rfl, rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      apply hP
      intro g hg
      rw [← h5]
      congr 1
      rcases hx with rfl | ⟨t, rfl⟩
      · rfl
      · change ((ρ g (t • u) : V) : OnePoint V) = _
        rw [map_smul, hu g hg]
    intro x hx
    induction x using OnePoint.rec with
    | infty => rfl
    | coe u =>
      by_cases hu : u = 0
      · have := line v hv0 hv 0
        rw [zero_smul] at this
        rw [hu]; exact this
      · have := line u hu (fun g hg => OnePoint.coe_injective (hx g hg)) 1
        rwa [one_smul] at this
  have ends : ∀ y ∈ P, f (f' y) = y := by
    intro y hy
    have hyf : ∀ g, act σ g y = y := by
      intro g
      rcases hy with rfl | rfl
      · rfl
      · change ((σ g 0 : W) : OnePoint W) = _
        rw [map_zero]
    rw [← (h10 y).1]
    conv_rhs => rw [← (h10 y).2]
    refine Pc (Set.range fun t : unitInterval => B (t, y)) ?_ (isPreconnected_range (by fun_prop)) ⟨0, rfl⟩ ⟨1, rfl⟩
    rintro _ ⟨t, rfl⟩
    apply hP
    intro g _
    change act σ g (B (t, y)) = B (t, y)
    rw [← h8, hyf]
  have cst : ∀ y ∈ P, y = f OnePoint.infty := by
    intro y hy
    rw [← ends y hy]
    apply fixf
    intro g _
    rw [← h6]
    congr 1
    rcases hy with rfl | rfl
    · rfl
    · change ((σ g 0 : W) : OnePoint W) = _
      rw [map_zero]
  have := (cst _ (Or.inl rfl)).trans (cst _ (Or.inr rfl)).symm
  exact OnePoint.infty_ne_coe _ this

theorem dvdOf {a b : ℤ} (h : ∀ z : Circle, z ^ a = 1 → z ^ b = 1) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    have := h (Circle.exp 1) (by simp)
    rw [← Circle.exp_zsmul, Circle.exp_eq_one] at this
    obtain ⟨m, hm⟩ := this
    rw [zero_dvd_iff]
    by_contra hb
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hb hm
    have : Real.pi = ((b / (2 * m) : ℚ) : ℝ) := by
      have : (m:ℝ) ≠ 0 := by exact_mod_cast hm0
      push_cast; field_simp; simp at hm; linarith
    exact irrational_pi ⟨_, this.symm⟩
  · have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    have := h (Circle.exp (2 * Real.pi / a)) (by
      rw [← Circle.exp_zsmul, Circle.exp_eq_one]; exact ⟨1, by simp; field_simp⟩)
    rw [← Circle.exp_zsmul, Circle.exp_eq_one] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    have hp := Real.pi_ne_zero
    simp at hm
    field_simp at hm
    have : (b:ℝ) = a * m := by nlinarith [hm]
    exact_mod_cast this

theorem wtdvd {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) (h : SphereEquiv (wt a) (wt b)) (i : Fin r) : ∃ j, a i ∣ b j := by
  obtain ⟨w, hw0, hw⟩ := half h {z | z ^ a i = 1} ⟨Pi.single i 1, by simp, by
    intro z hz
    ext j
    change ((z ^ a j : Circle) : ℂ) * (Pi.single i 1 : Fin r → ℂ) j = _
    by_cases hj : j = i
    · subst hj; rw [show z ^ a j = 1 from hz]; simp
    · simp [hj]⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  refine ⟨j, dvdOf fun z hz => ?_⟩
  have := congrFun (hw z hz) j
  change ((z ^ b j : Circle) : ℂ) * w j = w j at this
  exact Circle.ext (by simpa using (mul_eq_right₀ hj).1 this)

theorem T :
    (∀ (G V W : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (ρ : Representation ℝ G V) (σ : Representation ℝ G W), SphereEquiv ρ σ →
      ∀ H : Subgroup G, (∃ v ≠ 0, ∀ g ∈ H, ρ g v = v) ↔ ∃ w ≠ 0, ∀ g ∈ H, σ g w = w) ∧
    (∀ (r s : ℕ) (a : Fin r → ℤ) (b : Fin s → ℤ), SphereEquiv (wt a) (wt b) →
      (∀ i, ∃ j, a i ∣ b j) ∧ ∀ j, ∃ i, b j ∣ a i) ∧
    (∀ a b : Fin 1 → ℤ, SphereEquiv (wt a) (wt b) →
      ∃ T : (Fin 1 → ℂ) ≃ₗ[ℝ] (Fin 1 → ℂ), (∀ v, ‖T v‖ = ‖v‖) ∧ ∀ z v, T (wt a z v) = wt b z (T v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G V W _ _ _ _ _ _ _ ρ σ h H
    exact ⟨half h (H : Set G), half (sesymm h) (H : Set G)⟩
  · intro r s a b h
    exact ⟨wtdvd a b h, wtdvd b a (sesymm h)⟩
  · intro a b h
    obtain ⟨j, hj⟩ := wtdvd a b h 0
    obtain ⟨i, hi⟩ := wtdvd b a (sesymm h) 0
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases Int.natAbs_eq_natAbs_iff.1 (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 hj) (Int.natAbs_dvd_natAbs.2 hi)) with e | e
    · refine ⟨LinearEquiv.refl ℝ _, fun _ => rfl, fun z v => ?_⟩
      have : a = b := by ext i; rw [Subsingleton.elim i 0, e]
      rw [this]; rfl
    · refine ⟨LinearEquiv.piCongrRight fun _ => Complex.conjAe.toLinearEquiv, fun v => ?_, fun z v => ?_⟩
      · simp [Pi.norm_def]
      · ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        change (starRingEnd ℂ) (((z ^ a 0 : Circle) : ℂ) * v 0) = ((z ^ b 0 : Circle) : ℂ) * (starRingEnd ℂ) (v 0)
        rw [map_mul, e, zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]

end P_mo_165197

theorem OMA.solution : type_of% @OMA.S_mo_165197_c2.main := P_mo_165197.T
