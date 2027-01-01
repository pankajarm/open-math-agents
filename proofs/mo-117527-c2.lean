import OMAStatements.S_mo_117527_c2
import Mathlib

namespace MO117527C2

open Set Classical

variable {Γ : Type}

/-- Unit vector. -/
noncomputable def e (γ : Γ) : lp (fun _ : Γ => ℝ) ⊤ := lp.single ⊤ γ (1 : ℝ)

lemma e_norm (γ : Γ) : ‖e γ‖ = 1 := by
  rw [e, lp.norm_single (by simp)]; simp

lemma e_apply (γ j : Γ) : (e γ : Γ → ℝ) j = if j = γ then 1 else 0 := by
  rw [e, lp.single_apply]
  by_cases h : j = γ
  · subst h; simp
  · simp [h]

/-- For a bounded functional, few unit vectors have large values. -/
lemma finite_large (φ : lp (fun _ : Γ => ℝ) ⊤ →L[ℝ] ℝ) (m : ℕ) :
    {γ | 1 / ((m : ℝ) + 1) < |φ (e γ)|}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (‖φ‖ * ((m : ℝ) + 1))
  obtain ⟨F, hFs, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf n
  classical
  let s : Γ → ℝ := fun γ => if 0 ≤ φ (e γ) then 1 else -1
  have hs : ∀ γ, s γ * φ (e γ) = |φ (e γ)| := by
    intro γ
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hs1 : ∀ γ, |s γ| ≤ 1 := by
    intro γ; simp only [s]; split_ifs <;> simp
  let x : lp (fun _ : Γ => ℝ) ⊤ := ∑ γ ∈ F, s γ • e γ
  have hx : ‖x‖ ≤ 1 := by
    apply lp.norm_le_of_forall_le zero_le_one
    intro j
    simp only [x, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Real.norm_eq_abs]
    split_ifs
    · exact hs1 j
    · simp
  have hφx : φ x = ∑ γ ∈ F, |φ (e γ)| := by
    simp only [x, map_sum, map_smul, smul_eq_mul, hs]
  have hle : φ x ≤ ‖φ‖ := by
    calc φ x ≤ |φ x| := le_abs_self _
      _ = ‖φ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  have hlow : (n : ℝ) * (1 / ((m : ℝ) + 1)) ≤ φ x := by
    rw [hφx]
    have : ∑ γ ∈ F, (1 / ((m : ℝ) + 1)) ≤ ∑ γ ∈ F, |φ (e γ)| :=
      Finset.sum_le_sum fun γ hγ => (hFs hγ).le
    simpa [hFc] using this
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have : (n : ℝ) ≤ ‖φ‖ * ((m : ℝ) + 1) := by
    have := hlow.trans hle
    rw [mul_one_div, div_le_iff₀ hm] at this
    exact this
  linarith

lemma countable_ne (φ : lp (fun _ : Γ => ℝ) ⊤ →L[ℝ] ℝ) : {γ | φ (e γ) ≠ 0}.Countable := by
  have : {γ | φ (e γ) ≠ 0} ⊆ ⋃ m : ℕ, {γ | 1 / ((m : ℝ) + 1) < |φ (e γ)|} := by
    intro γ hγ
    have hpos : 0 < |φ (e γ)| := abs_pos.mpr hγ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨m, hm⟩
  exact (countable_iUnion fun m => (finite_large φ m).countable).mono this

/-- Coordinate functional of `ℓ_∞`. -/
noncomputable def coord (n : ℕ) : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => (y : ℕ → ℝ) n
      map_add' := fun y z => by simp
      map_smul' := fun c y => by simp } 1
    (fun y => by
      simp only [one_mul]
      exact lp.norm_apply_le_norm (by simp) y n)

lemma general (hΓ : ¬ Countable Γ) (T : lp (fun _ : Γ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤) :
    ∃ γ, T (e γ) = 0 := by
  have hc : (⋃ n : ℕ, {γ | (coord n ∘L T) (e γ) ≠ 0}).Countable :=
    countable_iUnion fun n => countable_ne _
  have : ∃ γ, γ ∉ ⋃ n : ℕ, {γ | (coord n ∘L T) (e γ) ≠ 0} := by
    by_contra h
    push Not at h
    exact hΓ (Set.countable_univ_iff.mp (hc.mono fun γ _ => h γ))
  obtain ⟨γ, hγ⟩ := this
  refine ⟨γ, ?_⟩
  ext n
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hγ
  have := hγ n
  simp only [coord, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact this

end MO117527C2

open OMA.S_mo_117527_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_117527_c2.main := by
  rintro ⟨T, c, hc, hT⟩
  have hΓ : ¬ Countable Omega1 := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_out, not_le]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨γ, hγ⟩ := MO117527C2.general hΓ T
  have := hT (MO117527C2.e γ)
  rw [hγ, MO117527C2.e_norm] at this
  simp at this
  linarith
