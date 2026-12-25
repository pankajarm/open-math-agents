import OMAStatements.S_mo_389978

namespace OMA.S_mo_389978_proof

open OMA.S_mo_389978

private lemma one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_map]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  · rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma coeff_prime_pow_eq {N : ℕ}
    {f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2}
    (h₁ : IsHeckeNormalized N f₁) (h₂ : IsHeckeNormalized N f₂)
    (hp_eq : ∀ p : ℕ, p.Prime → coeff N f₁ p = coeff N f₂ p)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    coeff N f₁ (p ^ r) = coeff N f₂ (p ^ r) := by
  by_cases hpN : p ∣ N
  · rw [h₁.2.2.2.2 p r hp hpN, h₂.2.2.2.2 p r hp hpN, hp_eq p hp]
  · induction r using Nat.strong_induction_on with
    | h r ih =>
      match r with
      | 0 =>
        rw [pow_zero, h₁.2.1, h₂.2.1]
      | 1 =>
        rw [pow_one]
        exact hp_eq p hp
      | s + 2 =>
        rw [h₁.2.2.2.1 p (s + 1) hp hpN (Nat.succ_pos s),
            h₂.2.2.2.1 p (s + 1) hp hpN (Nat.succ_pos s),
            Nat.add_sub_cancel s 1]
        rw [hp_eq p hp, ih (s + 1) (by omega), ih s (by omega)]

private lemma coeff_eq_of_prime_eq {N : ℕ}
    {f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2}
    (h₁ : IsHeckeNormalized N f₁) (h₂ : IsHeckeNormalized N f₂)
    (hp_eq : ∀ p : ℕ, p.Prime → coeff N f₁ p = coeff N f₂ p)
    (n : ℕ) :
    coeff N f₁ n = coeff N f₂ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h₁.1.trans h₂.1.symm
    | 1 => exact h₁.2.1.trans h₂.2.1.symm
    | k + 2 =>
      let n := k + 2
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let r := n.factorization p
      have hrpos : 1 ≤ r := (hp.dvd_iff_one_le_factorization hn0).mp hpdvd
      have hpr_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ r
      have hnm : p ^ r * m = n := Nat.mul_div_cancel' hpr_dvd
      have hcop : Nat.Coprime (p ^ r) m := (Nat.coprime_ordCompl hp hn0).pow_left r
      have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hnm
        exact hn0 hnm.symm
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ r * m := Nat.mul_lt_mul_of_pos_right hpr_gt1 hm_pos
          _ = n := hnm
      change coeff N f₁ n = coeff N f₂ n
      rw [← hnm, h₁.2.2.1 (p ^ r) m hcop, h₂.2.2.1 (p ^ r) m hcop]
      rw [coeff_prime_pow_eq h₁ h₂ hp_eq hp r, ih m hm_lt]

private lemma coe_eq_of_coeff_eq {N : ℕ}
    {f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2}
    (hcoeff : ∀ n : ℕ, coeff N f₁ n = coeff N f₂ n) :
    (f₁ : UpperHalfPlane → ℂ) = (f₂ : UpperHalfPlane → ℂ) := by
  have hΓ := one_mem_strictPeriods_Gamma0 N
  haveI : Fact (IsCusp OnePoint.infty
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  funext τ
  have h1 := UpperHalfPlane.hasSum_qExpansion (f := (f₁ : UpperHalfPlane → ℂ)) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f₁ hΓ)
    (ModularFormClass.holo f₁)
    (ModularFormClass.bdd_at_infty f₁) τ
  have h2 := UpperHalfPlane.hasSum_qExpansion (f := (f₂ : UpperHalfPlane → ℂ)) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f₂ hΓ)
    (ModularFormClass.holo f₂)
    (ModularFormClass.bdd_at_infty f₂) τ
  have hterm :
      (fun m : ℕ => (UpperHalfPlane.qExpansion 1 (f₁ : UpperHalfPlane → ℂ)).coeff m •
        Function.Periodic.qParam 1 τ ^ m) =
      (fun m : ℕ => (UpperHalfPlane.qExpansion 1 (f₂ : UpperHalfPlane → ℂ)).coeff m •
        Function.Periodic.qParam 1 τ ^ m) := by
    funext m
    congr 1
    exact hcoeff m
  rw [hterm] at h1
  exact h1.unique h2

private lemma trace_conj_eq (M A : GL (Fin 2) ℂ) :
    Matrix.trace (M * A * M⁻¹).val = Matrix.trace A.val := by
  have hval : (M * A * M⁻¹).val = M.val * A.val * M⁻¹.val := by
    simp
  have hinv : M⁻¹.val * M.val = 1 := M.inv_val
  rw [hval, Matrix.trace_mul_cycle, hinv, Matrix.one_mul]

private lemma main_proof :
    ∀ {G : Type*} [Group G] (N : ℕ) (μ : MeasureTheory.Measure UpperHalfPlane) (Frob : ℕ → G),
      ∃ extract : (G →* GL (Fin 2) ℂ) → ℝ,
        (∀ ρ₁ ρ₂, (∃ M : GL (Fin 2) ℂ, ∀ g, ρ₂ g = M * ρ₁ g * M⁻¹) →
          extract ρ₁ = extract ρ₂) ∧
        (∀ (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
           (ρ : G →* GL (Fin 2) ℂ),
          IsHeckeNormalized N f →
          (∀ p : ℕ, p.Prime → Matrix.trace (ρ (Frob p)).val = coeff N f p) →
          extract ρ = normalizedSupNorm μ f) := by
  classical
  intro G _ N μ Frob
  let P : (G →* GL (Fin 2) ℂ) →
      CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 → Prop :=
    fun ρ f => IsHeckeNormalized N f ∧
      ∀ p : ℕ, p.Prime → Matrix.trace (ρ (Frob p)).val = coeff N f p
  let extract : (G →* GL (Fin 2) ℂ) → ℝ := fun ρ =>
    if h : ∃ f, P ρ f then normalizedSupNorm μ ((Classical.choose h : CuspForm _ 2) : UpperHalfPlane → ℂ) else 0
  refine ⟨extract, ?_, ?_⟩
  · intro ρ₁ ρ₂ ⟨M, hM⟩
    have htr : ∀ g : G, Matrix.trace (ρ₂ g).val = Matrix.trace (ρ₁ g).val := fun g => by
      rw [hM g, trace_conj_eq]
    have hPiff : ∀ f, P ρ₁ f ↔ P ρ₂ f := fun f => by
      simp only [P, htr]
    have hex : (∃ f, P ρ₁ f) ↔ (∃ f, P ρ₂ f) := exists_congr hPiff
    dsimp only [extract]
    by_cases h1 : ∃ f, P ρ₁ f
    · have h2 : ∃ f, P ρ₂ f := hex.mp h1
      rw [dif_pos h1, dif_pos h2]
      let f₁ := Classical.choose h1
      let f₂ := Classical.choose h2
      have hf1 : P ρ₁ f₁ := Classical.choose_spec h1
      have hf2 : P ρ₂ f₂ := Classical.choose_spec h2
      have hp_eq : ∀ p : ℕ, p.Prime → coeff N f₁ p = coeff N f₂ p := by
        intro p hp
        rw [← hf1.2 p hp, ← htr (Frob p), hf2.2 p hp]
      have hcoe := coe_eq_of_coeff_eq (coeff_eq_of_prime_eq hf1.1 hf2.1 hp_eq)
      exact congrArg (normalizedSupNorm μ) hcoe
    · have h2 : ¬ ∃ f, P ρ₂ f := fun h => h1 (hex.mpr h)
      rw [dif_neg h1, dif_neg h2]
  · intro f ρ hf hρ
    have hex : ∃ f', P ρ f' := ⟨f, hf, hρ⟩
    dsimp only [extract]
    rw [dif_pos hex]
    let f' := Classical.choose hex
    have hf' : P ρ f' := Classical.choose_spec hex
    have hp_eq : ∀ p : ℕ, p.Prime → coeff N f' p = coeff N f p := by
      intro p hp
      rw [← hf'.2 p hp, hρ p hp]
    have hcoe := coe_eq_of_coeff_eq (coeff_eq_of_prime_eq hf'.1 hf hp_eq)
    exact congrArg (normalizedSupNorm μ) hcoe

end OMA.S_mo_389978_proof

theorem OMA.solution : type_of% @OMA.S_mo_389978.main :=
  @OMA.S_mo_389978_proof.main_proof
