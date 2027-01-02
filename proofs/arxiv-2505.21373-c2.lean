import OMAStatements.S_arxiv_2505_21373_c2
import Mathlib

namespace TorusTqft

open Matrix MatrixGroups OMA.S_arxiv_2505_21373_c2

lemma rel : ModularGroup.S ^ 2 = (ModularGroup.S * ModularGroup.T) ^ 3 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T]
  decide

lemma rel2 : ModularGroup.S ^ 4 = 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow, ModularGroup.coe_S]
  decide

/-- every linear character of `SL(2, ℤ)` has order dividing 12 -/
lemma char12 (χ : SL(2, ℤ) →* ℂˣ) (A : SL(2, ℤ)) : χ A ^ 12 = 1 := by
  have h1 : χ ModularGroup.S ^ 4 = 1 := by rw [← map_pow, rel2, map_one]
  have h2 : χ ModularGroup.S ^ 2 = χ ModularGroup.S ^ 3 * χ ModularGroup.T ^ 3 := by
    rw [← map_pow, rel, map_pow, map_mul, mul_pow]
  have h3 : χ ModularGroup.S * χ ModularGroup.T ^ 3 = 1 := by
    have : χ ModularGroup.S ^ 2 * (χ ModularGroup.S * χ ModularGroup.T ^ 3) = χ ModularGroup.S ^ 2 * 1 := by
      rw [mul_one, ← mul_assoc, ← pow_succ]; exact h2.symm
    exact mul_left_cancel this
  have hT : χ ModularGroup.T ^ 12 = 1 := by
    have := congrArg (· ^ 4) h3
    simpa [mul_pow, h1, ← pow_mul] using this
  have hS : χ ModularGroup.S ^ 12 = 1 := by
    rw [show 12 = 4 * 3 by norm_num, pow_mul, h1, one_pow]
  let ψ : SL(2, ℤ) →* ℂˣ := (powMonoidHom 12).comp χ
  have hker : (⊤ : Subgroup SL(2, ℤ)) ≤ ψ.ker := by
    rw [← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hS
    · exact hT
  exact hker (Subgroup.mem_top A)

lemma trace_inv2 (g : GL (Fin 2) ℂ) (h : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    trace ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [GeneralLinearGroup.coe_inv, inv_def, h]
  simp [adjugate_fin_two, trace_fin_two, add_comm]

lemma trace_inv1 (g : GL (Fin 1) ℂ) (h : (g : Matrix (Fin 1) (Fin 1) ℂ).det = 1) :
    trace ((g⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = trace (g : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [GeneralLinearGroup.coe_inv, inv_def, h]
  rw [det_fin_one] at h
  simp [adjugate_fin_one, trace_fin_one, h]

lemma inv_eq {n : ℕ} (hn : n ≤ 2) (ρ : SL(2, ℤ) →* GL (Fin n) ℂ) (A : SL(2, ℤ)) :
    bundleInvariant ρ (A ^ 12) = bundleInvariant ρ (A ^ 12)⁻¹ := by
  have hd : (ρ (A ^ 12) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    have := char12 (GeneralLinearGroup.det.comp ρ) A
    rw [← map_pow] at this
    exact congrArg Units.val this
  unfold bundleInvariant
  rw [map_inv]
  interval_cases n
  · simp [Matrix.trace]
  · exact (trace_inv1 _ hd).symm
  · exact (trace_inv2 _ hd).symm

lemma not_same (k : ℤ) (hk : k ≠ 0) : ¬ SameBundle (ModularGroup.T ^ k) (ModularGroup.T ^ (-k)) := by
  rintro ⟨C, h | h⟩
  · have h' : ModularGroup.T ^ (-k) * C = C * ModularGroup.T ^ k := by rw [h]; group
    have hm := congrArg (fun M : SL(2, ℤ) => (M : Matrix (Fin 2) (Fin 2) ℤ)) h'
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow] at hm
    have hdet := C.det_coe
    rw [det_fin_two] at hdet
    have e1 := congrFun (congrFun hm 0) 0
    have e2 := congrFun (congrFun hm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    have c0 : C 1 0 = 0 := by
      rcases e1 with h | h
      · exact absurd h hk
      · exact h
    have e3 : k * (C 1 1 + C 0 0) = 0 := by linarith
    have e4 : C 1 1 = - C 0 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd h hk
      · linarith
    rw [c0, e4] at hdet
    nlinarith [mul_self_nonneg (C 0 0)]
  · have hi : ((ModularGroup.T ^ k)⁻¹ : SL(2, ℤ)) = ModularGroup.T ^ (-k) := by group
    rw [hi] at h
    have h' : (↑(ModularGroup.T ^ (-k)) : Matrix (Fin 2) (Fin 2) ℤ) * (C : Matrix (Fin 2) (Fin 2) ℤ) =
        (C : Matrix (Fin 2) (Fin 2) ℤ) * (OMA.S_arxiv_2505_21373_c2.J * (↑(ModularGroup.T ^ (-k)) : Matrix (Fin 2) (Fin 2) ℤ) * OMA.S_arxiv_2505_21373_c2.J) := by
      have h5 := congrArg (fun M => M * (C : Matrix (Fin 2) (Fin 2) ℤ)) h
      rw [h5, Matrix.mul_assoc _ _ (C : Matrix (Fin 2) (Fin 2) ℤ), ← Matrix.SpecialLinearGroup.coe_mul C⁻¹ C,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    rw [ModularGroup.coe_T_zpow] at h'
    have hdet := C.det_coe
    rw [det_fin_two] at hdet
    have e1 := congrFun (congrFun h' 0) 0
    have e2 := congrFun (congrFun h' 0) 1
    have e3 := congrFun (congrFun h' 1) 0
    simp [OMA.S_arxiv_2505_21373_c2.J, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
    have hcb : C 1 0 = C 0 1 := mul_left_cancel₀ hk (by linarith)
    have hd0 : C 1 1 = 0 := by
      rcases e2 with h | h
      · exact absurd h hk
      · exact h
    rw [hcb, hd0] at hdet
    nlinarith [mul_self_nonneg (C 0 1)]

end TorusTqft

open TorusTqft OMA.S_arxiv_2505_21373_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373_c2.main := by
  intro n hn ρ
  have h2 : ∀ m : ℤ, m ≠ 0 → ¬ SameBundle (ModularGroup.T ^ (12 * m)) (ModularGroup.T ^ (-(12 * m))) :=
    fun m hm => not_same _ (by omega)
  refine ⟨inv_eq hn ρ, h2, fun h => h2 1 one_ne_zero (h _ _ ?_)⟩
  have := inv_eq hn ρ ModularGroup.T
  rw [← zpow_natCast, ← zpow_neg] at this
  simpa using this
