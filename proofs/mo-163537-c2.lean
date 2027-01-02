import OMAStatements.S_mo_163537_c2
import Mathlib

namespace OMA.S_mo_163537_c2

theorem op_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) (i : Fin n) : op A x i = ∑ j, A i j * x j := by
  simp [op, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

theorem agree {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {x : Vec n} (h : ∀ i j, A i j ≠ B i j → x j = 0) :
    op B x = op A x := by
  ext i
  rw [op_apply, op_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : A i j = B i j
  · rw [hij]
  · rw [h i j hij, mul_zero, mul_zero]

theorem le_krylov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Vec n)) : V ≤ krylov A V :=
  le_trans (show V ≤ V.map (op A ^ 0) from fun v hv => ⟨v, hv, rfl⟩) (le_iSup (fun k : ℕ => V.map (op A ^ k)) 0)

theorem krylov_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Vec n)) :
    ∀ x ∈ krylov A V, op A x ∈ krylov A V := by
  have : krylov A V ≤ (krylov A V).comap (op A) := by
    refine iSup_le fun k => ?_
    rintro _ ⟨v, hv, rfl⟩
    refine le_iSup (fun k : ℕ => V.map (op A ^ k)) (k + 1) ⟨v, hv, ?_⟩
    rw [pow_succ']; rfl
  exact this

theorem krylov_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {V : Submodule ℝ (Vec n)} (h : ∀ v ∈ V, op A v ∈ V) :
    krylov A V = V := by
  refine le_antisymm (iSup_le fun k => ?_) (le_krylov A V)
  rintro _ ⟨v, hv, rfl⟩
  induction k with
  | zero => exact hv
  | succ k ih => rw [pow_succ']; exact h _ ih

theorem symm' {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) : (op B).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.2 hB

theorem resid {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) (x : Vec n) (t : ℝ) (hx : ‖x‖ = 1) :
    ∃ μ : ℝ, Module.End.HasEigenvalue (op B) μ ∧ |μ - t| ≤ ‖op B x - t • x‖ := by
  have hs := symm' hB
  have hn : Module.finrank ℝ (Vec n) = n := by simp
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, ‖op B x - t • x‖ < |hs.eigenvalues hn i - t| := fun i => hcon _ (hs.hasEigenvalue_eigenvalues hn i)
  let b := hs.eigenvectorBasis hn
  have h2 : ∀ i, inner ℝ (b i) (op B x - t • x) = (hs.eigenvalues hn i - t) * inner ℝ (b i) x := by
    intro i
    rw [inner_sub_right, ← hs, hs.apply_eigenvectorBasis, real_inner_smul_right, real_inner_smul_left]
    simp only [RCLike.ofReal_real_eq_id, id]
    change _ * inner ℝ (b i) x - _ = _
    ring
  have h3 := b.sum_sq_norm_inner_right (op B x - t • x)
  have h4 := b.sum_sq_norm_inner_right x
  rw [hx] at h4
  have h5 : ∀ i, ‖op B x - t • x‖ ^ 2 * ‖inner ℝ (b i) x‖ ^ 2 ≤ ‖inner ℝ (b i) (op B x - t • x)‖ ^ 2 := fun i => by
    rw [h2, norm_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h1 i).le 2) (sq_nonneg _)
  have h6 : ∃ i, inner ℝ (b i) x ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at h4
  obtain ⟨i, hi⟩ := h6
  have h7 : ‖op B x - t • x‖ ^ 2 * ‖inner ℝ (b i) x‖ ^ 2 < ‖inner ℝ (b i) (op B x - t • x)‖ ^ 2 := by
    rw [h2, norm_mul, mul_pow, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h1 i) (norm_nonneg _) two_ne_zero) (pow_pos (norm_pos_iff.2 hi) 2)
  have h8 := Finset.sum_lt_sum (fun i _ => h5 i) ⟨i, Finset.mem_univ i, h7⟩
  rw [← Finset.mul_sum, h3, h4] at h8
  linarith

theorem repair {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Vec n)) (S : Set (Fin n)) (t : ℝ)
    (hB : B.IsHermitian) (hS : ∀ i j, A i j ≠ B i j → j ∈ S)
    (hV : ∀ x ∈ Vᗮ, x ≠ 0 → ∀ μ : ℝ, op A x = μ • x → μ ≤ t) (μ : ℝ) (x : Vec n) (hμ : t < μ) (hx : op B x = μ • x) :
    x ∈ krylov B (V ⊔ coord S) := by
  have hW := krylov_inv B (V ⊔ coord S)
  have hle := le_krylov B (V ⊔ coord S)
  generalize krylov B (V ⊔ coord S) = W at *
  obtain ⟨w, hw, w', hw', rfl⟩ := W.exists_add_mem_mem_orthogonal x
  have h1 : op B w' ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← symm' hB]
    exact (Submodule.mem_orthogonal _ _).1 hw' _ (hW u hu)
  have h2 : op B w' - μ • w' ∈ Wᗮ := Wᗮ.sub_mem h1 (Wᗮ.smul_mem _ hw')
  have h3 : op B w' - μ • w' ∈ W := by
    have : op B w' - μ • w' = μ • w - op B w := by
      rw [map_add, smul_add] at hx
      rw [sub_eq_sub_iff_add_eq_add, add_comm, hx]
    rw [this]
    exact W.sub_mem (W.smul_mem _ hw) (hW w hw)
  have h4 : op B w' = μ • w' := sub_eq_zero.1 (by
    have := (Submodule.mem_orthogonal _ _).1 h2 _ h3
    exact inner_self_eq_zero.1 this)
  have h5 : op B w' = op A w' := agree fun i j hij => by
    have hj : EuclideanSpace.single j (1 : ℝ) ∈ W :=
      hle (Submodule.mem_sup_right (Submodule.subset_span ⟨j, hS i j hij, rfl⟩))
    have := (Submodule.mem_orthogonal _ _).1 hw' _ hj
    simpa [EuclideanSpace.inner_single_left] using this
  by_cases h0 : w' = 0
  · rw [h0, add_zero]; exact hw
  · exact absurd (hV w' (Submodule.orthogonal_le (le_sup_left.trans hle) hw') h0 μ (h5 ▸ h4)) (not_le.2 hμ)


theorem aux :
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Vec n)),
      (∀ v ∈ V, op A v ∈ V) → (∀ i j, A i j ≠ B i j → ∀ v ∈ V, v j = 0) →
      krylov B V = V ∧ ∀ v ∈ krylov B V, op B v = op A v) ∧
    (∀ M : ℝ, 2 < M → ∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (V : Submodule ℝ (Vec 3)),
      A.IsHermitian ∧ B.IsHermitian ∧ (∀ i j, A i j ≠ B i j → i = 2 ∧ j = 2) ∧
      (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ op A v₁ = (2 : ℝ) • v₁ ∧ op A v₂ = (1 : ℝ) • v₂) ∧
      (∀ v ∈ Vᗮ, op A v = 0) ∧ krylov B V = V ∧
      (∃ x, x ≠ 0 ∧ op B x = M • x) ∧ ∀ x ∈ krylov B V, op B x = M • x → x = 0) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), B.IsHermitian → ∀ (x : Vec n) (t : ℝ), ‖x‖ = 1 → op A x = t • x →
      ∃ μ : ℝ, Module.End.HasEigenvalue (op B) μ ∧ |μ - t| ≤ ‖op B x - op A x‖) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Vec n)) (S : Set (Fin n)) (t : ℝ),
      B.IsHermitian → (∀ i j, A i j ≠ B i j → j ∈ S) →
      (∀ x ∈ Vᗮ, x ≠ 0 → ∀ μ : ℝ, op A x = μ • x → μ ≤ t) →
      ∀ (μ : ℝ) (x : Vec n), t < μ → op B x = μ • x → x ∈ krylov B (V ⊔ coord S)) := by
  refine ⟨fun n A B V hV h => ?_, fun M hM => ?_, fun n A B hB x t hx hA => ?_,
    fun n A B V S t hB hS hV μ x hμ hx => repair A B V S t hB hS hV μ x hμ hx⟩
  · have ha : ∀ v ∈ V, op B v = op A v := fun v hv => agree fun i j hij => h i j hij v hv
    have hk : krylov B V = V := krylov_eq fun v hv => by rw [ha v hv]; exact hV v hv
    exact ⟨hk, fun v hv => ha v (hk ▸ hv)⟩
  · let V : Submodule ℝ (Vec 3) := LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) : Vec 3 →L[ℝ] ℝ).toLinearMap
    have hV : ∀ v : Vec 3, v ∈ V ↔ v 2 = 0 := fun v => Iff.rfl
    have hd : ∀ (d : Fin 3 → ℝ) (x : Vec 3) (i : Fin 3), op (Matrix.diagonal d) x i = d i * x i := fun d x i => by
      rw [op_apply, Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
      · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
      · simp
    have hk : krylov (Matrix.diagonal ![2, 1, M]) V = V := krylov_eq fun v hv => by
      rw [hV] at *; rw [hd, hv, mul_zero]
    refine ⟨Matrix.diagonal ![2, 1, 0], Matrix.diagonal ![2, 1, M], V, Matrix.isHermitian_diagonal _,
      Matrix.isHermitian_diagonal _, ?_, ⟨EuclideanSpace.single 0 1, ?_, EuclideanSpace.single 1 1, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, hk, ⟨EuclideanSpace.single 2 1, ?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] at hij ⊢
    · rw [hV]; simp
    · rw [hV]; simp
    · simp
    · simp
    · ext i; rw [hd]; fin_cases i <;> simp
    · ext i; rw [hd]; fin_cases i <;> simp
    · intro v hv
      have h0 : v 0 = 0 := by
        have := (Submodule.mem_orthogonal _ _).1 hv (EuclideanSpace.single 0 1) ((hV _).2 (by simp))
        simpa [EuclideanSpace.inner_single_left] using this
      have h1 : v 1 = 0 := by
        have := (Submodule.mem_orthogonal _ _).1 hv (EuclideanSpace.single 1 1) ((hV _).2 (by simp))
        simpa [EuclideanSpace.inner_single_left] using this
      ext i; rw [hd]; fin_cases i <;> simp [h0, h1]
    · simp
    · ext i; rw [hd]; fin_cases i <;> simp
    · intro x hx h
      rw [hk, hV] at hx
      have e0 := congrArg (fun v : Vec 3 => v 0) h
      have e1 := congrArg (fun v : Vec 3 => v 1) h
      simp only [hd, PiLp.smul_apply, smul_eq_mul] at e0 e1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have f0 : x 0 = 0 := (mul_eq_zero.1 (show (M - 2) * x 0 = 0 by linarith)).resolve_left (by linarith)
      have f1 : x 1 = 0 := (mul_eq_zero.1 (show (M - 1) * x 1 = 0 by linarith)).resolve_left (by linarith)
      ext i; fin_cases i
      · exact f0
      · exact f1
      · exact hx
  · rw [hA]; exact resid B hB x t hx

end OMA.S_mo_163537_c2

theorem OMA.solution : type_of% @OMA.S_mo_163537_c2.main := @OMA.S_mo_163537_c2.aux
