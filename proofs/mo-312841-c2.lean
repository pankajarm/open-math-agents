import OMAStatements.S_mo_312841_c2

/-!
Proof of `OMA.S_mo_312841_c2.main`.
Credit: @pankajarm; parent statement statements/mo-312841.lean by @moyaseenn (pull request
109592); parent proof proofs/mo-312841.lean by @yhay81 (pull request 163920).
-/

namespace OMA.S_mo_312841_c2

open scoped MatrixOrder ComplexOrder
open Matrix

/-! ### Part 1: Basic positive-definite matrix helpers and parent conjunct -/

private lemma mul_inv_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    M * M⁻¹ = 1 :=
  mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 hM)

private lemma inv_mul_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    M⁻¹ * M = 1 :=
  nonsing_inv_mul M ((isUnit_iff_isUnit_det M).1 hM)

private lemma conj_posDef {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) (hP : P.PosDef) : (P * M * P).PosDef := by
  have hinj : Function.Injective P.mulVec := mulVec_injective_iff_isUnit.2 hP.isUnit
  have h := hM.conjTranspose_mul_mul_same hinj
  rwa [hP.isHermitian.eq] at h

private lemma conj_posDef_general {n : ℕ} {M S : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) (hS : IsUnit S) : (Sᴴ * M * S).PosDef :=
  hM.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hS)

private lemma conj_le_conj {n : ℕ} {M N P : Matrix (Fin n) (Fin n) ℂ}
    (hMN : M ≤ N) (hP : P.IsHermitian) : P * M * P ≤ P * N * P := by
  rw [Matrix.le_iff] at hMN ⊢
  have hsub : P * N * P - P * M * P = Pᴴ * (N - M) * P := by
    rw [hP.eq, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact hMN.conjTranspose_mul_mul_same P

private lemma parent_main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.PosDef → B.PosDef →
      (geomMean A B).PosDef ∧ geomMean A B * A⁻¹ * geomMean A B = B ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → X * A⁻¹ * X = B → X = geomMean A B) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → (X * A⁻¹ * X = B ↔ X⁻¹ * A * X⁻¹ * B = 1)) := by
  intro n A B hA hB
  have hA0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ A := nonneg_iff_posSemidef.2 hA.posSemidef
  set S := CFC.sqrt A with hSdef
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hSpos : S.PosDef := isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.sqrt A (isStrictlyPositive_iff_posDef.2 hA))
  have hSi : S⁻¹.PosDef := hSpos.inv
  have hS1 : S * S⁻¹ = 1 := mul_inv_of_isUnit hSpos.isUnit
  have hS2 : S⁻¹ * S = 1 := inv_mul_of_isUnit hSpos.isUnit
  have hAi : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  set C := S⁻¹ * B * S⁻¹ with hCdef
  have hC : C.PosDef := conj_posDef hB hSi
  have hC0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ C := nonneg_iff_posSemidef.2 hC.posSemidef
  set R := CFC.sqrt C with hRdef
  have hRR : R * R = C := CFC.sqrt_mul_sqrt_self C hC0
  have hRpos : R.PosDef := isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.sqrt C (isStrictlyPositive_iff_posDef.2 hC))
  have hG : geomMean A B = S * R * S := rfl
  have hsolve : S * R * S * A⁻¹ * (S * R * S) = B := by
    rw [hAi]
    calc S * R * S * (S⁻¹ * S⁻¹) * (S * R * S)
        = S * R * (S * S⁻¹) * (S⁻¹ * S) * R * S := by simp only [Matrix.mul_assoc]
      _ = S * (R * R) * S := by rw [hS1, hS2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (S * S⁻¹) * B * (S⁻¹ * S) := by rw [hRR, hCdef]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hG ▸ conj_posDef hRpos hSpos, hG ▸ hsolve, ?_, ?_⟩
  · intro X hX hXe
    set Y := S⁻¹ * X * S⁻¹ with hYdef
    have hY : Y.PosDef := conj_posDef hX hSi
    have hY0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ Y := nonneg_iff_posSemidef.2 hY.posSemidef
    have hYY : Y * Y = C := by
      rw [hCdef, ← hXe, hAi]
      simp only [hYdef, Matrix.mul_assoc]
    have hRY : R = Y := (CFC.sqrt_eq_iff C Y hC0 hY0).2 hYY
    rw [hG, hRY, hYdef]
    calc X = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hS1, hS2, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * X * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  · intro X hX
    have hX1 : X * X⁻¹ = 1 := mul_inv_of_isUnit hX.isUnit
    have hX2 : X⁻¹ * X = 1 := inv_mul_of_isUnit hX.isUnit
    have hA1 : A * A⁻¹ = 1 := mul_inv_of_isUnit hA.isUnit
    have hA2 : A⁻¹ * A = 1 := inv_mul_of_isUnit hA.isUnit
    have key1 : (X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹) = 1 := by
      calc (X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹) = X * A⁻¹ * (X * X⁻¹) * A * X⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = X * (A⁻¹ * A) * X⁻¹ := by rw [hX1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hA2, Matrix.mul_one, hX1]
    have key2 : (X⁻¹ * A * X⁻¹) * (X * A⁻¹ * X) = 1 := by
      calc (X⁻¹ * A * X⁻¹) * (X * A⁻¹ * X) = X⁻¹ * A * (X⁻¹ * X) * A⁻¹ * X := by
            simp only [Matrix.mul_assoc]
        _ = X⁻¹ * (A * A⁻¹) * X := by rw [hX2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hA1, Matrix.mul_one, hX2]
    constructor
    · intro h
      rw [← h]
      exact key2
    · intro h
      calc X * A⁻¹ * X = (X * A⁻¹ * X) * ((X⁻¹ * A * X⁻¹) * B) := by rw [h, Matrix.mul_one]
        _ = ((X * A⁻¹ * X) * (X⁻¹ * A * X⁻¹)) * B := by simp only [Matrix.mul_assoc]
        _ = B := by rw [key1, Matrix.one_mul]

/-! ### Part 2: CFC on unitarily diagonalized matrices and simultaneous diagonalization -/

private lemma cfc_unitary_conj_diagonal {n : ℕ} (f : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1)
    (d : Fin n → ℝ) :
    cfc f (W * diagonal (fun r => (d r : ℂ)) * Wᴴ) =
      W * diagonal (fun r => (f (d r) : ℂ)) * Wᴴ := by
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun r => (d r : ℂ))
  set M : Matrix (Fin n) (Fin n) ℂ := W * D * Wᴴ
  have hD_herm : D.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    ext i j
    simp [D, diagonal_apply]
  have hM_herm : M.IsHermitian := by
    rw [IsHermitian]
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
  rw [hM_herm.cfc_eq]
  simp only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  set U : Matrix (Fin n) (Fin n) ℂ := (hM_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set μ : Fin n → ℝ := hM_herm.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM_herm.spectral_theorem
  set V : Matrix (Fin n) (Fin n) ℂ := Wᴴ * U
  have hV1 : V * Vᴴ = 1 := by
    calc V * Vᴴ = Wᴴ * (U * Uᴴ) * W := by
          simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hW2]
  have hDV : D * V = V * diagonal (fun i => (μ i : ℂ)) := by
    calc D * V = (Wᴴ * W) * D * (Wᴴ * U) := by rw [hW2, Matrix.one_mul]
      _ = Wᴴ * M * U := by simp only [M, Matrix.mul_assoc]
      _ = Wᴴ * (U * diagonal (fun i => (μ i : ℂ)) * Uᴴ) * U := by rw [hspec]
      _ = Wᴴ * U * diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => (μ i : ℂ)) := by rw [hU2, Matrix.mul_one]
  have hcomm_entry : ∀ a i : Fin n, V a i * (f (μ i) : ℂ) = V a i * (f (d a) : ℂ) := by
    intro a i
    by_cases hV0 : V a i = 0
    · simp [hV0]
    · have hentry := congrFun (congrFun hDV a) i
      simp only [D, diagonal_mul, mul_diagonal] at hentry
      have hdiff : ((d a : ℂ) - (μ i : ℂ)) * V a i = 0 := by
        linear_combination hentry
      have hdeqC : (d a : ℂ) = (μ i : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hV0)
      have hdeq : d a = μ i := Complex.ofReal_injective hdeqC
      rw [hdeq]
  have hVf : V * diagonal (fun i => (f (μ i) : ℂ)) * Vᴴ =
      diagonal (fun r => (f (d r) : ℂ)) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, diagonal_apply]
    calc ∑ i : Fin n, V a i * (f (μ i) : ℂ) * Vᴴ i b
        = ∑ i : Fin n, V a i * (f (d a) : ℂ) * Vᴴ i b := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hcomm_entry a i]
      _ = (f (d a) : ℂ) * ∑ i : Fin n, V a i * Vᴴ i b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (f (d a) : ℂ) * (V * Vᴴ) a b := by rw [Matrix.mul_apply]
      _ = if a = b then (f (d a) : ℂ) else 0 := by
            rw [hV1]
            by_cases hab : a = b
            · subst hab
              simp [one_apply]
            · simp [one_apply, hab]
  have hWV : W * V = U := by
    calc W * V = (W * Wᴴ) * U := by simp only [V, Matrix.mul_assoc]
      _ = U := by rw [hW1, Matrix.one_mul]
  have hVWh : Vᴴ * Wᴴ = Uᴴ := by
    rw [← conjTranspose_mul, hWV]
  calc U * diagonal (RCLike.ofReal ∘ f ∘ μ) * Uᴴ
      = (W * V) * diagonal (fun i => (f (μ i) : ℂ)) * (Vᴴ * Wᴴ) := by
          rw [hWV, hVWh]
          rfl
    _ = W * (V * diagonal (fun i => (f (μ i) : ℂ)) * Vᴴ) * Wᴴ := by
          simp only [Matrix.mul_assoc]
    _ = W * diagonal (fun r => (f (d r) : ℂ)) * Wᴴ := by rw [hVf]

private lemma exists_unitary_simultaneous_diag {n m : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (B j).IsHermitian)
    (hcomm : ∀ i j, B i * B j = B j * B i) :
    ∃ U : unitaryGroup (Fin n) ℂ, ∀ j : Fin m, ∃ d : Fin n → ℝ,
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * B j * (U : Matrix (Fin n) (Fin n) ℂ) =
        diagonal (fun r => (d r : ℂ)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, fun j => ⟨Fin.elim0, ?_⟩⟩
      ext i
      exact i.elim0
    · by_cases hscal : ∀ j : Fin m, ∃ c : ℝ, B j = diagonal (fun _ => (c : ℂ))
      · refine ⟨1, fun j => ?_⟩
        obtain ⟨c, hc⟩ := hscal j
        refine ⟨fun _ => c, ?_⟩
        simp [hc]
      · have hnotscal : ∃ j0 : Fin m, ¬ ∃ c : ℝ, B j0 = diagonal (fun _ => (c : ℂ)) := by
          by_contra hall
          exact hscal (fun j => by_contra fun hj => hall ⟨j, hj⟩)
        obtain ⟨j0, hj0⟩ := hnotscal
        set V0u : unitaryGroup (Fin n) ℂ := (hH j0).eigenvectorUnitary
        set V0 : Matrix (Fin n) (Fin n) ℂ := (V0u : Matrix (Fin n) (Fin n) ℂ)
        set μ : Fin n → ℝ := (hH j0).eigenvalues
        have hV0_1 : V0 * V0ᴴ = 1 := by
          simpa [V0, star_eq_conjTranspose] using Unitary.coe_mul_star_self V0u
        have hV0_2 : V0ᴴ * V0 = 1 := by
          simpa [V0, star_eq_conjTranspose] using Unitary.coe_star_mul_self V0u
        have hC0_diag : V0ᴴ * B j0 * V0 = diagonal (fun r => (μ r : ℂ)) := by
          have hspec : B j0 = V0 * diagonal (fun r => (μ r : ℂ)) * V0ᴴ := by
            simpa [V0, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
              using (hH j0).spectral_theorem
          calc V0ᴴ * B j0 * V0
              = V0ᴴ * (V0 * diagonal (fun r => (μ r : ℂ)) * V0ᴴ) * V0 := by
                  conv_lhs => rw [hspec]
            _ = (V0ᴴ * V0) * diagonal (fun r => (μ r : ℂ)) * (V0ᴴ * V0) := by
                  simp only [Matrix.mul_assoc]
            _ = diagonal (fun r => (μ r : ℂ)) := by rw [hV0_2, Matrix.one_mul, Matrix.mul_one]
        let r0 : Fin n := ⟨0, hn⟩
        set lam : ℝ := μ r0
        have hex_ne : ∃ r1 : Fin n, μ r1 ≠ lam := by
          by_contra hall
          have hconst : ∀ r : Fin n, μ r = lam := fun r => by_contra fun h => hall ⟨r, h⟩
          apply hj0
          refine ⟨lam, ?_⟩
          have hdiag : V0ᴴ * B j0 * V0 = (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hC0_diag]
            ext a b
            simp [diagonal_apply, one_apply, hconst]
          calc B j0 = (V0 * V0ᴴ) * B j0 * (V0 * V0ᴴ) := by
                rw [hV0_1, Matrix.one_mul, Matrix.mul_one]
            _ = V0 * (V0ᴴ * B j0 * V0) * V0ᴴ := by simp only [Matrix.mul_assoc]
            _ = V0 * ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * V0ᴴ := by rw [hdiag]
            _ = (lam : ℂ) • (V0 * V0ᴴ) := by simp
            _ = diagonal (fun _ => (lam : ℂ)) := by
                rw [hV0_1]
                ext a b
                simp [diagonal_apply, one_apply]
        obtain ⟨r1, hr1⟩ := hex_ne
        classical
        let P : Fin n → Prop := fun r => μ r = lam
        let p : ℕ := Fintype.card {r : Fin n // P r}
        let q : ℕ := Fintype.card {r : Fin n // ¬ P r}
        have hp_lt : p < n := by
          have h1 : Fintype.card {r : Fin n // P r} < Fintype.card (Fin n) :=
            Fintype.card_subtype_lt (x := r1) hr1
          simpa [p] using h1
        have hq_lt : q < n := by
          have h1 : Fintype.card {r : Fin n // ¬ P r} < Fintype.card (Fin n) :=
            Fintype.card_subtype_lt (x := r0) (not_not.mpr rfl)
          simpa [q] using h1
        let eP : {r : Fin n // P r} ≃ Fin p := Fintype.equivFin _
        let eNP : {r : Fin n // ¬ P r} ≃ Fin q := Fintype.equivFin _
        let e : Fin p ⊕ Fin q ≃ Fin n :=
          (Equiv.sumCongr eP.symm eNP.symm).trans (Equiv.sumCompl P)
        have he_inl : ∀ a : Fin p, μ (e (Sum.inl a)) = lam := fun a => (eP.symm a).2
        have he_inr : ∀ b : Fin q, μ (e (Sum.inr b)) ≠ lam := fun b => (eNP.symm b).2
        let C : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => V0ᴴ * B j * V0
        have hC_herm : ∀ j, (C j).IsHermitian := by
          intro j
          rw [IsHermitian]
          simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, (hH j).eq, Matrix.mul_assoc]
        have hC_comm : ∀ i j, C i * C j = C j * C i := by
          intro i j
          calc C i * C j = V0ᴴ * B i * (V0 * V0ᴴ) * B j * V0 := by simp only [C, Matrix.mul_assoc]
            _ = V0ᴴ * (B i * B j) * V0 := by rw [hV0_1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = V0ᴴ * (B j * B i) * V0 := by rw [hcomm i j]
            _ = V0ᴴ * B j * (V0 * V0ᴴ) * B i * V0 := by
                  rw [hV0_1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = C j * C i := by simp only [C, Matrix.mul_assoc]
        have hC_off1 : ∀ j (a : Fin p) (b : Fin q), C j (e (Sum.inl a)) (e (Sum.inr b)) = 0 := by
          intro j a b
          have hcm := congrFun (congrFun (hC_comm j j0) (e (Sum.inl a))) (e (Sum.inr b))
          have hCj0 : C j0 = diagonal (fun r => (μ r : ℂ)) := hC0_diag
          rw [hCj0] at hcm
          simp only [mul_diagonal, diagonal_mul] at hcm
          have hdiff : ((μ (e (Sum.inr b)) : ℂ) - (μ (e (Sum.inl a)) : ℂ)) *
              C j (e (Sum.inl a)) (e (Sum.inr b)) = 0 := by
            linear_combination hcm
          have hne : (μ (e (Sum.inr b)) : ℂ) - (μ (e (Sum.inl a)) : ℂ) ≠ 0 := by
            rw [he_inl a, sub_ne_zero]
            exact fun h => he_inr b (Complex.ofReal_injective h)
          exact (mul_eq_zero.mp hdiff).resolve_left hne
        have hC_off2 : ∀ j (b : Fin q) (a : Fin p), C j (e (Sum.inr b)) (e (Sum.inl a)) = 0 := by
          intro j b a
          have h := congrFun (congrFun (hC_herm j).eq (e (Sum.inr b))) (e (Sum.inl a))
          rw [← h, conjTranspose_apply, hC_off1 j a b, star_zero]
        let L : Fin m → Matrix (Fin p) (Fin p) ℂ :=
          fun j a a' => C j (e (Sum.inl a)) (e (Sum.inl a'))
        let R : Fin m → Matrix (Fin q) (Fin q) ℂ :=
          fun j b b' => C j (e (Sum.inr b)) (e (Sum.inr b'))
        have hL_herm : ∀ j, (L j).IsHermitian := by
          intro j
          rw [IsHermitian]
          ext a a'
          rw [conjTranspose_apply]
          have h := congrFun (congrFun (hC_herm j).eq (e (Sum.inl a))) (e (Sum.inl a'))
          rw [conjTranspose_apply] at h
          exact h
        have hR_herm : ∀ j, (R j).IsHermitian := by
          intro j
          rw [IsHermitian]
          ext b b'
          rw [conjTranspose_apply]
          have h := congrFun (congrFun (hC_herm j).eq (e (Sum.inr b))) (e (Sum.inr b'))
          rw [conjTranspose_apply] at h
          exact h
        have hL_mul : ∀ i j a a', (L i * L j) a a' = (C i * C j) (e (Sum.inl a)) (e (Sum.inl a')) := by
          intro i j a a'
          rw [Matrix.mul_apply, Matrix.mul_apply]
          have hsum := (Equiv.sum_comp e (fun r => C i (e (Sum.inl a)) r * C j r (e (Sum.inl a')))).symm
          rw [hsum, Fintype.sum_sum_type]
          have hzero : ∑ b : Fin q, C i (e (Sum.inl a)) (e (Sum.inr b)) *
              C j (e (Sum.inr b)) (e (Sum.inl a')) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [hC_off1 i a b, zero_mul]
          rw [hzero, add_zero]
        have hR_mul : ∀ i j b b', (R i * R j) b b' = (C i * C j) (e (Sum.inr b)) (e (Sum.inr b')) := by
          intro i j b b'
          rw [Matrix.mul_apply, Matrix.mul_apply]
          have hsum := (Equiv.sum_comp e (fun r => C i (e (Sum.inr b)) r * C j r (e (Sum.inr b')))).symm
          rw [hsum, Fintype.sum_sum_type]
          have hzero : ∑ a : Fin p, C i (e (Sum.inr b)) (e (Sum.inl a)) *
              C j (e (Sum.inl a)) (e (Sum.inr b')) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hC_off2 i b a, zero_mul]
          rw [hzero, zero_add]
        have hL_comm : ∀ i j, L i * L j = L j * L i := by
          intro i j
          ext a a'
          rw [hL_mul, hL_mul, hC_comm i j]
        have hR_comm : ∀ i j, R i * R j = R j * R i := by
          intro i j
          ext b b'
          rw [hR_mul, hR_mul, hC_comm i j]
        obtain ⟨W1u, hW1⟩ := ih p hp_lt L hL_herm hL_comm
        obtain ⟨W2u, hW2⟩ := ih q hq_lt R hR_herm hR_comm
        set W1 : Matrix (Fin p) (Fin p) ℂ := (W1u : Matrix (Fin p) (Fin p) ℂ)
        set W2 : Matrix (Fin q) (Fin q) ℂ := (W2u : Matrix (Fin q) (Fin q) ℂ)
        have hW1_1 : W1 * W1ᴴ = 1 := by
          simpa [W1, star_eq_conjTranspose] using Unitary.coe_mul_star_self W1u
        have hW1_2 : W1ᴴ * W1 = 1 := by
          simpa [W1, star_eq_conjTranspose] using Unitary.coe_star_mul_self W1u
        have hW2_1 : W2 * W2ᴴ = 1 := by
          simpa [W2, star_eq_conjTranspose] using Unitary.coe_mul_star_self W2u
        have hW2_2 : W2ᴴ * W2 = 1 := by
          simpa [W2, star_eq_conjTranspose] using Unitary.coe_star_mul_self W2u
        let Wblk : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := fromBlocks W1 0 0 W2
        let W : Matrix (Fin n) (Fin n) ℂ := reindex e e Wblk
        have hWblk_1 : Wblk * Wblkᴴ = 1 := by
          simp only [Wblk, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW1_1, hW2_1, fromBlocks_one]
        have hWblk_2 : Wblkᴴ * Wblk = 1 := by
          simp only [Wblk, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW1_2, hW2_2, fromBlocks_one]
        have hre_mul : ∀ A B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
            reindex e e A * reindex e e B = reindex e e (A * B) := by
          intro A B
          ext r r'
          simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
          simpa using (Equiv.sum_comp e (fun k => A (e.symm r) (e.symm k) * B (e.symm k) (e.symm r'))).symm
        have hWh : Wᴴ = reindex e e Wblkᴴ := by
          ext r r'
          rfl
        have hW_mem : W ∈ unitaryGroup (Fin n) ℂ := by
          rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hWh]
          dsimp only [W]
          rw [hre_mul, hWblk_1]
          ext r r'
          by_cases hrr' : r = r'
          · subst hrr'; simp [reindex_apply, one_apply]
          · have hne : e.symm r ≠ e.symm r' := fun h => hrr' (e.symm.injective h)
            simp [reindex_apply, one_apply, hrr', hne]
        let Wu : unitaryGroup (Fin n) ℂ := ⟨W, hW_mem⟩
        refine ⟨V0u * Wu, fun j => ?_⟩
        obtain ⟨d1, hd1⟩ := hW1 j
        obtain ⟨d2, hd2⟩ := hW2 j
        refine ⟨fun r => Sum.elim d1 d2 (e.symm r), ?_⟩
        have hC_blk : reindex e.symm e.symm (C j) = fromBlocks (L j) 0 0 (R j) := by
          ext s t
          cases s with
          | inl a =>
            cases t with
            | inl a' => rfl
            | inr b => simp [reindex_apply, hC_off1 j a b]
          | inr b =>
            cases t with
            | inl a => simp [reindex_apply, hC_off2 j b a]
            | inr b' => rfl
        have hdiag_blk : Wblkᴴ * fromBlocks (L j) 0 0 (R j) * Wblk =
            diagonal (fun s => ((Sum.elim d1 d2 s : ℝ) : ℂ)) := by
          simp only [Wblk, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hd1, hd2]
          ext s t
          cases s <;> cases t <;> simp [diagonal_apply]
        have hW_conj : Wᴴ * C j * W = diagonal (fun r => ((Sum.elim d1 d2 (e.symm r) : ℝ) : ℂ)) := by
          have hC_re : C j = reindex e e (fromBlocks (L j) 0 0 (R j)) := by
            rw [← hC_blk]
            ext r r'
            simp
          rw [hC_re, hWh]
          dsimp only [W]
          rw [hre_mul, hre_mul, hdiag_blk]
          ext r r'
          by_cases hrr' : r = r'
          · subst hrr'
            simp
          · have hne : e.symm r ≠ e.symm r' := fun h => hrr' (e.symm.injective h)
            simp [hrr', hne]
        calc ((V0u * Wu : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ * B j *
              ((V0u * Wu : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
            = Wᴴ * (V0ᴴ * B j * V0) * W := by
                simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc, V0, Wu]
          _ = Wᴴ * C j * W := rfl
          _ = diagonal (fun r => ((Sum.elim d1 d2 (e.symm r) : ℝ) : ℂ)) := hW_conj

/-! ### Part 3: Full 4-way TFAE characterization (Question 1) -/

private lemma list_prod_conj_diagonal {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (hS1 : S * S⁻¹ = 1) (hS2 : S⁻¹ * S = 1) :
    ∀ (L : List (Fin n → ℂ)),
      (L.map fun f => S * diagonal f * S⁻¹).prod =
        S * diagonal (fun r => (L.map fun f => f r).prod) * S⁻¹
  | [] => by
      simp only [List.map_nil, List.prod_nil]
      have h1 : diagonal (fun _ : Fin n => (1 : ℂ)) = 1 := diagonal_one
      rw [h1, Matrix.mul_one, hS1]
  | f :: L => by
      simp only [List.map_cons, List.prod_cons, list_prod_conj_diagonal S hS1 hS2 L]
      calc (S * diagonal f * S⁻¹) * (S * diagonal (fun r => (L.map fun g => g r).prod) * S⁻¹)
          = S * diagonal f * (S⁻¹ * S) * diagonal (fun r => (L.map fun g => g r).prod) * S⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = S * (diagonal f * diagonal (fun r => (L.map fun g => g r).prod)) * S⁻¹ := by
              rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * diagonal (fun r => f r * (L.map fun g => g r).prod) * S⁻¹ := by
              rw [diagonal_mul_diagonal]

private lemma list_ofFn_prod : ∀ {m : ℕ} (f : Fin m → ℂ),
    (List.ofFn f).prod = ∏ k : Fin m, f k
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_ofFn_prod]

private lemma tfae_characterization (n m : ℕ) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).PosDef) :
    List.TFAE
      [∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef ∧
         (∑ j : Fin m, logInvMul X (A j) = 0) ∧
         (∀ i j : Fin m, Commute (X⁻¹ * A i) (X⁻¹ * A j)),
       ∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef ∧
         (∑ j : Fin m, logInvMul X (A j) = 0) ∧
         (∀ i j : Fin m, Commute (X⁻¹ * A i) (X⁻¹ * A j)) ∧
         (∀ π : Equiv.Perm (Fin m), (List.ofFn fun k : Fin m => X⁻¹ * A (π k)).prod = 1),
       ∀ i j k : Fin m, A i * (A k)⁻¹ * A j = A j * (A k)⁻¹ * A i,
       ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S ∧
         ∀ j : Fin m, ∃ d : Fin n → ℝ, (∀ r, 0 < d r) ∧
           Sᴴ * A j * S = diagonal (fun r => (d r : ℂ))] := by
  have h13 : (∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef ∧
      (∑ j : Fin m, logInvMul X (A j) = 0) ∧
      (∀ i j : Fin m, Commute (X⁻¹ * A i) (X⁻¹ * A j))) →
      (∀ i j k : Fin m, A i * (A k)⁻¹ * A j = A j * (A k)⁻¹ * A i) := by
    rintro ⟨X, hX, _, hcomm⟩ i j k
    have hX1 : X * X⁻¹ = 1 := mul_inv_of_isUnit hX.isUnit
    have hX2 : X⁻¹ * X = 1 := inv_mul_of_isUnit hX.isUnit
    have hAk1 : A k * (A k)⁻¹ = 1 := mul_inv_of_isUnit (hA k).isUnit
    have hAk2 : (A k)⁻¹ * A k = 1 := inv_mul_of_isUnit (hA k).isUnit
    have hcomm_inv : (A k)⁻¹ * X * (X⁻¹ * A i) = (X⁻¹ * A i) * ((A k)⁻¹ * X) := by
      have h1 : (X⁻¹ * A k) * ((A k)⁻¹ * X) = 1 := by
        calc (X⁻¹ * A k) * ((A k)⁻¹ * X) = X⁻¹ * (A k * (A k)⁻¹) * X := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hAk1, Matrix.mul_one, hX2]
      have h2 : ((A k)⁻¹ * X) * (X⁻¹ * A k) = 1 := by
        calc ((A k)⁻¹ * X) * (X⁻¹ * A k) = (A k)⁻¹ * (X * X⁻¹) * A k := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hX1, Matrix.mul_one, hAk2]
      calc (A k)⁻¹ * X * (X⁻¹ * A i)
          = (A k)⁻¹ * X * (X⁻¹ * A i) * ((X⁻¹ * A k) * ((A k)⁻¹ * X)) := by
              rw [h1, Matrix.mul_one]
        _ = ((A k)⁻¹ * X) * ((X⁻¹ * A i) * (X⁻¹ * A k)) * ((A k)⁻¹ * X) := by
              simp only [Matrix.mul_assoc]
        _ = ((A k)⁻¹ * X) * ((X⁻¹ * A k) * (X⁻¹ * A i)) * ((A k)⁻¹ * X) := by
              rw [(hcomm i k).eq]
        _ = (((A k)⁻¹ * X) * (X⁻¹ * A k)) * (X⁻¹ * A i) * ((A k)⁻¹ * X) := by
              simp only [Matrix.mul_assoc]
        _ = (X⁻¹ * A i) * ((A k)⁻¹ * X) := by rw [h2, Matrix.one_mul]
    have hmul : X⁻¹ * (A i * (A k)⁻¹ * A j) = X⁻¹ * (A j * (A k)⁻¹ * A i) := by
      calc X⁻¹ * (A i * (A k)⁻¹ * A j)
          = (X⁻¹ * A i) * ((A k)⁻¹ * (X * X⁻¹) * A j) := by
              rw [hX1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((X⁻¹ * A i) * ((A k)⁻¹ * X)) * (X⁻¹ * A j) := by simp only [Matrix.mul_assoc]
        _ = ((A k)⁻¹ * X) * ((X⁻¹ * A i) * (X⁻¹ * A j)) := by
              rw [← hcomm_inv]; simp only [Matrix.mul_assoc]
        _ = ((A k)⁻¹ * X) * ((X⁻¹ * A j) * (X⁻¹ * A i)) := by rw [(hcomm i j).eq]
        _ = ((A k)⁻¹ * X) * (X⁻¹ * A j) * (X⁻¹ * A i) := by simp only [Matrix.mul_assoc]
        _ = (X⁻¹ * A j) * ((A k)⁻¹ * X) * (X⁻¹ * A i) := by
              have hcomm_inv_j : (A k)⁻¹ * X * (X⁻¹ * A j) = (X⁻¹ * A j) * ((A k)⁻¹ * X) := by
                have h1 : (X⁻¹ * A k) * ((A k)⁻¹ * X) = 1 := by
                  calc (X⁻¹ * A k) * ((A k)⁻¹ * X) = X⁻¹ * (A k * (A k)⁻¹) * X := by
                        simp only [Matrix.mul_assoc]
                    _ = 1 := by rw [hAk1, Matrix.mul_one, hX2]
                have h2 : ((A k)⁻¹ * X) * (X⁻¹ * A k) = 1 := by
                  calc ((A k)⁻¹ * X) * (X⁻¹ * A k) = (A k)⁻¹ * (X * X⁻¹) * A k := by
                        simp only [Matrix.mul_assoc]
                    _ = 1 := by rw [hX1, Matrix.mul_one, hAk2]
                calc (A k)⁻¹ * X * (X⁻¹ * A j)
                    = (A k)⁻¹ * X * (X⁻¹ * A j) * ((X⁻¹ * A k) * ((A k)⁻¹ * X)) := by
                        rw [h1, Matrix.mul_one]
                  _ = ((A k)⁻¹ * X) * ((X⁻¹ * A j) * (X⁻¹ * A k)) * ((A k)⁻¹ * X) := by
                        simp only [Matrix.mul_assoc]
                  _ = ((A k)⁻¹ * X) * ((X⁻¹ * A k) * (X⁻¹ * A j)) * ((A k)⁻¹ * X) := by
                        rw [(hcomm j k).eq]
                  _ = (((A k)⁻¹ * X) * (X⁻¹ * A k)) * (X⁻¹ * A j) * ((A k)⁻¹ * X) := by
                        simp only [Matrix.mul_assoc]
                  _ = (X⁻¹ * A j) * ((A k)⁻¹ * X) := by rw [h2, Matrix.one_mul]
              rw [hcomm_inv_j]
        _ = X⁻¹ * (A j * (A k)⁻¹ * (X * X⁻¹) * A i) := by simp only [Matrix.mul_assoc]
        _ = X⁻¹ * (A j * (A k)⁻¹ * A i) := by rw [hX1, Matrix.mul_one]
    calc A i * (A k)⁻¹ * A j = X * (X⁻¹ * (A i * (A k)⁻¹ * A j)) := by
          rw [← Matrix.mul_assoc, hX1, Matrix.one_mul]
      _ = X * (X⁻¹ * (A j * (A k)⁻¹ * A i)) := by rw [hmul]
      _ = A j * (A k)⁻¹ * A i := by rw [← Matrix.mul_assoc, hX1, Matrix.one_mul]
  have h34 : (∀ i j k : Fin m, A i * (A k)⁻¹ * A j = A j * (A k)⁻¹ * A i) →
      (∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S ∧
        ∀ j : Fin m, ∃ d : Fin n → ℝ, (∀ r, 0 < d r) ∧
          Sᴴ * A j * S = diagonal (fun r => (d r : ℂ))) := by
    intro htriple
    let j0 : Fin m := ⟨0, by omega⟩
    have hA0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ A j0 :=
      nonneg_iff_posSemidef.2 (hA j0).posSemidef
    set Q := CFC.sqrt (A j0)
    have hQQ : Q * Q = A j0 := CFC.sqrt_mul_sqrt_self (A j0) hA0
    have hQpos : Q.PosDef := isStrictlyPositive_iff_posDef.1
      (IsStrictlyPositive.sqrt (A j0) (isStrictlyPositive_iff_posDef.2 (hA j0)))
    set R := Q⁻¹
    have hRpos : R.PosDef := hQpos.inv
    have hRR : R * R = (A j0)⁻¹ := by
      rw [← hQQ, Matrix.mul_inv_rev]
    let B : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => R * A j * R
    have hB_pos : ∀ j, (B j).PosDef := fun j => conj_posDef (hA j) hRpos
    have hB_comm : ∀ i j, B i * B j = B j * B i := by
      intro i j
      calc B i * B j = R * (A i * (R * R) * A j) * R := by simp only [B, Matrix.mul_assoc]
        _ = R * (A i * (A j0)⁻¹ * A j) * R := by rw [hRR]
        _ = R * (A j * (A j0)⁻¹ * A i) * R := by rw [htriple i j j0]
        _ = R * (A j * (R * R) * A i) * R := by rw [← hRR]
        _ = B j * B i := by simp only [B, Matrix.mul_assoc]
    obtain ⟨Uu, hU⟩ := exists_unitary_simultaneous_diag B (fun j => (hB_pos j).isHermitian) hB_comm
    set U : Matrix (Fin n) (Fin n) ℂ := (Uu : Matrix (Fin n) (Fin n) ℂ)
    have hU_unit : IsUnit U := by
      rw [isUnit_iff_exists]
      refine ⟨Uᴴ, ?_, ?_⟩
      · simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self Uu
      · simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self Uu
    refine ⟨R * U, hRpos.isUnit.mul hU_unit, fun j => ?_⟩
    obtain ⟨d, hd⟩ := hU j
    have hSconj : (R * U)ᴴ * A j * (R * U) = diagonal (fun r => (d r : ℂ)) := by
      calc (R * U)ᴴ * A j * (R * U)
          = Uᴴ * (Rᴴ * A j * R) * U := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Uᴴ * B j * U := by rw [hRpos.isHermitian.eq]
        _ = diagonal (fun r => (d r : ℂ)) := hd
    have hdiag_pos : (diagonal (fun r => (d r : ℂ))).PosDef := by
      rw [← hSconj]
      exact conj_posDef_general (hA j) (hRpos.isUnit.mul hU_unit)
    refine ⟨d, fun r => ?_, hSconj⟩
    have hv := Matrix.posDef_diagonal_iff.mp hdiag_pos r
    exact_mod_cast hv
  have h42 : (∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S ∧
      ∀ j : Fin m, ∃ d : Fin n → ℝ, (∀ r, 0 < d r) ∧
        Sᴴ * A j * S = diagonal (fun r => (d r : ℂ))) →
      (∃ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef ∧
        (∑ j : Fin m, logInvMul X (A j) = 0) ∧
        (∀ i j : Fin m, Commute (X⁻¹ * A i) (X⁻¹ * A j)) ∧
        (∀ π : Equiv.Perm (Fin m), (List.ofFn fun k : Fin m => X⁻¹ * A (π k)).prod = 1)) := by
    rintro ⟨S, hS, hdiag⟩
    choose d hd_pos hSd using hdiag
    have hS1 : S * S⁻¹ = 1 := mul_inv_of_isUnit hS
    have hS2 : S⁻¹ * S = 1 := inv_mul_of_isUnit hS
    have hSh_unit : IsUnit Sᴴ := by
      rw [isUnit_iff_exists]
      exact ⟨(S⁻¹)ᴴ, by rw [← conjTranspose_mul, hS2, conjTranspose_one],
        by rw [← conjTranspose_mul, hS1, conjTranspose_one]⟩
    have hSh_inv : (Sᴴ)⁻¹ = (S⁻¹)ᴴ := by
      have h1 : Sᴴ * (S⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hS2, conjTranspose_one]
      calc (Sᴴ)⁻¹ = (Sᴴ)⁻¹ * (Sᴴ * (S⁻¹)ᴴ) := by rw [h1, Matrix.mul_one]
        _ = ((Sᴴ)⁻¹ * Sᴴ) * (S⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (S⁻¹)ᴴ := by rw [inv_mul_of_isUnit hSh_unit, Matrix.one_mul]
    have hSh1 : Sᴴ * (Sᴴ)⁻¹ = 1 := mul_inv_of_isUnit hSh_unit
    have hSh2 : (Sᴴ)⁻¹ * Sᴴ = 1 := inv_mul_of_isUnit hSh_unit
    let g : Fin n → ℝ := fun r => (∏ j : Fin m, d j r) ^ ((m : ℝ)⁻¹)
    have hprod_pos : ∀ r, 0 < ∏ j : Fin m, d j r := fun r =>
      Finset.prod_pos fun j _ => hd_pos j r
    have hg_pos : ∀ r, 0 < g r := fun r => Real.rpow_pos_of_pos (hprod_pos r) _
    have hg_pow : ∀ r, g r ^ m = ∏ j : Fin m, d j r := by
      intro r
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hprod_pos r)),
        inv_mul_cancel₀ hm_ne, Real.rpow_one]
    let Dg : Matrix (Fin n) (Fin n) ℂ := diagonal (fun r => (g r : ℂ))
    have hDg_pos : Dg.PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro r
      exact_mod_cast hg_pos r
    have hSi_unit : IsUnit S⁻¹ := by
      rw [isUnit_iff_exists]
      exact ⟨S, hS2, hS1⟩
    set X : Matrix (Fin n) (Fin n) ℂ := (Sᴴ)⁻¹ * Dg * S⁻¹
    have hX_pos : X.PosDef := by
      have hX_eq : X = (S⁻¹)ᴴ * Dg * S⁻¹ := by rw [← hSh_inv]
      rw [hX_eq]
      exact conj_posDef_general hDg_pos hSi_unit
    have hDg_inv : Dg * diagonal (fun r => ((g r)⁻¹ : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal]
      have h1 : (fun r => (g r : ℂ) * ((g r)⁻¹ : ℂ)) = fun _ => 1 := by
        ext r
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hg_pos r)))
      rw [h1, diagonal_one]
    have hX_inv : X⁻¹ = S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ := by
      have hmul : X * (S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ) = 1 := by
        calc X * (S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ)
            = (Sᴴ)⁻¹ * Dg * (S⁻¹ * S) * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ := by
                simp only [X, Matrix.mul_assoc]
          _ = (Sᴴ)⁻¹ * (Dg * diagonal (fun r => ((g r)⁻¹ : ℂ))) * Sᴴ := by
                rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDg_inv, Matrix.mul_one, hSh2]
      calc X⁻¹ = X⁻¹ * (X * (S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ)) := by
            rw [hmul, Matrix.mul_one]
        _ = (X⁻¹ * X) * (S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ := by
            rw [inv_mul_of_isUnit hX_pos.isUnit, Matrix.one_mul]
    have hAj_eq : ∀ j, A j = (Sᴴ)⁻¹ * diagonal (fun r => (d j r : ℂ)) * S⁻¹ := by
      intro j
      calc A j = ((Sᴴ)⁻¹ * Sᴴ) * A j * (S * S⁻¹) := by rw [hSh2, hS1, Matrix.one_mul, Matrix.mul_one]
        _ = (Sᴴ)⁻¹ * (Sᴴ * A j * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (Sᴴ)⁻¹ * diagonal (fun r => (d j r : ℂ)) * S⁻¹ := by rw [hSd j]
    have hXinvA : ∀ j, X⁻¹ * A j = S * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * S⁻¹ := by
      intro j
      rw [hX_inv, hAj_eq j]
      calc S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * Sᴴ *
            ((Sᴴ)⁻¹ * diagonal (fun r => (d j r : ℂ)) * S⁻¹)
          = S * diagonal (fun r => ((g r)⁻¹ : ℂ)) * (Sᴴ * (Sᴴ)⁻¹) *
              diagonal (fun r => (d j r : ℂ)) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S * (diagonal (fun r => ((g r)⁻¹ : ℂ)) * diagonal (fun r => (d j r : ℂ))) * S⁻¹ := by
              rw [hSh1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * S⁻¹ := by
              rw [diagonal_mul_diagonal]
              congr 2
              ext r
              push_cast
              rfl
    -- Unitary trick for logInvMul X (A j)
    have hX0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ X := nonneg_iff_posSemidef.2 hX_pos.posSemidef
    set T := CFC.sqrt X
    have hTT : T * T = X := CFC.sqrt_mul_sqrt_self X hX0
    have hTpos : T.PosDef := isStrictlyPositive_iff_posDef.1
      (IsStrictlyPositive.sqrt X (isStrictlyPositive_iff_posDef.2 hX_pos))
    have hT1 : T * T⁻¹ = 1 := mul_inv_of_isUnit hTpos.isUnit
    have hT2 : T⁻¹ * T = 1 := inv_mul_of_isUnit hTpos.isUnit
    let Dgs : Matrix (Fin n) (Fin n) ℂ := diagonal (fun r => ((Real.sqrt (g r))⁻¹ : ℂ))
    have hDgs_herm : Dgsᴴ = Dgs := by
      rw [diagonal_conjTranspose]
      ext i j
      simp [Dgs, diagonal_apply]
    set W : Matrix (Fin n) (Fin n) ℂ := T * S * Dgs
    have hW2 : Wᴴ * W = 1 := by
      have hSX : Sᴴ * X * S = Dg := by
        calc Sᴴ * X * S = (Sᴴ * (Sᴴ)⁻¹) * Dg * (S⁻¹ * S) := by simp only [X, Matrix.mul_assoc]
          _ = Dg := by rw [hSh1, hS2, Matrix.one_mul, Matrix.mul_one]
      calc Wᴴ * W = Dgsᴴ * Sᴴ * (Tᴴ * T) * S * Dgs := by
            simp only [W, conjTranspose_mul, Matrix.mul_assoc]
        _ = Dgs * (Sᴴ * X * S) * Dgs := by
            rw [hDgs_herm, hTpos.isHermitian.eq, hTT]; simp only [Matrix.mul_assoc]
        _ = Dgs * Dg * Dgs := by rw [hSX]
        _ = 1 := by
            simp only [Dgs, Dg, diagonal_mul_diagonal]
            have h1 : (fun r => ((Real.sqrt (g r))⁻¹ : ℂ) * (g r : ℂ) *
                ((Real.sqrt (g r))⁻¹ : ℂ)) = fun _ => 1 := by
              ext r
              have hsq : Real.sqrt (g r) * Real.sqrt (g r) = g r :=
                Real.mul_self_sqrt (le_of_lt (hg_pos r))
              have hsne : Real.sqrt (g r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hg_pos r))
              have hr : (Real.sqrt (g r))⁻¹ * g r * (Real.sqrt (g r))⁻¹ = 1 := by
                calc (Real.sqrt (g r))⁻¹ * g r * (Real.sqrt (g r))⁻¹
                    = (Real.sqrt (g r))⁻¹ * (Real.sqrt (g r) * Real.sqrt (g r)) * (Real.sqrt (g r))⁻¹ := by
                        rw [hsq]
                  _ = 1 := by field_simp [hsne]
              exact_mod_cast hr
            rw [h1, diagonal_one]
    have hW1 : W * Wᴴ = 1 := mul_eq_one_comm.mp hW2
    have hTinv_eq : T⁻¹ = S * Dgs * Wᴴ := by
      have h1 : T⁻¹ * W = S * Dgs := by
        calc T⁻¹ * W = (T⁻¹ * T) * S * Dgs := by simp only [W, Matrix.mul_assoc]
          _ = S * Dgs := by rw [hT2, Matrix.one_mul]
      calc T⁻¹ = T⁻¹ * (W * Wᴴ) := by rw [hW1, Matrix.mul_one]
        _ = (T⁻¹ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = S * Dgs * Wᴴ := by rw [h1]
    have hTinv_conj : ∀ j, T⁻¹ * A j * T⁻¹ =
        W * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * Wᴴ := by
      intro j
      have hTinv_h : T⁻¹ = W * Dgs * Sᴴ := by
        have h := congrArg Matrix.conjTranspose hTinv_eq
        rw [hTpos.inv.isHermitian.eq] at h
        simpa [conjTranspose_mul, hDgs_herm, Matrix.mul_assoc] using h
      calc T⁻¹ * A j * T⁻¹ = (W * Dgs * Sᴴ) * A j * (S * Dgs * Wᴴ) := by
            rw [show T⁻¹ * A j = (W * Dgs * Sᴴ) * A j by rw [hTinv_h], hTinv_eq]
        _ = W * (Dgs * (Sᴴ * A j * S) * Dgs) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (Dgs * diagonal (fun r => (d j r : ℂ)) * Dgs) * Wᴴ := by rw [hSd j]
        _ = W * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * Wᴴ := by
            congr 2
            simp only [Dgs, diagonal_mul_diagonal]
            congr 1
            ext r
            have hsq : Real.sqrt (g r) * Real.sqrt (g r) = g r :=
              Real.mul_self_sqrt (le_of_lt (hg_pos r))
            have hsne : Real.sqrt (g r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hg_pos r))
            have hr : (Real.sqrt (g r))⁻¹ * d j r * (Real.sqrt (g r))⁻¹ = (g r)⁻¹ * d j r := by
              calc (Real.sqrt (g r))⁻¹ * d j r * (Real.sqrt (g r))⁻¹
                  = (Real.sqrt (g r) * Real.sqrt (g r))⁻¹ * d j r := by field_simp [hsne]
                _ = (g r)⁻¹ * d j r := by rw [hsq]
            exact_mod_cast hr
    have hsum_log : ∑ j : Fin m, logInvMul X (A j) = 0 := by
      have hsum_inner : ∑ j : Fin m, cfc (Real.log : ℝ → ℝ) (T⁻¹ * A j * T⁻¹) = 0 := by
        have hterm : ∀ j, cfc (Real.log : ℝ → ℝ) (T⁻¹ * A j * T⁻¹) =
            W * diagonal (fun r => (Real.log ((g r)⁻¹ * d j r) : ℂ)) * Wᴴ := by
          intro j
          rw [hTinv_conj j]
          exact cfc_unitary_conj_diagonal Real.log W hW1 hW2 (fun r => (g r)⁻¹ * d j r)
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hdiag_sum : ∑ j : Fin m, diagonal (fun r => (Real.log ((g r)⁻¹ * d j r) : ℂ)) = 0 := by
          ext r r'
          rw [Matrix.sum_apply]
          by_cases hrr' : r = r'
          · subst hrr'
            simp only [diagonal_apply_eq, Matrix.zero_apply]
            have hlog_sum : ∑ j : Fin m, Real.log ((g r)⁻¹ * d j r) = 0 := by
              have h1 : ∑ j : Fin m, Real.log ((g r)⁻¹ * d j r) =
                  ∑ j : Fin m, (Real.log (d j r) - Real.log (g r)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Real.log_mul (inv_ne_zero (ne_of_gt (hg_pos r))) (ne_of_gt (hd_pos j r)),
                  Real.log_inv]
                ring
              rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                ← Real.log_prod (fun j _ => ne_of_gt (hd_pos j r)), ← hg_pow r, Real.log_pow]
              ring
            exact_mod_cast hlog_sum
          · simp [diagonal_apply_ne _ hrr']
        rw [hdiag_sum, Matrix.mul_zero, Matrix.zero_mul]
      calc ∑ j : Fin m, logInvMul X (A j)
          = T⁻¹ * (∑ j : Fin m, cfc (Real.log : ℝ → ℝ) (T⁻¹ * A j * T⁻¹)) * T := by
              simp only [logInvMul, T, Finset.mul_sum, Finset.sum_mul]
        _ = 0 := by rw [hsum_inner, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨X, hX_pos, hsum_log, ?_, ?_⟩
    · intro i j
      rw [Commute, SemiconjBy, hXinvA i, hXinvA j]
      have hd_comm : diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ)) *
            diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) =
          diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) *
            diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ)) := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        ext r
        ring
      calc S * diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ)) * S⁻¹ *
            (S * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * S⁻¹)
          = S * (diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ)) *
              diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ))) * S⁻¹ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, hS2, Matrix.one_mul]
        _ = S * (diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) *
              diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ))) * S⁻¹ := by rw [hd_comm]
        _ = S * diagonal (fun r => (((g r)⁻¹ * d j r : ℝ) : ℂ)) * S⁻¹ *
            (S * diagonal (fun r => (((g r)⁻¹ * d i r : ℝ) : ℂ)) * S⁻¹) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, hS2, Matrix.one_mul]
    · intro π
      have hof : (List.ofFn fun k : Fin m => X⁻¹ * A (π k)) =
          (List.ofFn fun k : Fin m => fun r : Fin n => (((g r)⁻¹ * d (π k) r : ℝ) : ℂ)).map
            (fun f => S * diagonal f * S⁻¹) := by
        rw [List.map_ofFn]
        congr 1
        funext k
        exact hXinvA (π k)
      rw [hof, list_prod_conj_diagonal S hS1 hS2]
      have hdiag1 : (fun r : Fin n =>
          ((List.ofFn fun k : Fin m => fun r' : Fin n => (((g r')⁻¹ * d (π k) r' : ℝ) : ℂ)).map
            fun f => f r).prod) = fun _ => (1 : ℂ) := by
        ext r
        rw [List.map_ofFn]
        change (List.ofFn fun k : Fin m => (((g r)⁻¹ * d (π k) r : ℝ) : ℂ)).prod = 1
        rw [list_ofFn_prod]
        have hprodR : ∏ k : Fin m, ((g r)⁻¹ * d (π k) r) = 1 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            Equiv.prod_comp π (fun j => d j r), ← hg_pow r, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero m (ne_of_gt (hg_pos r)))]
        exact_mod_cast hprodR
      rw [hdiag1, diagonal_one, Matrix.mul_one, hS1]
  tfae_have 1 → 3 := h13
  tfae_have 3 → 4 := h34
  tfae_have 4 → 2 := h42
  tfae_have 2 → 1 := by
    rintro ⟨X, hX, hlog, hcomm, _⟩
    exact ⟨X, hX, hlog, hcomm⟩
  tfae_finish

/-! ### Part 4: Loewner order sandwich and matrix AM-GM inequality (Question 2) -/

private lemma one_le_of_cfc_log_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) (hlog : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ cfc (Real.log : ℝ → ℝ) B) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ≤ B := by
  have hBh := hB.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := (hBh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set μ : Fin n → ℝ := hBh.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hBh.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hBh.eigenvectorUnitary
  have hlog_eq : cfc (Real.log : ℝ → ℝ) B = U * diagonal (fun r => (Real.log (μ r) : ℂ)) * Uᴴ := by
    simpa [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hBh.cfc_eq Real.log
  have hdiag_psd : (diagonal (fun r => (Real.log (μ r) : ℂ))).PosSemidef := by
    have hpsd : (Uᴴ * cfc (Real.log : ℝ → ℝ) B * U).PosSemidef :=
      (nonneg_iff_posSemidef.mp hlog).conjTranspose_mul_mul_same U
    have heq : Uᴴ * cfc (Real.log : ℝ → ℝ) B * U = diagonal (fun r => (Real.log (μ r) : ℂ)) := by
      rw [hlog_eq]
      calc Uᴴ * (U * diagonal (fun r => (Real.log (μ r) : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun r => (Real.log (μ r) : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun r => (Real.log (μ r) : ℂ)) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hpsd
  have hμ_ge1 : ∀ r, 1 ≤ μ r := by
    intro r
    have hlr : 0 ≤ Real.log (μ r) := by
      have hd := hdiag_psd.diag_nonneg (i := r)
      simp only [diagonal_apply_eq] at hd
      exact_mod_cast hd
    have hpos : 0 < μ r := hB.eigenvalues_pos r
    have := Real.exp_le_exp.mpr hlr
    rwa [Real.exp_zero, Real.exp_log hpos] at this
  rw [Matrix.le_iff]
  have hspec : B = U * diagonal (fun r => (μ r : ℂ)) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hBh.spectral_theorem
  have hdiff : B - 1 = U * diagonal (fun r => ((μ r - 1 : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    calc U * diagonal (fun r => (μ r : ℂ)) * Uᴴ - 1
        = U * diagonal (fun r => (μ r : ℂ)) * Uᴴ - U * 1 * Uᴴ := by
            rw [Matrix.mul_one, hU1]
      _ = U * (diagonal (fun r => (μ r : ℂ)) - diagonal (fun _ => (1 : ℂ))) * Uᴴ := by
            rw [diagonal_one, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun r => ((μ r - 1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  rw [hdiff]
  have hsub_psd : (diagonal (fun r => ((μ r - 1 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r
    have : (0 : ℝ) ≤ μ r - 1 := by linarith [hμ_ge1 r]
    exact_mod_cast this
  have hU_eq : U * diagonal (fun r => ((μ r - 1 : ℝ) : ℂ)) * Uᴴ =
      (Uᴴ)ᴴ * diagonal (fun r => ((μ r - 1 : ℝ) : ℂ)) * Uᴴ := by rw [conjTranspose_conjTranspose]
  rw [hU_eq]
  exact hsub_psd.conjTranspose_mul_mul_same Uᴴ

private lemma le_one_of_cfc_log_nonpos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) (hlog : cfc (Real.log : ℝ → ℝ) B ≤ (0 : Matrix (Fin n) (Fin n) ℂ)) :
    B ≤ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hBh := hB.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := (hBh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set μ : Fin n → ℝ := hBh.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hBh.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hBh.eigenvectorUnitary
  have hlog_eq : cfc (Real.log : ℝ → ℝ) B = U * diagonal (fun r => (Real.log (μ r) : ℂ)) * Uᴴ := by
    simpa [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hBh.cfc_eq Real.log
  have hneg_psd : (-cfc (Real.log : ℝ → ℝ) B).PosSemidef := by
    rw [Matrix.le_iff, zero_sub] at hlog
    exact hlog
  have hdiag_psd : (diagonal (fun r => ((-Real.log (μ r) : ℝ) : ℂ))).PosSemidef := by
    have hpsd := hneg_psd.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (-cfc (Real.log : ℝ → ℝ) B) * U =
        diagonal (fun r => ((-Real.log (μ r) : ℝ) : ℂ)) := by
      rw [hlog_eq]
      calc Uᴴ * -(U * diagonal (fun r => (Real.log (μ r) : ℂ)) * Uᴴ) * U
          = -((Uᴴ * U) * diagonal (fun r => (Real.log (μ r) : ℂ)) * (Uᴴ * U)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -diagonal (fun r => (Real.log (μ r) : ℂ)) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = diagonal (fun r => ((-Real.log (μ r) : ℝ) : ℂ)) := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
    rwa [heq] at hpsd
  have hμ_le1 : ∀ r, μ r ≤ 1 := by
    intro r
    have hlr : Real.log (μ r) ≤ 0 := by
      have hd := hdiag_psd.diag_nonneg (i := r)
      simp only [diagonal_apply_eq] at hd
      have h' : (0 : ℝ) ≤ -Real.log (μ r) := by exact_mod_cast hd
      linarith
    have hpos : 0 < μ r := hB.eigenvalues_pos r
    have := Real.exp_le_exp.mpr hlr
    rwa [Real.exp_zero, Real.exp_log hpos] at this
  rw [Matrix.le_iff]
  have hspec : B = U * diagonal (fun r => (μ r : ℂ)) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hBh.spectral_theorem
  have hdiff : 1 - B = U * diagonal (fun r => ((1 - μ r : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    calc 1 - U * diagonal (fun r => (μ r : ℂ)) * Uᴴ
        = U * 1 * Uᴴ - U * diagonal (fun r => (μ r : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hU1]
      _ = U * (diagonal (fun _ => (1 : ℂ)) - diagonal (fun r => (μ r : ℂ))) * Uᴴ := by
            rw [diagonal_one, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun r => ((1 - μ r : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  rw [hdiff]
  have hsub_psd : (diagonal (fun r => ((1 - μ r : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r
    have : (0 : ℝ) ≤ 1 - μ r := by linarith [hμ_le1 r]
    exact_mod_cast this
  have hU_eq : U * diagonal (fun r => ((1 - μ r : ℝ) : ℂ)) * Uᴴ =
      (Uᴴ)ᴴ * diagonal (fun r => ((1 - μ r : ℝ) : ℂ)) * Uᴴ := by rw [conjTranspose_conjTranspose]
  rw [hU_eq]
  exact hsub_psd.conjTranspose_mul_mul_same Uᴴ

open scoped Matrix.Norms.L2Operator in
private lemma order_bounds_and_amgm (n m : ℕ) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j, (A j).PosDef)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosDef)
    (hsum : ∑ j : Fin m, logInvMul X (A j) = 0) :
    (Monotone A → A ⟨0, by omega⟩ ≤ X ∧ X ≤ A ⟨m - 1, by omega⟩) ∧
    X ≤ ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m, A j := by
  have hX0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ X := nonneg_iff_posSemidef.2 hX.posSemidef
  set T := CFC.sqrt X
  have hTT : T * T = X := CFC.sqrt_mul_sqrt_self X hX0
  have hTpos : T.PosDef := isStrictlyPositive_iff_posDef.1
    (IsStrictlyPositive.sqrt X (isStrictlyPositive_iff_posDef.2 hX))
  have hT1 : T * T⁻¹ = 1 := mul_inv_of_isUnit hTpos.isUnit
  have hT2 : T⁻¹ * T = 1 := inv_mul_of_isUnit hTpos.isUnit
  let B : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => T⁻¹ * A j * T⁻¹
  have hB_pos : ∀ j, (B j).PosDef := fun j => conj_posDef (hA j) hTpos.inv
  have hB_sp : ∀ j, IsStrictlyPositive (B j) := fun j =>
    isStrictlyPositive_iff_posDef.2 (hB_pos j)
  have hsum_B : ∑ j : Fin m, CFC.log (B j) = 0 := by
    have h1 : T * (∑ j : Fin m, logInvMul X (A j)) * T⁻¹ = 0 := by
      rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
    rw [Finset.mul_sum, Finset.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [logInvMul, T, B, CFC.log]
    calc cfc Real.log (T⁻¹ * A j * T⁻¹)
        = (T * T⁻¹) * cfc Real.log (T⁻¹ * A j * T⁻¹) * (T * T⁻¹) := by
            rw [hT1, Matrix.one_mul, Matrix.mul_one]
      _ = T * (T⁻¹ * cfc Real.log (T⁻¹ * A j * T⁻¹) * T) * T⁻¹ := by
            simp only [Matrix.mul_assoc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  constructor
  · intro hmono
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨m - 1, by omega⟩
    have hB0_le : ∀ j : Fin m, CFC.log (B j0) ≤ CFC.log (B j) := by
      intro j
      have hle : j0 ≤ j := by
        show 0 ≤ j.val
        omega
      have hAj : A j0 ≤ A j := hmono hle
      have hBj : B j0 ≤ B j := conj_le_conj hAj hTpos.inv.isHermitian
      exact CFC.log_le_log hBj (hB_sp j0)
    have hB_le1 : ∀ j : Fin m, CFC.log (B j) ≤ CFC.log (B j1) := by
      intro j
      have hle : j ≤ j1 := by
        show j.val ≤ m - 1
        omega
      have hAj : A j ≤ A j1 := hmono hle
      have hBj : B j ≤ B j1 := conj_le_conj hAj hTpos.inv.isHermitian
      exact CFC.log_le_log hBj (hB_sp j)
    have hsum_lo : ∑ _j : Fin m, CFC.log (B j0) ≤ (0 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← hsum_B]
      exact Finset.sum_le_sum fun j _ => hB0_le j
    have hsum_hi : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ ∑ _j : Fin m, CFC.log (B j1) := by
      rw [← hsum_B]
      exact Finset.sum_le_sum fun j _ => hB_le1 j
    have hlog0_le : cfc (Real.log : ℝ → ℝ) (B j0) ≤ 0 := by
      rw [Finset.sum_const, Finset.card_fin] at hsum_lo
      rw [Matrix.le_iff, zero_sub] at hsum_lo ⊢
      have heq : -(cfc (Real.log : ℝ → ℝ) (B j0)) =
          ((m : ℝ)⁻¹ : ℝ) • (-(m • CFC.log (B j0))) := by
        rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul,
          inv_mul_cancel₀ (ne_of_gt hm_pos), one_smul]
        rfl
      rw [heq]
      exact hsum_lo.smul (le_of_lt (inv_pos.mpr hm_pos))
    have hlog1_ge : 0 ≤ cfc (Real.log : ℝ → ℝ) (B j1) := by
      rw [Finset.sum_const, Finset.card_fin] at hsum_hi
      rw [Matrix.le_iff, sub_zero] at hsum_hi ⊢
      have heq : cfc (Real.log : ℝ → ℝ) (B j1) = ((m : ℝ)⁻¹ : ℝ) • (m • CFC.log (B j1)) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, inv_mul_cancel₀ (ne_of_gt hm_pos), one_smul]
        rfl
      rw [heq]
      exact hsum_hi.smul (le_of_lt (inv_pos.mpr hm_pos))
    have hB0_le1 : B j0 ≤ 1 := le_one_of_cfc_log_nonpos (hB_pos j0) hlog0_le
    have h1_leB1 : 1 ≤ B j1 := one_le_of_cfc_log_nonneg (hB_pos j1) hlog1_ge
    constructor
    · have hc := conj_le_conj hB0_le1 hTpos.isHermitian
      have hlhs : T * B j0 * T = A j0 := by
        calc T * B j0 * T = (T * T⁻¹) * A j0 * (T⁻¹ * T) := by simp only [B, Matrix.mul_assoc]
          _ = A j0 := by rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
      have hrhs : T * 1 * T = X := by rw [Matrix.mul_one, hTT]
      rwa [hlhs, hrhs] at hc
    · have hc := conj_le_conj h1_leB1 hTpos.isHermitian
      have hlhs : T * 1 * T = X := by rw [Matrix.mul_one, hTT]
      have hrhs : T * B j1 * T = A j1 := by
        calc T * B j1 * T = (T * T⁻¹) * A j1 * (T⁻¹ * T) := by simp only [B, Matrix.mul_assoc]
          _ = A j1 := by rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
      rwa [hlhs, hrhs] at hc
  · -- Matrix AM-GM via operator concavity of CFC.log
    let w : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
    have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w j :=
      fun _ _ => le_of_lt (inv_pos.mpr hm_pos)
    have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin m)), w j = 1 := by
      simp only [w, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hm_pos)
    have hjensen := (CFC.concaveOn_log (A := Matrix (Fin n) (Fin n) ℂ)).le_map_sum
      (t := Finset.univ) (w := w) (p := B) hw_nonneg hw_sum (fun j _ => hB_sp j)
    have hlhs0 : ∑ j ∈ (Finset.univ : Finset (Fin m)), w j • CFC.log (B j) = 0 := by
      rw [← Finset.smul_sum, hsum_B, smul_zero]
    rw [hlhs0] at hjensen
    set M : Matrix (Fin n) (Fin n) ℂ := ∑ j : Fin m, w j • B j
    have hM_pos : M.PosDef := by
      have hsum_pos : (∑ j : Fin m, B j).PosDef := by
        let j0 : Fin m := ⟨0, by omega⟩
        have hdecomp : ∑ j : Fin m, B j = B j0 + ∑ j ∈ Finset.univ.erase j0, B j :=
          (Finset.add_sum_erase Finset.univ B (Finset.mem_univ j0)).symm
        rw [hdecomp]
        have hrest : (∑ j ∈ Finset.univ.erase j0, B j).PosSemidef := by
          refine Finset.sum_induction _ (fun (P : Matrix (Fin n) (Fin n) ℂ) => P.PosSemidef)
            (fun _ _ ha hb => ha.add hb) PosSemidef.zero (fun j _ => (hB_pos j).posSemidef)
        exact (hB_pos j0).add_posSemidef hrest
      have hMeq : M = ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m, B j := by
        simp [M, w, Finset.smul_sum]
      rw [hMeq]
      exact hsum_pos.smul (inv_pos.mpr hm_pos)
    have h1_le_M : 1 ≤ M := one_le_of_cfc_log_nonneg hM_pos hjensen
    have hc := conj_le_conj h1_le_M hTpos.isHermitian
    have hlhs : T * 1 * T = X := by rw [Matrix.mul_one, hTT]
    have hrhs : T * M * T = ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m, A j := by
      have hMeq : M = ((m : ℝ)⁻¹ : ℝ) • (T⁻¹ * (∑ j : Fin m, A j) * T⁻¹) := by
        simp only [M, w, B, ← Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hMeq, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc T * (T⁻¹ * (∑ j : Fin m, A j) * T⁻¹) * T
          = (T * T⁻¹) * (∑ j : Fin m, A j) * (T⁻¹ * T) := by simp only [Matrix.mul_assoc]
        _ = ∑ j : Fin m, A j := by rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
    rwa [hlhs, hrhs] at hc

/-! ### Part 5: Explicit Loewner-ordered non-commuting triple at m = 3, n = 2 -/

private lemma posDef_two_by_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]) *ᵥ x =
        ((a * Complex.normSq (x 0 + ((b / a : ℝ) : ℂ) * x 1) +
          ((a * c - b ^ 2) / a) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      have hM : star x ⬝ᵥ (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]) *ᵥ x =
          star (x 0) * ((a : ℂ) * x 0 + (b : ℂ) * x 1) +
          star (x 1) * ((b : ℂ) * x 0 + (c : ℂ) * x 1) := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]
      rw [hM]
      apply Complex.ext
      · simp only [RCLike.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        field_simp [ne_of_gt ha]
        ring
      · simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
    rw [hquad]
    have hpos : 0 < a * Complex.normSq (x 0 + ((b / a : ℝ) : ℂ) * x 1) +
        ((a * c - b ^ 2) / a) * Complex.normSq (x 1) := by
      have hterm1 : 0 ≤ a * Complex.normSq (x 0 + ((b / a : ℝ) : ℂ) * x 1) :=
        mul_nonneg (le_of_lt ha) (Complex.normSq_nonneg _)
      have hterm2 : 0 ≤ ((a * c - b ^ 2) / a) * Complex.normSq (x 1) :=
        mul_nonneg (le_of_lt (div_pos hdet ha)) (Complex.normSq_nonneg _)
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i <;> simp [h0, hx1]
        have h1 : 0 < a * Complex.normSq (x 0 + ((b / a : ℝ) : ℂ) * x 1) := by
          rw [hx1, mul_zero, add_zero]
          exact mul_pos ha (Complex.normSq_pos.mpr hx0)
        linarith
      · have h2 : 0 < ((a * c - b ^ 2) / a) * Complex.normSq (x 1) :=
          mul_pos (div_pos hdet ha) (Complex.normSq_pos.mpr hx1)
        linarith
    exact_mod_cast hpos

private lemma counterexample_m3 :
    ∃ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j, (A j).PosDef) ∧ Monotone A ∧
      ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧
        (∑ j : Fin 3, logInvMul X (A j) = 0) ∧
        (∀ i j : Fin 3, Commute (X⁻¹ * A i) (X⁻¹ * A j)) := by
  let A0 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 1]
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ), 0; 0, 2]
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := !![(6 : ℂ), 1; 1, 6]
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![A0, A1, A2]
  have hA0 : A0.PosDef := by
    simpa [A0] using posDef_two_by_two (a := 1) (b := 0) (c := 1) (by norm_num) (by norm_num)
  have hA1 : A1.PosDef := by
    simpa [A1] using posDef_two_by_two (a := 3) (b := 0) (c := 2) (by norm_num) (by norm_num)
  have hA2 : A2.PosDef := by
    simpa [A2] using posDef_two_by_two (a := 6) (b := 1) (c := 6) (by norm_num) (by norm_num)
  have hpos : ∀ j : Fin 3, (A j).PosDef := by
    intro j
    fin_cases j
    · exact hA0
    · exact hA1
    · exact hA2
  have h01 : A0 ≤ A1 := by
    rw [Matrix.le_iff]
    have hsub : A1 - A0 = !![((2 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A0, A1]
    rw [hsub]
    exact (posDef_two_by_two (a := 2) (b := 0) (c := 1) (by norm_num) (by norm_num)).posSemidef
  have h12 : A1 ≤ A2 := by
    rw [Matrix.le_iff]
    have hsub : A2 - A1 = !![((3 : ℝ) : ℂ), ((1 : ℝ) : ℂ); ((1 : ℝ) : ℂ), ((4 : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A1, A2]
    rw [hsub]
    exact (posDef_two_by_two (a := 3) (b := 1) (c := 4) (by norm_num) (by norm_num)).posSemidef
  have hmono : Monotone A := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h01
    · exact le_trans h01 h12
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact h12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  refine ⟨A, hpos, hmono, ?_⟩
  intro hcomm
  have htfae := tfae_characterization 2 3 (by omega) A hpos
  have htriple : ∀ i j k : Fin 3, A i * (A k)⁻¹ * A j = A j * (A k)⁻¹ * A i :=
    (htfae.out 0 2).mp hcomm
  have hA0_eq1 : A 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A0]
  have hne := htriple 1 2 0
  rw [hA0_eq1, inv_one, Matrix.mul_one] at hne
  have hentry := congrFun (congrFun hne 0) 1
  simp [A, A1, A2, Matrix.mul_apply, Fin.sum_univ_two] at hentry

end OMA.S_mo_312841_c2

open OMA.S_mo_312841_c2

theorem OMA.solution : type_of% @OMA.S_mo_312841_c2.main :=
  ⟨parent_main, tfae_characterization, order_bounds_and_amgm, counterexample_m3⟩
