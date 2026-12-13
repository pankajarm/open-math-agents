import OMAStatements.S_mo_270281
import Mathlib
-- Credit: @pankajarm

open Matrix Finset

noncomputable instance OMA.x212w7FinOE (k n : ℕ) : Fintype (Fin k ↪o Fin n) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : Fin k ↪o Fin n => (f : Fin k → Fin n))
    (fun _ _ h => DFunLike.coe_injective h))

theorem OMA.x212w7_h1 {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    det (A * B) = ∑ f : Fin k → Fin n, (∏ i, B (f i) i) * det (A.submatrix id f) := by
  rw [det_apply']
  simp only [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Finset.prod_mul_distrib]
  ring

theorem OMA.x212w7_h2 {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (f : Fin k → Fin n)
    (hf : ¬ Function.Injective f) : det (A.submatrix id f) = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact det_zero_of_column_eq hne (fun r => by simp [hij])

theorem OMA.x212w7_cb {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    det (A * B) = ∑ I : Fin k ↪o Fin n, det (A.submatrix id I) * det (B.submatrix I id) := by
  classical
  rw [OMA.x212w7_h1]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ h => by
    by_contra hc; exact h (by rw [OMA.x212w7_h2 A f hc, mul_zero]))]
  have key : ∑ f ∈ univ.filter Function.Injective, (∏ i, B (f i) i) * det (A.submatrix id f)
      = ∑ p : (Fin k ↪o Fin n) × Equiv.Perm (Fin k),
          (∏ i, B (p.1 (p.2 i)) i) * det (A.submatrix id (p.1 ∘ p.2)) := by
    symm
    refine Finset.sum_nbij (fun p => (p.1 : Fin k → Fin n) ∘ p.2) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact p.1.injective.comp p.2.injective
    · intro p _ q _ hpq
      have hr : Set.range (p.1 : Fin k → Fin n) = Set.range q.1 := by
        have h1 : Set.range ((p.1 : Fin k → Fin n) ∘ p.2) = Set.range ((q.1 : Fin k → Fin n) ∘ q.2) :=
          by simp only at hpq; rw [hpq]
        rwa [Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Equiv.range_eq_univ, Set.image_univ, Set.image_univ] at h1
      have h1 : p.1 = q.1 := (OrderEmbedding.range_inj).1 hr
      have h2 : p.2 = q.2 := by
        ext i
        have := congrFun hpq i
        simp only [Function.comp_apply] at this
        rw [h1] at this
        exact congrArg Fin.val (q.1.injective this)
      exact Prod.ext h1 h2
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      simp only [Finset.coe_univ, Set.mem_image, Set.mem_univ, true_and]
      have hcard : (Finset.univ.image f).card = k := by
        rw [Finset.card_image_of_injective _ hf]; simp
      let I := (Finset.univ.image f).orderEmbOfFin hcard
      have hmem : ∀ i, ∃ j, I j = f i := by
        intro i
        have : f i ∈ Set.range I := by
          rw [Finset.range_orderEmbOfFin]; simp
        exact this
      choose τ hτ using hmem
      have hτi : Function.Injective τ := by
        intro a b hab
        apply hf
        rw [← hτ a, ← hτ b, hab]
      let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
      refine ⟨(I, σ), ?_⟩
      funext i
      exact hτ i
    · intro p _
      rfl
  rw [key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [det_apply' (B.submatrix I id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : A.submatrix id ((I : Fin k → Fin n) ∘ σ) = (A.submatrix id I).submatrix id σ := rfl
  rw [this, det_permute']
  simp only [submatrix_apply, id]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_270281.main := by
  intro k m n A Z hA hA0 hZ J
  obtain ⟨I₀, h₀⟩ := hA0
  have hM : (A * Z.transpose).submatrix id J = A * (Z.submatrix J id).transpose := by
    ext i j
    simp [mul_apply]
  rw [hM, OMA.x212w7_cb]
  refine Finset.sum_pos' (fun I _ => ?_) ⟨I₀, Finset.mem_univ _, ?_⟩
  · have : (Z.submatrix J id).transpose.submatrix I id = (Z.submatrix J I).transpose := by
      ext; simp
    rw [this, det_transpose]
    exact mul_nonneg (hA I) (hZ J I).le
  · have : (Z.submatrix J id).transpose.submatrix I₀ id = (Z.submatrix J I₀).transpose := by
      ext; simp
    rw [this, det_transpose]
    exact mul_pos h₀ (hZ J I₀)
