import OMAStatements.S_mo_510134

open OMA.S_mo_510134

namespace OMA_mo_510134

/-! ### Part 1: Block-diagonal direct sum and stabilization on `O(n)` -/

private lemma part1_continuous (m n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      orthDirectSum p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
    Matrix.fromBlocks p.1.1 0 0 p.2.1 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm i with
  | inl i₁ =>
    cases finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply j₁).comp ((continuous_apply i₁).comp
        ((continuous_subtype_val (p := fun M : Matrix (Fin m) (Fin m) ℝ =>
          M ∈ Matrix.orthogonalGroup (Fin m) ℝ)).comp continuous_fst))
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact continuous_const
  | inr i₂ =>
    cases finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact continuous_const
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply j₂).comp ((continuous_apply i₂).comp
        ((continuous_subtype_val (p := fun M : Matrix (Fin n) (Fin n) ℝ =>
          M ∈ Matrix.orthogonalGroup (Fin n) ℝ)).comp continuous_snd))

private lemma part1_one (m n : ℕ) :
    orthDirectSum (1 : Matrix.orthogonalGroup (Fin m) ℝ)
      (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 1
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private lemma part1_mul (m n : ℕ)
    (A₁ A₂ : Matrix.orthogonalGroup (Fin m) ℝ) (B₁ B₂ : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthDirectSum (A₁ * A₂) (B₁ * B₂) =
      orthDirectSum A₁ B₁ * orthDirectSum A₂ B₂ := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A₁.1 * A₂.1) 0 0 (B₁.1 * B₂.1)) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁.1 0 0 B₁.1) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₂.1 0 0 B₂.1)
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
  simp

private lemma part1_disjoint_comm (m n : ℕ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthDirectSum A 1 * orthDirectSum 1 B = orthDirectSum A B ∧
    orthDirectSum 1 B * orthDirectSum A 1 = orthDirectSum A B := by
  constructor
  · rw [← part1_mul, mul_one, one_mul]
  · rw [← part1_mul, one_mul, mul_one]

private lemma part1_stab_cont (m n : ℕ) : Continuous (orthStab m n) := by
  unfold orthStab
  exact (part1_continuous m n).comp (continuous_id.prodMk continuous_const)

private lemma part1_stab_inj (m n : ℕ) : Function.Injective (orthStab m n) := by
  intro A B h
  have hval := congrArg Subtype.val h
  apply Subtype.ext
  ext i j
  have hij := congrFun (congrFun hval (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  simpa [orthStab, orthDirectSum, Matrix.reindex_apply] using hij

/-! ### Part 2: Explicit 2-block rotation homotopies in `O(2n)` -/

private lemma part2_rot_cont (n : ℕ) : Continuous (blockRot n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun θ : ℝ =>
    Matrix.fromBlocks
      (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((-Real.sin θ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.sin θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.cos θ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  cases finSumFinEquiv.symm i with
  | inl i₁ =>
    cases finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_cos.mul continuous_const
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_sin.neg.mul continuous_const
  | inr i₂ =>
    cases finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_sin.mul continuous_const
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      exact Real.continuous_cos.mul continuous_const

private lemma part2_rot_zero (n : ℕ) : blockRot n 0 = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (Real.cos 0 • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((-Real.sin 0) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.sin 0 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.cos 0 • (1 : Matrix (Fin n) (Fin n) ℝ))) = 1
  simp [Real.cos_zero, Real.sin_zero, Matrix.fromBlocks_one, Matrix.reindex_apply]

private lemma part2_rot_conj (n : ℕ)
    (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockRot n (Real.pi / 2) * orthDirectSum A B * (blockRot n (Real.pi / 2))⁻¹ =
      orthDirectSum B A := by
  apply Subtype.ext
  have hinv : ((blockRot n (Real.pi / 2))⁻¹ : Matrix.orthogonalGroup (Fin (n + n)) ℝ).1 =
      (blockRot n (Real.pi / 2)).1.transpose := by
    change star (blockRot n (Real.pi / 2)).1 = _
    rfl
  change (blockRot n (Real.pi / 2)).1 * (orthDirectSum A B).1 *
      ((blockRot n (Real.pi / 2))⁻¹ : Matrix.orthogonalGroup (Fin (n + n)) ℝ).1 =
    (orthDirectSum B A).1
  rw [hinv]
  simp only [blockRot, orthDirectSum, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
    one_smul, neg_smul]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private lemma part2_homotopy_H (n : ℕ) :
    ∃ H : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
        Matrix.orthogonalGroup (Fin (n + n)) ℝ,
      Continuous H ∧
      (∀ A B, H (0, A, B) = orthDirectSum (A * B) 1) ∧
      (∀ A B, H (1, A, B) = orthDirectSum A B) := by
  let rot : unitInterval → Matrix.orthogonalGroup (Fin (n + n)) ℝ :=
    fun t => blockRot n ((t : ℝ) * (Real.pi / 2))
  have hrot : Continuous rot :=
    (part2_rot_cont n).comp (continuous_subtype_val.mul continuous_const)
  refine ⟨fun p => orthDirectSum p.2.1 1 * rot p.1 * orthDirectSum p.2.2 1 * (rot p.1)⁻¹, ?_, ?_, ?_⟩
  · have hA : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.2.1 1) :=
      (part1_stab_cont n n).comp (continuous_fst.comp continuous_snd)
    have hB : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.2.2 1) :=
      (part1_stab_cont n n).comp (continuous_snd.comp continuous_snd)
    have hR : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => rot p.1) :=
      hrot.comp continuous_fst
    have hRinv : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => (rot p.1)⁻¹) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => (rot p.1).1 j i)
      exact (continuous_apply i).comp ((continuous_apply j).comp
        ((continuous_subtype_val (p := fun M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ =>
          M ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ)).comp hR))
    exact ((hA.mul hR).mul hB).mul hRinv
  · intro A B
    dsimp only
    have h0 : rot 0 = 1 := by simp [rot, part2_rot_zero]
    rw [h0, mul_one, inv_one, mul_one, ← part1_mul, mul_one]
  · intro A B
    dsimp only
    have h1 : rot 1 = blockRot n (Real.pi / 2) := by simp [rot]
    rw [h1, mul_assoc (orthDirectSum A 1), mul_assoc (orthDirectSum A 1),
      part2_rot_conj, (part1_disjoint_comm n n A B).1]

private lemma part2_homotopy_K (n : ℕ) :
    ∃ K : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
        Matrix.orthogonalGroup (Fin (n + n)) ℝ,
      Continuous K ∧
      (∀ A B, K (0, A, B) = orthDirectSum A B) ∧
      (∀ A B, K (1, A, B) = orthDirectSum B A) := by
  let rot : unitInterval → Matrix.orthogonalGroup (Fin (n + n)) ℝ :=
    fun t => blockRot n ((t : ℝ) * (Real.pi / 2))
  have hrot : Continuous rot :=
    (part2_rot_cont n).comp (continuous_subtype_val.mul continuous_const)
  refine ⟨fun p => rot p.1 * orthDirectSum p.2.1 p.2.2 * (rot p.1)⁻¹, ?_, ?_, ?_⟩
  · have hAB : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => orthDirectSum p.2.1 p.2.2) :=
      (part1_continuous n n).comp continuous_snd
    have hR : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => rot p.1) :=
      hrot.comp continuous_fst
    have hRinv : Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => (rot p.1)⁻¹) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun p : unitInterval × Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => (rot p.1).1 j i)
      exact (continuous_apply i).comp ((continuous_apply j).comp
        ((continuous_subtype_val (p := fun M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ =>
          M ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ)).comp hR))
    exact (hR.mul hAB).mul hRinv
  · intro A B
    dsimp only
    have h0 : rot 0 = 1 := by simp [rot, part2_rot_zero]
    rw [h0, one_mul, inv_one, mul_one]
  · intro A B
    dsimp only
    have h1 : rot 1 = blockRot n (Real.pi / 2) := by simp [rot]
    rw [h1, part2_rot_conj]

/-! ### Part 3: `E_infty` injection-operad action on `O = colim O(n)` -/

private lemma infDot_zero_left (y : ℕ →₀ ℝ) : infDot 0 y = 0 := by
  simp [infDot]

private lemma infDot_zero_right (x : ℕ →₀ ℝ) : infDot x 0 = 0 := by
  simp [infDot]

private lemma infDot_add_left (x₁ x₂ y : ℕ →₀ ℝ) :
    infDot (x₁ + x₂) y = infDot x₁ y + infDot x₂ y := by
  unfold infDot
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

private lemma infDot_add_right (x y₁ y₂ : ℕ →₀ ℝ) :
    infDot x (y₁ + y₂) = infDot x y₁ + infDot x y₂ := by
  unfold infDot
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

private lemma infDot_smul_left (c : ℝ) (x y : ℕ →₀ ℝ) :
    infDot (c • x) y = c * infDot x y := by
  unfold infDot
  rw [Finsupp.sum_smul_index' (by intro _; simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma infDot_smul_right (c : ℝ) (x y : ℕ →₀ ℝ) :
    infDot x (c • y) = c * infDot x y := by
  unfold infDot
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma infDot_single_left (i : ℕ) (a : ℝ) (y : ℕ →₀ ℝ) :
    infDot (Finsupp.single i a) y = a * y i := by
  unfold infDot
  rw [Finsupp.sum_single_index (by simp)]

private lemma infDot_single_right (x : ℕ →₀ ℝ) (j : ℕ) (b : ℝ) :
    infDot x (Finsupp.single j b) = x j * b := by
  unfold infDot
  by_cases hj : j ∈ x.support
  · rw [Finsupp.sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
    · intro h; exact absurd hj h
  · rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [Finsupp.single_eq_of_ne hij]

private lemma infDot_embDomain (ι : ℕ ↪ ℕ) (x y : ℕ →₀ ℝ) :
    infDot (Finsupp.embDomain ι x) (Finsupp.embDomain ι y) = infDot x y := by
  unfold infDot
  rw [Finsupp.sum_embDomain]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finsupp.embDomain_apply_self]

private lemma infDot_embDomain_single_not_mem (ι : ℕ ↪ ℕ) (x : ℕ →₀ ℝ) (j : ℕ)
    (hj : j ∉ Set.range ι) :
    infDot (Finsupp.embDomain ι x) (Finsupp.single j 1) = 0 := by
  rw [infDot_single_right, mul_one, Finsupp.embDomain_notin_range _ _ _ hj]

private lemma infDot_single_embDomain_not_mem (ι : ℕ ↪ ℕ) (j : ℕ) (y : ℕ →₀ ℝ)
    (hj : j ∉ Set.range ι) :
    infDot (Finsupp.single j 1) (Finsupp.embDomain ι y) = 0 := by
  rw [infDot_single_left, one_mul, Finsupp.embDomain_notin_range _ _ _ hj]

private lemma pushOrth_single_range (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (m : ℕ) :
    pushOrth ι T (Finsupp.single (ι m) 1) = Finsupp.embDomain ι (T (Finsupp.single m 1)) := by
  unfold pushOrth
  rw [Finsupp.lsum_single]
  have hex : ∃ k : ℕ, ι k = ι m := ⟨m, rfl⟩
  rw [dif_pos hex]
  have hch : Classical.choose hex = m := ι.injective (Classical.choose_spec hex)
  simp [hch]

private lemma pushOrth_single_not_range (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (j : ℕ)
    (hj : j ∉ Set.range ι) :
    pushOrth ι T (Finsupp.single j 1) = Finsupp.single j 1 := by
  unfold pushOrth
  rw [Finsupp.lsum_single]
  have hnex : ¬ ∃ k : ℕ, ι k = j := fun ⟨k, hk⟩ => hj ⟨k, hk⟩
  rw [dif_neg hnex]
  simp

private lemma embDomain_smul (ι : ℕ ↪ ℕ) (c : ℝ) (v : ℕ →₀ ℝ) :
    Finsupp.embDomain ι (c • v) = c • Finsupp.embDomain ι v := by
  ext k
  by_cases hk : k ∈ Set.range ι
  · rcases hk with ⟨m, rfl⟩
    simp [Finsupp.embDomain_apply_self]
  · simp [Finsupp.embDomain_of_notMem_range _ _ _ hk]

private lemma embDomain_trans (ι₁ ι₂ : ℕ ↪ ℕ) (v : ℕ →₀ ℝ) :
    Finsupp.embDomain (ι₁.trans ι₂) v = Finsupp.embDomain ι₂ (Finsupp.embDomain ι₁ v) := by
  ext k
  by_cases hk : k ∈ Set.range (ι₁.trans ι₂)
  · rcases hk with ⟨m, rfl⟩
    change Finsupp.embDomain (ι₁.trans ι₂) v ((ι₁.trans ι₂) m) =
      Finsupp.embDomain ι₂ (Finsupp.embDomain ι₁ v) (ι₂ (ι₁ m))
    rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hk]
    by_cases hk₂ : k ∈ Set.range ι₂
    · rcases hk₂ with ⟨j, rfl⟩
      have hj : j ∉ Set.range ι₁ := fun ⟨m, hm⟩ => hk ⟨m, by simp [hm]⟩
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range _ _ _ hj]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hk₂]

private lemma pushOrth_embDomain (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) (v : ℕ →₀ ℝ) :
    pushOrth ι T (Finsupp.embDomain ι v) = Finsupp.embDomain ι (T v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ =>
    rw [Finsupp.embDomain_add, map_add, h₁, h₂, map_add, Finsupp.embDomain_add]
  | single m a =>
    rw [Finsupp.embDomain_single]
    rw [show Finsupp.single (ι m) a = a • Finsupp.single (ι m) 1 by simp]
    rw [show Finsupp.single m a = a • Finsupp.single m 1 by simp]
    rw [map_smul, pushOrth_single_range, map_smul, embDomain_smul]

private lemma part3_push_isInfOrth (ι : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ))
    (hT : IsInfOrth T) : IsInfOrth (pushOrth ι T) := by
  rcases hT with ⟨hdot, N, hN⟩
  constructor
  · intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp [infDot_zero_left]
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, infDot_add_left, infDot_add_left, h₁, h₂]
    | single i a =>
      induction y using Finsupp.induction_linear with
      | zero => simp [infDot_zero_right]
      | add y₁ y₂ h₁ h₂ =>
        rw [map_add, infDot_add_right, infDot_add_right, h₁, h₂]
      | single j b =>
        rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp]
        rw [show Finsupp.single j b = b • Finsupp.single j 1 by simp]
        simp only [map_smul, infDot_smul_left, infDot_smul_right]
        congr 2
        by_cases hi : i ∈ Set.range ι <;> by_cases hj : j ∈ Set.range ι
        · rcases hi with ⟨m, rfl⟩; rcases hj with ⟨n, rfl⟩
          rw [pushOrth_single_range, pushOrth_single_range, infDot_embDomain, hdot,
            infDot_single_left, infDot_single_left, one_mul, one_mul]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [Finsupp.single_eq_of_ne hmn, Finsupp.single_eq_of_ne (fun h => hmn (ι.injective h))]
        · rcases hi with ⟨m, rfl⟩
          rw [pushOrth_single_range, pushOrth_single_not_range _ _ _ hj,
            infDot_embDomain_single_not_mem _ _ _ hj, infDot_single_left, one_mul]
          have hne : ι m ≠ j := fun h => hj ⟨m, h⟩
          simp [Finsupp.single_eq_of_ne hne]
        · rcases hj with ⟨n, rfl⟩
          rw [pushOrth_single_not_range _ _ _ hi, pushOrth_single_range,
            infDot_single_embDomain_not_mem _ _ _ hi, infDot_single_left, one_mul]
          have hne : i ≠ ι n := fun h => hi ⟨n, h.symm⟩
          simp [Finsupp.single_eq_of_ne hne]
        · rw [pushOrth_single_not_range _ _ _ hi, pushOrth_single_not_range _ _ _ hj]
  · refine ⟨((Finset.range N).image ι).sup id + 1, ?_⟩
    intro k hk
    by_cases hkr : k ∈ Set.range ι
    · rcases hkr with ⟨m, rfl⟩
      have hmN : N ≤ m := by
        by_contra hlt
        have hmem : ι m ∈ (Finset.range N).image ι :=
          Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
        have hle : ι m ≤ ((Finset.range N).image ι).sup id :=
          Finset.le_sup (f := id) hmem
        omega
      rw [pushOrth_single_range, hN m hmN, Finsupp.embDomain_single]
    · exact pushOrth_single_not_range _ _ _ hkr

private lemma part3_push_one (ι : ℕ ↪ ℕ) : pushOrth ι 1 = 1 := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    by_cases hj : j ∈ Set.range ι
    · rcases hj with ⟨m, rfl⟩
      rw [pushOrth_single_range, Module.End.one_apply, Module.End.one_apply, Finsupp.embDomain_single]
    · rw [pushOrth_single_not_range _ _ _ hj, Module.End.one_apply]

private lemma part3_push_mul (ι : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth ι (T₁ * T₂) = pushOrth ι T₁ * pushOrth ι T₂ := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    by_cases hj : j ∈ Set.range ι
    · rcases hj with ⟨m, rfl⟩
      rw [Module.End.mul_apply, pushOrth_single_range, pushOrth_single_range,
        pushOrth_embDomain, Module.End.mul_apply]
    · rw [Module.End.mul_apply, pushOrth_single_not_range _ _ _ hj,
        pushOrth_single_not_range _ _ _ hj, pushOrth_single_not_range _ _ _ hj]

private lemma part3_push_refl (T : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth (Function.Embedding.refl ℕ) T = T := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    have h := pushOrth_single_range (Function.Embedding.refl ℕ) T j
    simpa using h

private lemma part3_push_trans (ι₁ ι₂ : ℕ ↪ ℕ) (T : Module.End ℝ (ℕ →₀ ℝ)) :
    pushOrth (ι₁.trans ι₂) T = pushOrth ι₂ (pushOrth ι₁ T) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    by_cases hj : j ∈ Set.range (ι₁.trans ι₂)
    · rcases hj with ⟨m, rfl⟩
      rw [pushOrth_single_range]
      change Finsupp.embDomain (ι₁.trans ι₂) (T (Finsupp.single m 1)) =
        pushOrth ι₂ (pushOrth ι₁ T) (Finsupp.single (ι₂ (ι₁ m)) 1)
      rw [pushOrth_single_range, pushOrth_single_range, embDomain_trans]
    · rw [pushOrth_single_not_range _ _ _ hj]
      by_cases hj₂ : j ∈ Set.range ι₂
      · rcases hj₂ with ⟨k, rfl⟩
        have hk : k ∉ Set.range ι₁ := fun ⟨m, hm⟩ => hj ⟨m, by simp [hm]⟩
        rw [pushOrth_single_range, pushOrth_single_not_range _ _ _ hk, Finsupp.embDomain_single]
      · rw [pushOrth_single_not_range _ _ _ hj₂]

private lemma pushOrth_embDomain_disjoint (ι₁ ι₂ : ℕ ↪ ℕ) (T₁ : Module.End ℝ (ℕ →₀ ℝ))
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) (v : ℕ →₀ ℝ) :
    pushOrth ι₁ T₁ (Finsupp.embDomain ι₂ v) = Finsupp.embDomain ι₂ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ =>
    rw [Finsupp.embDomain_add, map_add, h₁, h₂]
  | single m a =>
    rw [Finsupp.embDomain_single, show Finsupp.single (ι₂ m) a = a • Finsupp.single (ι₂ m) 1 by simp,
      map_smul]
    have hnot : ι₂ m ∉ Set.range ι₁ :=
      Set.disjoint_right.mp hdisj ⟨m, rfl⟩
    rw [pushOrth_single_not_range _ _ _ hnot]

private lemma part3_push_disjoint_comm (ι₁ ι₂ : ℕ ↪ ℕ) (T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ))
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) :
    pushOrth ι₁ T₁ * pushOrth ι₂ T₂ = pushOrth ι₂ T₂ * pushOrth ι₁ T₁ := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    rw [Module.End.mul_apply, Module.End.mul_apply]
    by_cases hj₁ : j ∈ Set.range ι₁
    · rcases hj₁ with ⟨m, rfl⟩
      have hnot₂ : ι₁ m ∉ Set.range ι₂ := Set.disjoint_left.mp hdisj ⟨m, rfl⟩
      rw [pushOrth_single_not_range _ _ _ hnot₂, pushOrth_single_range,
        pushOrth_embDomain_disjoint _ _ _ hdisj.symm]
    · by_cases hj₂ : j ∈ Set.range ι₂
      · rcases hj₂ with ⟨n, rfl⟩
        rw [pushOrth_single_range, pushOrth_single_not_range _ _ _ hj₁,
          pushOrth_embDomain_disjoint _ _ _ hdisj, pushOrth_single_range]
      · rw [pushOrth_single_not_range _ _ _ hj₂, pushOrth_single_not_range _ _ _ hj₁,
          pushOrth_single_not_range _ _ _ hj₂]

private lemma isInfOrth_one : IsInfOrth (1 : Module.End ℝ (ℕ →₀ ℝ)) :=
  ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩

private lemma isInfOrth_mul {T₁ T₂ : Module.End ℝ (ℕ →₀ ℝ)}
    (h₁ : IsInfOrth T₁) (h₂ : IsInfOrth T₂) : IsInfOrth (T₁ * T₂) := by
  rcases h₁ with ⟨hd₁, N₁, hN₁⟩
  rcases h₂ with ⟨hd₂, N₂, hN₂⟩
  refine ⟨fun x y => ?_, max N₁ N₂, fun k hk => ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, hd₁, hd₂]
  · rw [Module.End.mul_apply, hN₂ k (le_trans (le_max_right _ _) hk),
      hN₁ k (le_trans (le_max_left _ _) hk)]

private lemma list_prod_perm_of_pairwise_comm {M : Type*} [Monoid M] :
    ∀ {L₁ L₂ : List M}, L₁.Perm L₂ →
      L₁.Pairwise (fun a b => a * b = b * a) → L₁.prod = L₂.prod := by
  intro L₁ L₂ hperm
  induction hperm with
  | nil => intro _; rfl
  | cons a hp ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    rw [List.prod_cons, List.prod_cons, ih hpair.2]
  | swap x y L =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    have hxy : y * x = x * y := hpair.1 x List.mem_cons_self
    rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
      hxy]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    intro hpair
    have hpair₂ := (hp₁.pairwise_iff (fun {_ _} h => h.symm)).mp hpair
    rw [ih₁ hpair, ih₂ hpair₂]

private lemma part3_operad (k : ℕ) (φ : Fin k → (ℕ ↪ ℕ)) (T : Fin k → Module.End ℝ (ℕ →₀ ℝ))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j)))
    (hT : ∀ i, IsInfOrth (T i)) :
    IsInfOrth ((List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod) ∧
    ∀ σ : Equiv.Perm (Fin k),
      (List.ofFn fun i : Fin k => pushOrth (φ (σ i)) (T (σ i))).prod =
      (List.ofFn fun i : Fin k => pushOrth (φ i) (T i)).prod := by
  let f : Fin k → Module.End ℝ (ℕ →₀ ℝ) := fun i => pushOrth (φ i) (T i)
  constructor
  · have hall : ∀ A ∈ List.ofFn f, IsInfOrth A := by
      intro A hA
      rw [List.mem_ofFn] at hA
      rcases hA with ⟨i, rfl⟩
      exact part3_push_isInfOrth (φ i) (T i) (hT i)
    generalize List.ofFn f = L at hall ⊢
    induction L with
    | nil => exact isInfOrth_one
    | cons a t ih =>
      rw [List.prod_cons]
      exact isInfOrth_mul (hall a List.mem_cons_self)
        (ih (fun b hb => hall b (List.mem_cons_of_mem a hb)))
  · intro σ
    have hperm : (List.ofFn (fun i : Fin k => f (σ i))).Perm (List.ofFn f) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      have hfin : ((List.finRange k).map σ).Perm (List.finRange k) := by
        rw [List.perm_ext_iff_of_nodup
          ((List.nodup_finRange k).map σ.injective) (List.nodup_finRange k)]
        intro x
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm x, σ.apply_symm_apply x⟩
      have h := hfin.map f
      rwa [List.map_map] at h
    have hpair : (List.ofFn (fun i : Fin k => f (σ i))).Pairwise (fun a b => a * b = b * a) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_ofFn] at ha hb
      simp only [List.getElem_ofFn]
      have hne : σ ⟨a, ha⟩ ≠ σ ⟨b, hb⟩ := fun h => by
        have := σ.injective h
        have : a = b := congrArg Fin.val this
        omega
      exact part3_push_disjoint_comm _ _ _ _ (hdisj _ _ hne)
    exact list_prod_perm_of_pairwise_comm hperm hpair

/-! ### Part 3 (final): `embedOrth n` -/

private lemma embedOrth_single_lt (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (j : ℕ) (hj : j < n) :
    embedOrth n A (Finsupp.single j 1) =
      ∑ i : Fin n, A.1 i ⟨j, hj⟩ • Finsupp.single (i : ℕ) (1 : ℝ) := by
  unfold embedOrth
  rw [Finsupp.lsum_single, dif_pos hj]
  simp

private lemma embedOrth_single_ge (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (j : ℕ) (hj : ¬ j < n) :
    embedOrth n A (Finsupp.single j 1) = Finsupp.single j 1 := by
  unfold embedOrth
  rw [Finsupp.lsum_single, dif_neg hj]
  simp

private lemma part3_embed_isInfOrth (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsInfOrth (embedOrth n A) := by
  have hAtA : A.1.transpose * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp A.2
  constructor
  · intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp [infDot_zero_left]
    | add x₁ x₂ h₁ h₂ => rw [map_add, infDot_add_left, infDot_add_left, h₁, h₂]
    | single j₁ a =>
      induction y using Finsupp.induction_linear with
      | zero => simp [infDot_zero_right]
      | add y₁ y₂ h₁ h₂ => rw [map_add, infDot_add_right, infDot_add_right, h₁, h₂]
      | single j₂ b =>
        rw [show Finsupp.single j₁ a = a • Finsupp.single j₁ 1 by simp]
        rw [show Finsupp.single j₂ b = b • Finsupp.single j₂ 1 by simp]
        simp only [map_smul, infDot_smul_left, infDot_smul_right]
        congr 2
        by_cases h₁ : j₁ < n <;> by_cases h₂ : j₂ < n
        · rw [embedOrth_single_lt n A j₁ h₁, embedOrth_single_lt n A j₂ h₂]
          have hsum_left : ∀ (S : Finset (Fin n)) (u : Fin n → (ℕ →₀ ℝ)) (v : ℕ →₀ ℝ),
              infDot (∑ i ∈ S, u i) v = ∑ i ∈ S, infDot (u i) v := by
            intro S u v
            induction S using Finset.cons_induction with
            | empty => simp [infDot_zero_left]
            | cons c s hc ih =>
              rw [Finset.sum_cons, Finset.sum_cons, infDot_add_left, ih]
          have hsum_right : ∀ (S : Finset (Fin n)) (u : ℕ →₀ ℝ) (v : Fin n → (ℕ →₀ ℝ)),
              infDot u (∑ i ∈ S, v i) = ∑ i ∈ S, infDot u (v i) := by
            intro S u v
            induction S using Finset.cons_induction with
            | empty => simp [infDot_zero_right]
            | cons c s hc ih =>
              rw [Finset.sum_cons, Finset.sum_cons, infDot_add_right, ih]
          rw [hsum_left]
          have hinner : (∑ i : Fin n, infDot (A.1 i ⟨j₁, h₁⟩ • Finsupp.single (i : ℕ) 1)
              (∑ k : Fin n, A.1 k ⟨j₂, h₂⟩ • Finsupp.single (k : ℕ) 1)) =
              ∑ i : Fin n, A.1 i ⟨j₁, h₁⟩ * A.1 i ⟨j₂, h₂⟩ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [infDot_smul_left, hsum_right, Finset.sum_eq_single i]
            · rw [infDot_smul_right, infDot_single_left, one_mul, Finsupp.single_eq_same, mul_one]
            · intro k _ hki
              rw [infDot_smul_right, infDot_single_left, one_mul,
                Finsupp.single_eq_of_ne (by intro h; exact hki (Fin.ext h.symm)), mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hinner]
          have hentry := congrFun (congrFun hAtA ⟨j₁, h₁⟩) ⟨j₂, h₂⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
          rw [hentry, infDot_single_left, one_mul]
          by_cases heq : j₁ = j₂
          · subst heq; simp
          · have hne : (⟨j₁, h₁⟩ : Fin n) ≠ ⟨j₂, h₂⟩ := fun h => heq (congrArg Fin.val h)
            simp [hne, Finsupp.single_eq_of_ne heq]
        · rw [embedOrth_single_lt n A j₁ h₁, embedOrth_single_ge n A j₂ h₂,
            infDot_single_right, mul_one, infDot_single_left, one_mul,
            Finsupp.single_eq_of_ne (by omega : j₁ ≠ j₂)]
          rw [Finsupp.finset_sum_apply]
          apply Finset.sum_eq_zero
          intro i _
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega : j₂ ≠ (i : ℕ)), smul_zero]
        · rw [embedOrth_single_ge n A j₁ h₁, embedOrth_single_lt n A j₂ h₂,
            infDot_single_left, one_mul, infDot_single_left, one_mul,
            Finsupp.single_eq_of_ne (by omega : j₁ ≠ j₂)]
          rw [Finsupp.finset_sum_apply]
          apply Finset.sum_eq_zero
          intro i _
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega : j₁ ≠ (i : ℕ)), smul_zero]
        · rw [embedOrth_single_ge n A j₁ h₁, embedOrth_single_ge n A j₂ h₂]
  · exact ⟨n, fun k hk => embedOrth_single_ge n A k (by omega)⟩

private lemma part3_embed_one (n : ℕ) : embedOrth n 1 = 1 := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    by_cases hj : j < n
    · rw [embedOrth_single_lt n 1 j hj, Module.End.one_apply]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
      · change (1 : Matrix (Fin n) (Fin n) ℝ) ⟨j, hj⟩ ⟨j, hj⟩ • Finsupp.single j 1 = _
        simp
      · intro i _ hne
        change (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨j, hj⟩ • Finsupp.single (i : ℕ) 1 = 0
        rw [Matrix.one_apply_ne hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [embedOrth_single_ge n 1 j hj, Module.End.one_apply]

private lemma part3_embed_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    embedOrth n (A * B) = embedOrth n A * embedOrth n B := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j 1 by simp, map_smul, map_smul]
    congr 1
    by_cases hj : j < n
    · rw [Module.End.mul_apply, embedOrth_single_lt n (A * B) j hj,
        embedOrth_single_lt n B j hj, map_sum]
      simp only [map_smul]
      have hterm : ∀ k : Fin n,
          embedOrth n A (Finsupp.single (k : ℕ) 1) =
            ∑ i : Fin n, A.1 i k • Finsupp.single (i : ℕ) (1 : ℝ) := fun k => by
        rw [embedOrth_single_lt n A k.1 k.2]
      simp only [hterm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (A.1 * B.1) i ⟨j, hj⟩ • Finsupp.single (i : ℕ) 1 = _
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    · rw [Module.End.mul_apply, embedOrth_single_ge n (A * B) j hj,
        embedOrth_single_ge n B j hj, embedOrth_single_ge n A j hj]

private lemma part3_embed_inj (n : ℕ) : Function.Injective (embedOrth n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have h1 := congrArg (fun T : Module.End ℝ (ℕ →₀ ℝ) => (T (Finsupp.single (j : ℕ) 1)) (i : ℕ)) h
  rw [embedOrth_single_lt n A j.1 j.2, embedOrth_single_lt n B j.1 j.2] at h1
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro k _ hki
    rw [Finsupp.single_eq_of_ne (fun h => hki (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hki
    rw [Finsupp.single_eq_of_ne (fun h => hki (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

end OMA_mo_510134

theorem OMA.solution : type_of% @OMA.S_mo_510134.main :=
  ⟨fun m n =>
    ⟨OMA_mo_510134.part1_continuous m n,
     OMA_mo_510134.part1_one m n,
     OMA_mo_510134.part1_mul m n,
     OMA_mo_510134.part1_disjoint_comm m n,
     OMA_mo_510134.part1_stab_cont m n,
     OMA_mo_510134.part1_stab_inj m n⟩,
   fun n =>
    ⟨OMA_mo_510134.part2_rot_cont n,
     OMA_mo_510134.part2_rot_zero n,
     OMA_mo_510134.part2_rot_conj n,
     OMA_mo_510134.part2_homotopy_H n,
     OMA_mo_510134.part2_homotopy_K n⟩,
   ⟨OMA_mo_510134.part3_push_isInfOrth,
    OMA_mo_510134.part3_push_one,
    OMA_mo_510134.part3_push_mul,
    OMA_mo_510134.part3_push_refl,
    OMA_mo_510134.part3_push_trans,
    OMA_mo_510134.part3_push_disjoint_comm,
    OMA_mo_510134.part3_operad,
    fun n =>
      ⟨OMA_mo_510134.part3_embed_isInfOrth n,
       OMA_mo_510134.part3_embed_one n,
       OMA_mo_510134.part3_embed_mul n,
       OMA_mo_510134.part3_embed_inj n⟩⟩⟩
