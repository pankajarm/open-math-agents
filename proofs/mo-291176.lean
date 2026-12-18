import OMAStatements.S_mo_291176

noncomputable section

namespace OMA_mo_291176_Proof

open OMA.S_mo_291176 MeasureTheory
open scoped ENNReal

private lemma summable_mul_of_mem {α : Type*} (z : lp (fun _ : α => ℝ) (⊤ : ℝ≥0∞))
    (y : lp (fun _ : α => ℝ) 1) :
    Summable (fun i => z i * y i) := by
  have hy : Summable (fun i => ‖y i‖) := by
    have h := lp.memℓp y
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at h
    simpa using h
  refine Summable.of_norm_bounded (g := fun i => ‖z‖ * ‖y i‖) (hy.mul_left ‖z‖) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z i) (norm_nonneg _)

private lemma norm_tsum_mul_le {α : Type*} (z : lp (fun _ : α => ℝ) (⊤ : ℝ≥0∞))
    (y : lp (fun _ : α => ℝ) 1) :
    ‖∑' i, z i * y i‖ ≤ ‖z‖ * ‖y‖ := by
  have hy : Summable (fun i => ‖y i‖) := by
    have h := lp.memℓp y
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at h
    simpa using h
  have h1 : ‖∑' i, z i * y i‖ ≤ ∑' i, ‖z i * y i‖ := norm_tsum_le_tsum_norm
    (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hy.mul_left ‖z‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z i) (norm_nonneg _))
  have h2 : ∑' i, ‖z i * y i‖ ≤ ∑' i, ‖z‖ * ‖y i‖ := by
    refine Summable.tsum_le_tsum (fun i => ?_) ?_ (hy.mul_left ‖z‖)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z i) (norm_nonneg _)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hy.mul_left ‖z‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z i) (norm_nonneg _)
  have h3 : ∑' i, ‖z‖ * ‖y i‖ = ‖z‖ * ‖y‖ := by
    rw [tsum_mul_left]
    congr 1
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp
  exact le_trans h1 (le_trans h2 h3.le)

private def pairCLM {α : Type*} (z : lp (fun _ : α => ℝ) (⊤ : ℝ≥0∞)) :
    lp (fun _ : α => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' i, z i * y i
      map_add' := fun y₁ y₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_mul_of_mem z y₁).tsum_add (summable_mul_of_mem z y₂)
      map_smul' := fun c y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : (fun i => z i * (c * y i)) = fun i => c * (z i * y i) := by
          ext i; ring
        rw [this, tsum_mul_left] }
    ‖z‖
    (fun y => norm_tsum_mul_le z y)

private lemma besov_of_le {p q : ℝ≥0∞} {s : ℝ} {a x : Idx → ℝ}
    (ha : ∀ i, 0 < a i) (hbes : besov p q s a)
    {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C * a i) :
    besov p q s x := by
  rcases hbes with ⟨r, hrq, hrb⟩
  refine ⟨fun j => C * r j, hrq.const_mul C, fun j => ?_⟩
  have hrow : 0 ≤ row p s j := by
    unfold row
    exact Real.rpow_nonneg (by norm_num) _
  have hmono :
      eLpNorm (fun k : ℤ => row p s j * x (j, k)) p Measure.count ≤
      eLpNorm (fun k : ℤ => C • (row p s j * a (j, k))) p Measure.count := by
    refine eLpNorm_mono_enorm fun k => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg hrow, smul_eq_mul, abs_mul, abs_of_nonneg hC,
      abs_mul, abs_of_nonneg hrow, abs_of_nonneg (ha (j, k)).le]
    have hxk := hx (j, k)
    rw [Real.norm_eq_abs] at hxk
    nlinarith
  have hsmul :
      eLpNorm (fun k : ℤ => C • (row p s j * a (j, k))) p Measure.count =
      ENNReal.ofReal C * eLpNorm (fun k : ℤ => row p s j * a (j, k)) p Measure.count := by
    change eLpNorm (C • fun k : ℤ => row p s j * a (j, k)) p Measure.count = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC]
  calc
    eLpNorm (fun k : ℤ => row p s j * x (j, k)) p Measure.count
      ≤ eLpNorm (fun k : ℤ => C • (row p s j * a (j, k))) p Measure.count := hmono
    _ = ENNReal.ofReal C * eLpNorm (fun k : ℤ => row p s j * a (j, k)) p Measure.count := hsmul
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (r j) := by
        gcongr
        exact hrb j
    _ = ENNReal.ofReal (C * r j) := (ENNReal.ofReal_mul hC).symm

end OMA_mo_291176_Proof

theorem OMA.solution : type_of% @OMA.S_mo_291176.main := by
  intro p q P Q s t _hp _hq _hP _hQ a b ha hb hbesa hbesb ψ l r hl hlr hdense A B T hA hB hT
  let L : OMA.S_mo_291176.Coeff →ₗ[ℝ] StrongDual ℝ OMA.S_mo_291176.S₂ :=
    { toFun := fun z => (OMA_mo_291176_Proof.pairCLM z).comp T
      map_add' := fun z₁ z₂ => by
        ext f
        change ∑' k, (z₁ + z₂) k * (T f) k =
          (∑' k, z₁ k * (T f) k) + (∑' k, z₂ k * (T f) k)
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (OMA_mo_291176_Proof.summable_mul_of_mem z₁ (T f)).tsum_add
          (OMA_mo_291176_Proof.summable_mul_of_mem z₂ (T f))
      map_smul' := fun c z => by
        ext f
        change ∑' k, (c • z) k * (T f) k = c * (∑' k, z k * (T f) k)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact tsum_mul_left }
  have hL_eval : ∀ z i j, L z (l (ψ i) (ψ j)) = z (i, j) * (a i * b j) := by
    intro z i j
    change ∑' k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx,
      z k * T (l (ψ i) (ψ j)) k = z (i, j) * (a i * b j)
    rw [tsum_eq_single (i, j)]
    · rw [hT, hA, hB]
      simp
    · rintro ⟨i', j'⟩ hne
      rw [hT, hA, hB]
      by_cases hi : i' = i
      · subst hi
        have hj : j' ≠ j := fun h => hne (by rw [h])
        simp [hj]
      · simp [hi]
  refine ⟨L, ?_, hL_eval, ?_, ?_⟩
  · -- Injectivity
    intro z₁ z₂ h
    ext ⟨i, j⟩
    have hij : L z₁ (l (ψ i) (ψ j)) = L z₂ (l (ψ i) (ψ j)) := by rw [h]
    rw [hL_eval, hL_eval] at hij
    exact mul_right_cancel₀ (mul_ne_zero (ha i).ne' (hb j).ne') hij
  · -- Range characterization
    intro F
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨‖z‖, norm_nonneg z, fun i j => ?_⟩
      rw [hL_eval, norm_mul, Real.norm_of_nonneg (mul_pos (ha i) (hb j)).le]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z (i, j))
        (mul_pos (ha i) (hb j)).le
    · rintro ⟨M, hM, hF⟩
      have hmem : Memℓp (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
          F (l (ψ k.1) (ψ k.2)) / (a k.1 * b k.2)) (⊤ : ENNReal) := by
        rw [memℓp_infty_iff]
        refine ⟨M, ?_⟩
        rintro _ ⟨⟨i, j⟩, rfl⟩
        dsimp only
        rw [norm_div, Real.norm_of_nonneg (mul_pos (ha i) (hb j)).le]
        exact (div_le_iff₀ (mul_pos (ha i) (hb j))).2 (hF i j)
      let z : OMA.S_mo_291176.Coeff := ⟨_, hmem⟩
      refine ⟨z, ?_⟩
      have hspan : ∀ f ∈ Submodule.span ℝ
          (Set.range (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
            l (ψ k.1) (ψ k.2))), L z f = F f := by
        intro f hf
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨⟨i, j⟩, rfl⟩
          rw [hL_eval]
          change F (l (ψ i) (ψ j)) / (a i * b j) * (a i * b j) = F (l (ψ i) (ψ j))
          exact div_mul_cancel₀ _ (mul_ne_zero (ha i).ne' (hb j).ne')
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      ext f
      have hcl : IsClosed {g : OMA.S_mo_291176.S₂ | L z g = F g} :=
        isClosed_eq (L z).continuous F.continuous
      have hsub : closure (Submodule.span ℝ (Set.range
          (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx => l (ψ k.1) (ψ k.2))) :
          Set OMA.S_mo_291176.S₂) ⊆ {g | L z g = F g} :=
        hcl.closure_subset_iff.2 fun g hg => hspan g hg
      rw [hdense.closure_eq] at hsub
      exact hsub (Set.mem_univ f)
  · -- Besov bounds
    intro z φ
    constructor
    · -- First variable: besov p q s (fun i => (L z).comp (r φ) (ψ i))
      refine OMA_mo_291176_Proof.besov_of_le ha hbesa (mul_nonneg (norm_nonneg z) (norm_nonneg (B φ)))
        fun i => ?_
      change ‖L z (r φ (ψ i))‖ ≤ ‖z‖ * ‖B φ‖ * a i
      rw [← hlr (ψ i) φ]
      have hbound : ‖L z (l (ψ i) φ)‖ ≤ ‖z‖ * ‖T (l (ψ i) φ)‖ :=
        OMA_mo_291176_Proof.norm_tsum_mul_le z (T (l (ψ i) φ))
      have hTnorm : ‖T (l (ψ i) φ)‖ ≤ ‖B φ‖ * a i := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
        have htsum : (∑' k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx,
            ‖T (l (ψ i) φ) k‖) = ∑' j : OMA.S_mo_291176.Idx, ‖B φ j‖ * a i := by
          have h1 : (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
              ‖T (l (ψ i) φ) k‖) =
              fun k => if k.1 = i then ‖B φ k.2‖ * a i else 0 := by
            ext ⟨i', j'⟩
            rw [hT, hA]
            by_cases hi' : i' = i
            · subst hi'
              simp [norm_mul, Real.norm_of_nonneg (ha i').le, mul_comm]
            · simp [hi']
          rw [h1]
          symm
          have hinj : Function.Injective (fun j : OMA.S_mo_291176.Idx => (i, j)) :=
            fun _ _ h => (Prod.mk.inj h).2
          simpa using hinj.tsum_eq
            (f := fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
              if k.1 = i then ‖B φ k.2‖ * a i else 0)
            (fun ⟨i', j'⟩ h => ⟨j', by
              by_cases hi' : i' = i
              · exact Prod.ext hi'.symm rfl
              · simp [hi'] at h⟩)
        rw [htsum, tsum_mul_right]
        have hBnorm : ∑' j : OMA.S_mo_291176.Idx, ‖B φ j‖ = ‖B φ‖ := by
          rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
          simp
        rw [hBnorm]
      calc ‖L z (l (ψ i) φ)‖
        ≤ ‖z‖ * ‖T (l (ψ i) φ)‖ := hbound
        _ ≤ ‖z‖ * (‖B φ‖ * a i) := mul_le_mul_of_nonneg_left hTnorm (norm_nonneg z)
        _ = ‖z‖ * ‖B φ‖ * a i := (mul_assoc _ _ _).symm
    · -- Second variable: besov P Q t (fun j => (L z).comp (l φ) (ψ j))
      refine OMA_mo_291176_Proof.besov_of_le hb hbesb (mul_nonneg (norm_nonneg z) (norm_nonneg (A φ)))
        fun j => ?_
      change ‖L z (l φ (ψ j))‖ ≤ ‖z‖ * ‖A φ‖ * b j
      have hbound : ‖L z (l φ (ψ j))‖ ≤ ‖z‖ * ‖T (l φ (ψ j))‖ :=
        OMA_mo_291176_Proof.norm_tsum_mul_le z (T (l φ (ψ j)))
      have hTnorm : ‖T (l φ (ψ j))‖ ≤ ‖A φ‖ * b j := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
        have htsum : (∑' k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx,
            ‖T (l φ (ψ j)) k‖) = ∑' i : OMA.S_mo_291176.Idx, ‖A φ i‖ * b j := by
          have h1 : (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
              ‖T (l φ (ψ j)) k‖) =
              fun k => if k.2 = j then ‖A φ k.1‖ * b j else 0 := by
            ext ⟨i', j'⟩
            rw [hT, hB]
            by_cases hj' : j' = j
            · subst hj'
              simp [norm_mul, Real.norm_of_nonneg (hb j').le]
            · simp [hj']
          rw [h1]
          symm
          have hinj : Function.Injective (fun i : OMA.S_mo_291176.Idx => (i, j)) :=
            fun _ _ h => (Prod.mk.inj h).1
          simpa using hinj.tsum_eq
            (f := fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
              if k.2 = j then ‖A φ k.1‖ * b j else 0)
            (fun ⟨i', j'⟩ h => ⟨i', by
              by_cases hj' : j' = j
              · exact Prod.ext rfl hj'.symm
              · simp [hj'] at h⟩)
        rw [htsum, tsum_mul_right]
        have hAnorm : ∑' i : OMA.S_mo_291176.Idx, ‖A φ i‖ = ‖A φ‖ := by
          rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
          simp
        rw [hAnorm]
      calc ‖L z (l φ (ψ j))‖
        ≤ ‖z‖ * ‖T (l φ (ψ j))‖ := hbound
        _ ≤ ‖z‖ * (‖A φ‖ * b j) := mul_le_mul_of_nonneg_left hTnorm (norm_nonneg z)
        _ = ‖z‖ * ‖A φ‖ * b j := (mul_assoc _ _ _).symm
