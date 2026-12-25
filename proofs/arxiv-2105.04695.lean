import OMAStatements.S_arxiv_2105_04695
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2105_04695
open scoped TensorProduct Pointwise

lemma anti {n : ℕ} (u v : H1C n) :
    ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v = -(ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

lemma cx_iota (n : ℕ) (v : H1Q n) :
    complexify n (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℂ (castH1 n v) := by
  unfold complexify
  exact ExteriorAlgebra.lift_ι_apply ℚ _ _ v

lemma dz_eq (n : ℕ) (j : Fin n) : ∃ u, dzC n j = ExteriorAlgebra.ι ℂ u :=
  ⟨castH1 n (Pi.single (Sum.inl j) 1) + Complex.I • castH1 n (Pi.single (Sum.inr j) 1), by
    simp only [dzC, dxQ, dyQ, cx_iota, map_add, map_smul]⟩

lemma dbz_eq (n : ℕ) (j : Fin n) : ∃ u, dbarzC n j = ExteriorAlgebra.ι ℂ u :=
  ⟨castH1 n (Pi.single (Sum.inl j) 1) - Complex.I • castH1 n (Pi.single (Sum.inr j) 1), by
    simp only [dbarzC, dxQ, dyQ, cx_iota, map_sub, map_smul]⟩

lemma commute_list {R : Type*} [Ring R] (y : R) (l : List R) (h : ∀ x ∈ l, x * y = -(y * x)) :
    l.prod * y = (-1 : ℤ) ^ l.length • (y * l.prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [List.prod_cons, mul_assoc, ht, mul_smul_comm, ← mul_assoc, ha, List.length_cons, pow_succ,
      mul_smul, neg_mul, mul_assoc]
    simp

noncomputable def Z (n p q : ℕ) (a : Fin p → Fin n) (b : Fin q → Fin n) : CohomC n :=
  (List.ofFn (fun r => dzC n (a r))).prod * (List.ofFn (fun r => dbarzC n (b r))).prod

lemma split (n k : ℕ) (a b : Fin (k+1) → Fin n) :
    Z n (k+1) (k+1) a b = (-1 : ℤ)^k •
      (Z n 1 1 (fun _ => a 0) (fun _ => b 0) * Z n k k (fun r => a r.succ) (fun r => b r.succ)) := by
  have h := commute_list (dbarzC n (b 0)) (List.ofFn (fun r : Fin k => dzC n (a r.succ))) (by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨u, hu⟩ := dz_eq n (a r.succ)
    obtain ⟨w, hw⟩ := dbz_eq n (b 0)
    rw [hu, hw]
    exact anti u w)
  rw [List.length_ofFn] at h
  simp only [Z, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_assoc, ← mul_assoc (List.ofFn _).prod, h]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

lemma Z_mem (n p : ℕ) (a b : Fin p → Fin n) : Z n p p a b ∈ hodgeSubspace n p p :=
  Submodule.subset_span ⟨a, b, rfl⟩

lemma neg_pow_smul_mem {M : Type*} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M) (k : ℕ) (x : M)
    (hx : x ∈ S) : (-1 : ℤ)^k • x ∈ S :=
  S.toAddSubgroup.zsmul_mem hx _

lemma hodge_succ (n k : ℕ) :
    hodgeSubspace n (k+1) (k+1) = hodgeSubspace n 1 1 * hodgeSubspace n k k := by
  apply le_antisymm
  · rw [hodgeSubspace, Submodule.span_le]
    rintro x ⟨a, b, rfl⟩
    change Z n (k+1) (k+1) a b ∈ _
    rw [split]
    exact neg_pow_smul_mem _ _ _ (Submodule.mul_mem_mul (Z_mem _ _ _ _) (Z_mem _ _ _ _))
  · conv_lhs => rw [hodgeSubspace, hodgeSubspace, Submodule.span_mul_span]
    rw [Submodule.span_le]
    rintro x ⟨y, ⟨a, b, rfl⟩, z, ⟨c, d, rfl⟩, rfl⟩
    change Z n 1 1 a b * Z n k k c d ∈ hodgeSubspace n (k+1) (k+1)
    have h := split n k (Fin.cons (a 0) c) (Fin.cons (b 0) d)
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    have ea : (fun _ : Fin 1 => a 0) = a := by
      funext i; rw [Subsingleton.elim i 0]
    have eb : (fun _ : Fin 1 => b 0) = b := by
      funext i; rw [Subsingleton.elim i 0]
    rw [ea, eb] at h
    have h2 := neg_pow_smul_mem _ k _ (Z_mem n (k+1) (Fin.cons (a 0) c) (Fin.cons (b 0) d))
    rw [h, smul_smul, ← mul_pow] at h2
    simpa using h2

lemma hodge_pow (n k : ℕ) : hodgeSubspace n k k = hodgeSubspace n 1 1 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, hodgeSubspace]
    congr 1
    ext x
    simp
  | succ k ih => rw [hodge_succ, ih, pow_succ']

lemma H11 (n : ℕ) :
    hodgeSubspace n 1 1 = Submodule.span ℂ (complexify n '' divisorCycleClasses n) := by
  have key : ∀ a b : Fin n, dzC n a * dbarzC n b =
      complexify n (alphaClass n a b) + Complex.I • complexify n (betaClass n a b) := by
    intro a b
    simp only [dzC, dbarzC, alphaClass, betaClass, map_add, map_sub, map_mul, add_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  have hZ : ∀ a b : Fin n, dzC n a * dbarzC n b ∈ hodgeSubspace n 1 1 := by
    intro a b
    have := Z_mem n 1 (fun _ => a) (fun _ => b)
    simpa [Z] using this
  have anti' : ∀ i j : Fin n × Bool, True := fun _ _ => trivial
  have sw : ∀ u v : H1Q n, (ExteriorAlgebra.ι ℚ u : CohomQ n) * ExteriorAlgebra.ι ℚ v
      = -(ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ u) :=
    fun u v => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
  have ha : ∀ a b : Fin n, alphaClass n b a = -alphaClass n a b := by
    intro a b
    simp only [alphaClass, dxQ, dyQ]
    rw [sw (Pi.single (Sum.inl b) 1), sw (Pi.single (Sum.inr b) 1), neg_add]
  have hb : ∀ a b : Fin n, betaClass n b a = betaClass n a b := by
    intro a b
    simp only [betaClass, dxQ, dyQ]
    rw [sw (Pi.single (Sum.inr b) 1), sw (Pi.single (Sum.inl b) 1)]
    abel
  apply le_antisymm
  · rw [hodgeSubspace, Submodule.span_le]
    rintro x ⟨a, b, rfl⟩
    have : (List.ofFn fun r => dzC n (a r)).prod * (List.ofFn fun r => dbarzC n (b r)).prod
        = dzC n (a 0) * dbarzC n (b 0) := by simp
    rw [this, key]
    refine add_mem (Submodule.subset_span ?_) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, ⟨a 0, b 0, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨a 0, b 0, Or.inr rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨y, ⟨a, b, h⟩, rfl⟩
    have h1 := key a b
    have h2 := key b a
    rw [ha a b, hb a b, map_neg] at h2
    rcases h with rfl | rfl
    · have e : complexify n (alphaClass n a b)
          = (2⁻¹ : ℂ) • (dzC n a * dbarzC n b - dzC n b * dbarzC n a) := by
        rw [h1, h2]
        module
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ (sub_mem (hZ _ _) (hZ _ _))
    · have e : complexify n (betaClass n a b)
          = (2 * Complex.I)⁻¹ • (dzC n a * dbarzC n b + dzC n b * dbarzC n a) := by
        rw [h1, h2, eq_inv_smul_iff₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
        module
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ (add_mem (hZ _ _) (hZ _ _))

lemma kf (n k : ℕ) (S : Set (CohomQ n)) :
    kFoldProductSpan n k S = Submodule.span ℚ S ^ k := by
  rw [Submodule.span_pow, kFoldProductSpan]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => (f i : CohomQ n), fun i => (f i).2, rfl⟩

lemma span_img (n : ℕ) (X : Set (CohomQ n)) :
    Submodule.span ℂ (complexify n '' (Submodule.span ℚ X : Set (CohomQ n)))
      = Submodule.span ℂ (complexify n '' X) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have : Submodule.span ℚ X ≤ ((Submodule.span ℂ (complexify n '' X)).restrictScalars ℚ).comap
        (complexify n).toLinearMap := by
      rw [Submodule.span_le]
      intro z hz
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    exact this hy
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

lemma V_eq (n k : ℕ) :
    Submodule.span ℂ (complexify n '' ((Submodule.span ℚ (divisorCycleClasses n) ^ k : Submodule ℚ (CohomQ n)) : Set (CohomQ n)))
      = hodgeSubspace n k k := by
  rw [Submodule.span_pow, span_img, Set.image_pow, ← Submodule.span_pow, ← H11, ← hodge_pow]

lemma descent (n : ℕ) (P : Submodule ℚ (CohomQ n)) (x : CohomQ n)
    (hx : complexify n x ∈ Submodule.span ℂ (complexify n '' (P : Set (CohomQ n)))) : x ∈ P := by
  classical
  let e : Fin n ⊕ Fin n → ℂ ⊗[ℚ] CohomQ n :=
    fun i => (1 : ℂ) ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ (Pi.single i 1)
  let ψ : H1C n →ₗ[ℂ] ℂ ⊗[ℚ] CohomQ n := ∑ i, (LinearMap.proj i).smulRight (e i)
  have hψ : ∀ v, ψ v = ∑ i, v i • e i := by
    intro v; simp [ψ]
  have hee : ∀ i j, e i * e j + e j * e i = 0 := by
    intro i j
    simp only [e, Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_add,
      ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
  have hsq : ∀ v, ψ v * ψ v = 0 := by
    intro v
    have h1 : ψ v * ψ v = ∑ i, ∑ j, (v i * v j) • (e i * e j) := by
      rw [hψ, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm]
    have h2 : ψ v * ψ v = ∑ i, ∑ j, (v i * v j) • (e j * e i) := by
      rw [h1, Finset.sum_comm]
      simp only [mul_comm (v _) (v _)]
    have h3 : (2 : ℂ) • (ψ v * ψ v) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      rw [h2]
      simp only [← Finset.sum_add_distrib, ← smul_add, hee, smul_zero, Finset.sum_const_zero]
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  let Φ : CohomC n →ₐ[ℂ] ℂ ⊗[ℚ] CohomQ n := ExteriorAlgebra.lift ℂ ⟨ψ, hsq⟩
  have hΦ : ∀ y, Φ (complexify n y) = (1 : ℂ) ⊗ₜ[ℚ] y := by
    have : (Φ.restrictScalars ℚ).comp (complexify n)
        = (Algebra.TensorProduct.includeRight : CohomQ n →ₐ[ℚ] ℂ ⊗[ℚ] CohomQ n) := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      change Φ (complexify n (ExteriorAlgebra.ι ℚ v)) = (1 : ℂ) ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ v
      rw [cx_iota]
      simp only [Φ, ExteriorAlgebra.lift_ι_apply, hψ]
      conv_rhs => rw [pi_eq_sum_univ' v]
      rw [map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, TensorProduct.tmul_smul]
      exact algebraMap_smul ℂ (v i) (e i)
    intro y
    exact DFunLike.congr_fun this y
  have h0 : ∀ y ∈ Submodule.span ℂ (complexify n '' (P : Set (CohomQ n))),
      (P.mkQ.baseChange ℂ) (Φ y) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      have : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp
      rw [hΦ, LinearMap.baseChange_tmul, this, TensorProduct.tmul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  have h1 := h0 _ hx
  rw [hΦ, LinearMap.baseChange_tmul] at h1
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hπ1 : π 1 = 1 := by
    have := DFunLike.congr_fun hπ 1
    simpa using this
  have h2 := congrArg (fun t => TensorProduct.lid ℚ _ (TensorProduct.map π LinearMap.id t)) h1
  simp only [TensorProduct.map_tmul, hπ1, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul,
    map_zero] at h2
  exact (Submodule.Quotient.mk_eq_zero P).mp h2

lemma main_eq (n k : ℕ) : hodgeClasses n k = Submodule.span ℚ (divisorCycleClasses n) ^ k := by
  apply le_antisymm
  · intro x hx
    apply descent
    rw [V_eq]
    exact hx
  · intro x hx
    change complexify n x ∈ hodgeSubspace n k k
    rw [← V_eq]
    exact Submodule.subset_span ⟨x, hx, rfl⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04695.main := by
  intro n k
  refine ⟨?_, ?_⟩
  · rw [OMA_H_S.kf]
    exact OMA_H_S.main_eq n k
  · rw [OMA_H_S.kf, Submodule.span_eq, OMA_H_S.main_eq n 1, pow_one]
    exact OMA_H_S.main_eq n k
