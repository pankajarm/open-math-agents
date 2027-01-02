import OMAStatements.S_mo_452840_c2
import Mathlib

namespace P452840
open OMA.S_mo_452840_c2 Polynomial TensorProduct

variable {R : Type} [CommRing R]

lemma upow (f : R) (a : ℕ) : coord R f a ^ a = algebraMap R (Cover R f a) f := by
  have h := AdjoinRoot.eval₂_root (X ^ a - C f : R[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

lemma exBasis [Nontrivial R] (f : R) (a : ℕ) (ha : 1 ≤ a) :
    ∃ b : Module.Basis (Fin a) R (Cover R f a), ∀ i, b i = coord R f a ^ (i : ℕ) := by
  have hm : (X ^ a - C f : R[X]).Monic := monic_X_pow_sub_C f (by omega)
  have hd : (X ^ a - C f : R[X]).natDegree = a := natDegree_X_pow_sub_C
  refine ⟨(AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by simp [hd])), fun i => ?_⟩
  simp

end P452840

open P452840 OMA.S_mo_452840_c2 Polynomial TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_452840_c2.main := by
  intro R _ _ f a ha
  obtain ⟨b, hb⟩ := exBasis f a ha
  set u := coord R f a with hu
  have hua : u ^ a = algebraMap R (Cover R f a) f := upow f a
  let last : Fin a := ⟨a - 1, by omega⟩
  let lam : Cover R f a →ₗ[R] R := b.coord last
  have h1 : ∀ i < a, lam (u ^ i) = if i = a - 1 then 1 else 0 := by
    intro i hi
    have := hb ⟨i, hi⟩
    simp only at this
    rw [← this]
    simp [lam, Module.Basis.coord_apply, Finsupp.single_apply, last, Fin.ext_iff]
  -- the dual basis of `u^j` is `u^(a-1-j)`
  have h2 : ∀ i < a, ∀ j < a, lam (u ^ (a - 1 - j) * u ^ i) = if i = j then 1 else 0 := by
    intro i hi j hj
    rw [← pow_add]
    by_cases hlt : a - 1 - j + i < a
    · rw [h1 _ hlt]
      congr 1
      simp only [eq_iff_iff]; omega
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      rw [hc, pow_add, hua, ← Algebra.smul_def, map_smul, h1 c (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  have h3 : ∀ (j : Fin a) (x : Cover R f a), b.coord j x = lam (u ^ (a - 1 - (j : ℕ)) * x) := by
    intro j x
    have : b.coord j = lam ∘ₗ LinearMap.mulLeft R (u ^ (a - 1 - (j : ℕ))) := by
      refine b.ext fun i => ?_
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hb, h2 i i.2 j j.2, ← hb]
      simp [Module.Basis.coord_apply, Finsupp.single_apply, Fin.ext_iff]
    rw [this]; rfl
  refine ⟨lam, h1, ?_, ?_, ?_⟩
  · intro F _ _
    have hd : ∀ (c : Cover R f a) (m : F) x, duality lam F (c ⊗ₜ m) x = lam (c * x) • m := by
      intro c m x; simp [duality]
    let inv : (Cover R f a →ₗ[R] F) → Cover R f a ⊗[R] F := fun φ =>
      ∑ j : Fin a, (u ^ (a - 1 - (j : ℕ))) ⊗ₜ[R] φ (b j)
    refine Function.bijective_iff_has_inverse.2 ⟨inv, ?_, ?_⟩
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => simp [inv]
      | add x y hx hy =>
        conv_rhs => rw [← hx, ← hy]
        simp [inv, TensorProduct.tmul_add, Finset.sum_add_distrib]
      | tmul c m =>
        have hc : (∑ j : Fin a, lam (c * b j) • u ^ (a - 1 - (j : ℕ))) = c := by
          have : (∑ j : Fin a, (LinearMap.toSpanSingleton R (Cover R f a) (u ^ (a - 1 - (j : ℕ)))) ∘ₗ lam ∘ₗ
              LinearMap.mulRight R (b j)) = LinearMap.id := by
            refine b.ext fun i => ?_
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
              LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
            have hk : a - 1 - (a - 1 - (i : ℕ)) = i := by omega
            rw [Finset.sum_eq_single (⟨a - 1 - i, by omega⟩ : Fin a)]
            · have := h2 (a - 1 - i) (by omega) (a - 1 - i) (by omega)
              rw [hk] at this
              rw [hb, hb]; simp only [hk]
              rw [this]; simp
            · intro j _ hj
              have := h2 j j.2 (a - 1 - i) (by omega)
              rw [hk] at this
              rw [hb, hb, this, if_neg, zero_smul]
              intro h; exact hj (Fin.ext h)
            · simp
          have h := congrArg (fun g : Cover R f a →ₗ[R] Cover R f a => g c) this
          simpa using h
        conv_rhs => rw [← hc, TensorProduct.sum_tmul]
        simp only [inv, hd]
        exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · intro φ
      refine b.ext fun i => ?_
      simp only [inv, map_sum, LinearMap.sum_apply, hd]
      rw [Finset.sum_eq_single i]
      · rw [hb, h2 i i.2 i i.2]; simp
      · intro j _ hj
        rw [hb i, h2 i i.2 j j.2, if_neg, zero_smul]
        intro h; exact hj (Fin.ext h.symm)
      · simp
  · intro x
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have : ∀ j : Fin a, (Algebra.leftMulMatrix b x).diag j = lam (u ^ (a - 1) * x) := by
      intro j
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
      have := h3 j (x * b j)
      rw [Module.Basis.coord_apply] at this
      rw [this, hb]
      congr 1
      have e : u ^ (a - 1) = u ^ (a - 1 - (j : ℕ)) * u ^ (j : ℕ) := by rw [← pow_add]; congr 1; omega
      rw [e]; ring
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← map_nsmul, nsmul_eq_mul]
    congr 1; ring
  · intro ζ hζ
    have hr : eval₂ (Algebra.ofId R (Cover R f a) : R →+* Cover R f a) (ζ • u) (X ^ a - C f : R[X]) = 0 := by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, _root_.smul_pow, hζ, one_smul, hua]
      exact sub_self _
    let σ : Cover R f a →ₐ[R] Cover R f a := AdjoinRoot.liftAlgHom _ (Algebra.ofId R (Cover R f a)) (ζ • u) hr
    have hσ : σ u = ζ • u := by simp [σ, hu]
    refine ⟨σ, hσ, fun x => ?_⟩
    have : ζ • (lam ∘ₗ σ.toLinearMap) = lam := by
      refine b.ext fun i => ?_
      rw [hb, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow, hσ, _root_.smul_pow, map_smul,
        h1 i i.2]
      by_cases h : (i : ℕ) = a - 1
      · rw [if_pos h, h, smul_eq_mul, smul_eq_mul, mul_one, ← pow_succ', Nat.sub_add_cancel ha, hζ]
      · simp [h]
    exact congrArg (fun g : Cover R f a →ₗ[R] R => g x) this
