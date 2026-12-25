import OMAStatements.S_mo_321163
import Mathlib

namespace OMA_H_S

lemma grad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (df : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (hc : ConvexOn ℝ Set.univ f) (hd : HasFDerivAt f df x) :
    df (y - x) ≤ f y - f x := by
  have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (y - x)).const_add x
  have h1 : HasDerivAt (fun s : ℝ => f (x + s • (y - x))) (df (y - x)) 0 := by
    have hd' : HasFDerivAt f df (x + (0:ℝ) • (y - x)) := by simpa using hd
    exact hd'.comp_hasDerivAt 0 hl
  have h2 : ConvexOn ℝ Set.univ (fun s : ℝ => f (x + s • (y - x))) := by
    have := hc.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    simpa [Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using this
  have := h2.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one h1
  simpa [slope_def_field] using this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_321163.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m k f a b g xs ls ms hl hm h1 h2
    have feasL : ∀ i, inner ℝ (a i) xs - b i ≤ 0 := by
      intro i
      have := h1 (ls + Pi.single i 1) ms (fun j => by
        have : (0:ℝ) ≤ (Pi.single i 1 : Fin m → ℝ) j := by
          rw [Pi.single_apply]; split <;> norm_num
        exact add_nonneg (hl j) this) hm
      simp only [OMA.S_mo_321163.lagrangian, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      linarith
    have feasN : ∀ j, g j xs ≤ 0 := by
      intro j
      have := h1 ls (ms + Pi.single j 1) hl (fun i => by
        have : (0:ℝ) ≤ (Pi.single j 1 : Fin k → ℝ) i := by
          rw [Pi.single_apply]; split <;> norm_num
        exact add_nonneg (hm i) this)
      simp only [OMA.S_mo_321163.lagrangian, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      linarith
    have hA : ∀ i ∈ Finset.univ, ls i * (inner ℝ (a i) xs - b i) ≤ 0 := fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hl i) (feasL i)
    have hB : ∀ j ∈ Finset.univ, ms j * g j xs ≤ 0 := fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hm j) (feasN j)
    have h0 := h1 0 0 (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [OMA.S_mo_321163.lagrangian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have sA := Finset.sum_nonpos hA
    have sB := Finset.sum_nonpos hB
    have eA : ∑ i, ls i * (inner ℝ (a i) xs - b i) = 0 := by linarith
    have eB : ∑ j, ms j * g j xs = 0 := by linarith
    refine ⟨⟨fun i => by linarith [feasL i], feasN⟩,
      fun i => (Finset.sum_eq_zero_iff_of_nonpos hA).1 eA i (Finset.mem_univ _),
      fun j => (Finset.sum_eq_zero_iff_of_nonpos hB).1 eB j (Finset.mem_univ _), ?_⟩
    intro x hx
    have := h2 x
    simp only [OMA.S_mo_321163.lagrangian, eA, eB, add_zero] at this
    have tA : ∑ i, ls i * (inner ℝ (a i) x - b i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hl i) (by linarith [hx.1 i])
    have tB : ∑ j, ms j * g j x ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hm j) (hx.2 j)
    linarith
  · intro n m k f a b g xs df dg ls ms hf hg hdf hdg hfeas hl hm cl cn stat
    have eA : ∑ i, ls i * (inner ℝ (a i) xs - b i) = 0 := Finset.sum_eq_zero fun i _ => cl i
    have eB : ∑ j, ms j * g j xs = 0 := Finset.sum_eq_zero fun j _ => cn j
    have val : OMA.S_mo_321163.lagrangian f a b g xs ls ms = f xs := by
      simp only [OMA.S_mo_321163.lagrangian, eA, eB, add_zero]
    have mn : ∀ x, OMA.S_mo_321163.lagrangian f a b g xs ls ms ≤
        OMA.S_mo_321163.lagrangian f a b g x ls ms := by
      intro x
      rw [val]
      unfold OMA.S_mo_321163.lagrangian
      have s := stat (x - xs)
      have h1 := OMA_H_S.grad f df xs x hf hdf
      have h2 : ∑ i, ls i * inner ℝ (a i) (x - xs) = ∑ i, ls i * (inner ℝ (a i) x - b i) := by
        have : ∑ i, ls i * inner ℝ (a i) (x - xs) =
            ∑ i, ls i * (inner ℝ (a i) x - b i) - ∑ i, ls i * (inner ℝ (a i) xs - b i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [inner_sub_right]; ring
        rw [this, eA, sub_zero]
      have h3 : ∑ j, ms j * dg j (x - xs) ≤ ∑ j, ms j * g j x := by
        have : ∑ j, ms j * dg j (x - xs) ≤ ∑ j, (ms j * g j x - ms j * g j xs) :=
          Finset.sum_le_sum fun j _ => by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left (OMA_H_S.grad _ _ _ _ (hg j) (hdg j)) (hm j)
        rwa [Finset.sum_sub_distrib, eB, sub_zero] at this
      linarith
    refine ⟨fun x hx => ?_, mn, val⟩
    have := mn x
    rw [val] at this
    unfold OMA.S_mo_321163.lagrangian at this
    have tA : ∑ i, ls i * (inner ℝ (a i) x - b i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hl i) (by linarith [hx.1 i])
    have tB : ∑ j, ms j * g j x ≤ 0 := Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hm j) (hx.2 j)
    linarith
  · intro n m k f a b g xs df dg t ht hf hg hdf hdg hs stat x hx
    have s := stat (x - xs)
    have h1 := OMA_H_S.grad f df xs x hf hdf
    have A : ∑ i, (b i - inner ℝ (a i) xs)⁻¹ * inner ℝ (a i) (x - xs) ≤ (m:ℝ) := by
      have : ∑ i, (b i - inner ℝ (a i) xs)⁻¹ * inner ℝ (a i) (x - xs) ≤ ∑ _i : Fin m, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => by
          have p : 0 < b i - inner ℝ (a i) xs := by linarith [hs.1 i]
          rw [inv_mul_le_iff₀ p, inner_sub_right]
          linarith [hx.1 i]
      simpa using this
    have B : ∑ j, (-g j xs)⁻¹ * dg j (x - xs) ≤ (k:ℝ) := by
      have : ∑ j, (-g j xs)⁻¹ * dg j (x - xs) ≤ ∑ _j : Fin k, (1:ℝ) :=
        Finset.sum_le_sum fun j _ => by
          have p : 0 < -g j xs := by linarith [hs.2 j]
          rw [inv_mul_le_iff₀ p]
          linarith [hx.2 j, OMA_H_S.grad _ _ _ x (hg j) (hdg j)]
      simpa using this
    rw [le_div_iff₀ ht]
    have := mul_le_mul_of_nonneg_left h1 ht.le
    nlinarith
