import OMAStatements.S_mo_146145_c2
import Mathlib

namespace Y3_146145
open Matrix OMA.S_mo_146145_c2

abbrev cA {n : ℕ} (g : Aff n) : Matrix (Fin n) (Fin n) ℂ := g.1.map (fun r : ℝ => (r : ℂ))

lemma lin_eq {n : ℕ} (g : Aff n) (u) : Matrix.toLin' (cA g) u = lin g u := by
  funext i; simp [lin, Matrix.mulVec, dotProduct]

lemma det_cA {n : ℕ} (g : Aff n) : (cA g).det = (g.1.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom g.1).symm

lemma herm_inv {n : ℕ} (g : Aff n) (h : g.1 * g.1ᵀ = 1) (u v) : herm (lin g u) (lin g v) = herm u v := by
  have h' : g.1ᵀ * g.1 = 1 := mul_eq_one_comm.1 h
  have hc : ∀ j k, ∑ i, (g.1 i j : ℂ) * (g.1 i k : ℂ) = if j = k then 1 else 0 := by
    intro j k
    have := congrArg (fun r : ℝ => (r:ℂ)) (congrFun (congrFun h' j) k)
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using this
  unfold herm lin
  calc ∑ i, star (∑ j, (g.1 i j : ℂ) * u j) * ∑ k, (g.1 i k : ℂ) * v k
      = ∑ i, ∑ j, ∑ k, ((g.1 i j : ℂ) * g.1 i k) * (star (u j) * v k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp; ring
    _ = ∑ j, ∑ k, (∑ i, (g.1 i j : ℂ) * g.1 i k) * (star (u j) * v k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by simp [hc]

lemma vol_lin {n : ℕ} (g : Aff n) (f) (z u) :
    vol f z (fun k => lin g (u k)) = f z * (Matrix.det (Matrix.of u) * (g.1.det : ℂ)) := by
  have : Matrix.of (fun k => lin g (u k)) = Matrix.of u * (cA g)ᵀ := by
    ext k i
    simp [lin, Matrix.mul_apply, mul_comm]
  unfold vol
  rw [this, Matrix.det_mul, Matrix.det_transpose, det_cA]

lemma partb (n : ℕ) (Γ : Set (Aff n)) :
    (∃ f : (Fin n → ℂ) → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ = 1) ∧ Invariant Γ f) ↔ ∀ g ∈ Γ, g.1.det = 1 := by
  constructor
  · rintro ⟨f, hf, h1, hi⟩ g hg
    have hb : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact (h1 z).le
    have hc : f (lift g 0) = f 0 := hf.apply_eq_apply_of_bounded hb _ _
    have h := (vol_lin g f (lift g 0) (fun k => (1 : Matrix (Fin n) (Fin n) ℂ) k)).symm.trans
      (hi g hg 0 (fun k => (1 : Matrix (Fin n) (Fin n) ℂ) k))
    rw [hc] at h
    unfold vol at h
    have hne : f 0 ≠ 0 := by
      intro h0
      have := h1 0
      rw [h0] at this
      simp at this
    have e : Matrix.det (Matrix.of (fun k => (1 : Matrix (Fin n) (Fin n) ℂ) k)) = 1 := Matrix.det_one
    rw [e] at h
    have h2 := mul_left_cancel₀ hne h
    rw [one_mul] at h2
    exact_mod_cast h2
  · intro h
    refine ⟨fun _ => 1, differentiable_const _, by simp, fun g hg z u => ?_⟩
    rw [vol_lin, h g hg]
    simp [vol]

theorem final : type_of% @OMA.S_mo_146145_c2.main := by
  have hdet : (!![1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
    simp [Matrix.det_fin_three]
  refine ⟨fun n g h => ⟨fun z => ?_, lin_eq g, herm_inv g h, fun x p y q => ?_⟩, partb, ?_, ?_, ?_⟩
  · have : lift g = fun z => LinearMap.toContinuousLinearMap (Matrix.toLin' (cA g)) z + fun i => (g.2 i : ℂ) := by
      funext z i
      simp only [LinearMap.coe_toContinuousLinearMap', lin_eq]
      rfl
    rw [this]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  · simp only [herm, Complex.im_sum, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  · rintro g (rfl | ⟨h, -⟩)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [h]; simp
  · rw [partb]
    intro h
    have := h _ (Or.inl rfl)
    simp only [hdet] at this
    norm_num at this
  · refine ⟨fun z => Complex.exp (2 * Real.pi * Complex.I * z 0), by fun_prop, fun z => Complex.exp_ne_zero _, ?_⟩
    rintro g (rfl | ⟨h, m, hm⟩) z u
    · rw [vol_lin]
      simp only [hdet, vol]
      have : lift ((!![1, 0, 0; 0, -1, 0; 0, 0, 1], ![1 / 2, 0, 0]) : Aff 3) z 0 = z 0 + 1/2 := by
        simp [lift, lin, Fin.sum_univ_three]
      rw [this]
      have e : Complex.exp (2 * Real.pi * Complex.I * (z 0 + 1/2)) = - Complex.exp (2 * Real.pi * Complex.I * z 0) := by
        rw [show 2 * Real.pi * Complex.I * (z 0 + 1/2) = 2 * Real.pi * Complex.I * z 0 + Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [e]; push_cast; ring
    · rw [vol_lin, h]
      have : lift g z 0 = z 0 + m 0 := by
        simp [lift, lin, h, hm, Fin.sum_univ_three]
      have e : Complex.exp (2 * Real.pi * Complex.I * (z 0 + m 0)) = Complex.exp (2 * Real.pi * Complex.I * z 0) := by
        rw [show 2 * Real.pi * Complex.I * (z 0 + m 0) = 2 * Real.pi * Complex.I * z 0 + m 0 * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [this, e, vol]
      simp

end Y3_146145

theorem OMA.solution : type_of% @OMA.S_mo_146145_c2.main := Y3_146145.final
