import OMAStatements.S_mo_14269
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_14269

namespace OMA.P14269

theorem pauli0 : pauli 0 = Matrix.of ![![0, 1], ![1, 0]] := rfl
theorem pauli1 : pauli 1 = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := rfl
theorem pauli2 : pauli 2 = Matrix.of ![![1, 0], ![0, -1]] := rfl

theorem dirac_eq (ξ : Fin 3 → ℝ) : diracSymbol ξ =
    Matrix.of ![![(ξ 2 : ℂ), (ξ 0 : ℂ) - Complex.I * ξ 1], ![(ξ 0 : ℂ) + Complex.I * ξ 1, -(ξ 2 : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracSymbol, Fin.sum_univ_three, pauli0, pauli1, pauli2] <;> ring

theorem part1 :
    ((∀ j : Fin 3, Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1) ∧
      pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
      pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
      pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
      pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
      pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
      pauli 2 * pauli 0 = -(pauli 0 * pauli 2) ∧
      (∀ ξ : Fin 3 → ℝ,
        Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ ∧
        diracSymbol ξ * diracSymbol ξ =
          ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauli0, pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals try (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli0, pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two])
  intro ξ
  constructor
  · rw [dirac_eq]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Complex.ext_iff]
  · rw [dirac_eq]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, pow_two] <;> ring_nf <;> simp

end OMA.P14269

namespace OMA.P14269

theorem upd_deriv (x : Fin 3 → ℝ) (j m : Fin 3) :
    HasDerivAt (fun t : ℝ => ((Function.update x j t m : ℝ) : ℂ)) (if m = j then 1 else 0) (x j) := by
  by_cases h : m = j
  · subst h
    simpa using (hasDerivAt_id (x m)).ofReal_comp
  · simp only [Function.update_of_ne h, if_neg h]
    exact hasDerivAt_const _ _

theorem pd_of {ψ : (Fin 3 → ℝ) → Fin 2 → ℂ} {j : Fin 3} {x : Fin 3 → ℝ} {D : Fin 2 → ℂ}
    (h : ∀ a, HasDerivAt (fun t => ψ (Function.update x j t) a) (D a) (x j)) :
    partialDeriv j ψ x = D := funext fun a => (h a).deriv

theorem fourier_pd (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) (j : Fin 3) :
    partialDeriv j (fourierSpinor k v) x = (Complex.I * ((k j : ℝ) : ℂ)) • fourierSpinor k v x := by
  apply pd_of
  intro a
  have hs : HasDerivAt (fun t => ∑ m, ((k m : ℝ) : ℂ) * ((Function.update x j t m : ℝ) : ℂ))
      (∑ m, ((k m : ℝ) : ℂ) * (if m = j then 1 else 0)) (x j) :=
    HasDerivAt.fun_sum (fun m _ => (upd_deriv x j m).const_mul _)
  have he := ((hs.const_mul Complex.I).cexp).mul_const (v a)
  simp only [Function.update_eq_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at he
  convert he using 1
  all_goals first | rfl | (simp only [fourierSpinor, Pi.smul_apply, smul_eq_mul]; ring)

theorem part2a (a : Fin 3 → ℝ) (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    spinCDirac (fun _ => a) (fourierSpinor k v) x =
          fourierSpinor k (Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v) x := by
  unfold spinCDirac
  simp only [fourier_pd, smul_smul]
  have hI : ∀ c : ℂ, -Complex.I * (Complex.I * c) = c := fun c => by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  simp only [hI]
  rw [dirac_eq]
  ext b
  fin_cases b <;>
    simp [fourierSpinor, Fin.sum_univ_three, pauli0, pauli1, pauli2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem part2b (ξ : Fin 3 → ℝ) :
        let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
        (∀ (c : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
          Matrix.mulVec (diracSymbol ξ) v = c • v → c = (r : ℂ) ∨ c = -(r : ℂ)) ∧
        (∃ (vp vm : Fin 2 → ℂ),
          vp ≠ 0 ∧ vm ≠ 0 ∧
          star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
          Matrix.mulVec (diracSymbol ξ) vp = (r : ℂ) • vp ∧
          Matrix.mulVec (diracSymbol ξ) vm = -(r : ℂ) • vm) := by
  intro r
  have hr0 : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by positivity
  have hr : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := Real.sq_sqrt hr0
  have hrnn : 0 ≤ r := Real.sqrt_nonneg _
  constructor
  · intro c v hv hc
    have h2 : Matrix.mulVec (diracSymbol ξ) (Matrix.mulVec (diracSymbol ξ) v) = (c * c) • v := by
      rw [hc, Matrix.mulVec_smul, hc, smul_smul]
    rw [Matrix.mulVec_mulVec, (part1.2.2.2.2.2.2.2 ξ).2, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hv (funext hne)
    have h3 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    have h4 : ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) = c * c := mul_right_cancel₀ hi h3
    have h5 : (c - r) * (c + r) = 0 := by
      have : ((r : ℂ)) ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) := by
        rw [← hr]; push_cast; ring
      linear_combination h4.symm - this
    rcases mul_eq_zero.1 h5 with h | h
    · left; linear_combination h
    · right; linear_combination h
  · by_cases h01 : ξ 0 = 0 ∧ ξ 1 = 0
    · obtain ⟨h0, h1⟩ := h01
      have hr2 : r = |ξ 2| := by
        show Real.sqrt _ = _
        rw [h0, h1]; simp [Real.sqrt_sq_eq_abs]
      by_cases h2 : 0 ≤ ξ 2
      · rw [abs_of_nonneg h2] at hr2
        refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · intro h; have := congrFun h 1; simp at this
        · simp
        · rw [dirac_eq, hr2]; ext b; fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
        · rw [dirac_eq, hr2]; ext b; fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
      · rw [abs_of_neg (lt_of_not_ge h2)] at hr2
        refine ⟨![0, 1], ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := congrFun h 1; simp at this
        · intro h; have := congrFun h 0; simp at this
        · simp
        · rw [dirac_eq, hr2]; ext b; fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
        · rw [dirac_eq, hr2]; ext b; fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
    · have hne : (ξ 0 : ℂ) - Complex.I * ξ 1 ≠ 0 := by
        intro h
        apply h01
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp at hre him
        exact ⟨hre, him⟩
      have hrC : (r : ℂ) ^ 2 = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
        have := congrArg (fun t : ℝ => (t : ℂ)) hr
        push_cast at this
        exact this
      refine ⟨![(ξ 0 : ℂ) - Complex.I * ξ 1, (r : ℂ) - ξ 2],
        ![(ξ 0 : ℂ) - Complex.I * ξ 1, -(r : ℂ) - ξ 2], ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact hne (by simpa using congrFun h 0)
      · intro h; exact hne (by simpa using congrFun h 0)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        linear_combination (-(ξ 1 : ℂ) ^ 2) * Complex.I_sq - hrC
      · rw [dirac_eq]; ext b; fin_cases b <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination (-(ξ 1 : ℂ) ^ 2) * Complex.I_sq - hrC
      · rw [dirac_eq]; ext b; fin_cases b <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination (-(ξ 1 : ℂ) ^ 2) * Complex.I_sq - hrC

end OMA.P14269

namespace OMA.P14269

theorem gauge_pd (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (x : Fin 3 → ℝ) (j : Fin 3)
    (hφ : HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
    (hψ : ∀ a : Fin 2, DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
    partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
      fun a => Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (dφ j : ℂ)) * ψ x a +
        Complex.exp (-Complex.I * (φ x : ℂ)) * partialDeriv j ψ x a := by
  apply pd_of
  intro a
  have h1 := ((hφ.ofReal_comp).const_mul (-Complex.I)).cexp
  have h2 := (hψ a).hasDerivAt
  have h3 := h1.mul h2
  rw [Function.update_eq_self] at h3
  exact h3

theorem part3 (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
        (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ)
      (hφ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
      (hψ : ∀ (j : Fin 3) (a : Fin 2),
        DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
      spinCDirac (fun y j => α y j + dφ j)
        (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
        Complex.exp (-Complex.I * (φ x : ℂ)) • spinCDirac α ψ x := by
  unfold spinCDirac
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Matrix.mulVec_smul]
  congr 1
  rw [gauge_pd φ dφ ψ x j (hφ j) (hψ j)]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (Complex.exp (-Complex.I * (φ x : ℂ)) * (dφ j : ℂ) * ψ x a) * Complex.I_sq

end OMA.P14269

namespace OMA.P14269

/-- The common plane-wave factor. -/
noncomputable def Ef (k₁ k₂ : ℤ) (y : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ)))

theorem hI (c : ℂ) : -Complex.I * (Complex.I * c) = c := by
  rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring

theorem I_cube : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

theorem I_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring

theorem ofReal_id_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
  simpa using (hasDerivAt_id s).ofReal_comp

theorem pdE0 (k₁ k₂ : ℤ) (W : ℝ → Fin 2 → ℂ) (W0' : Fin 2 → ℂ) (y : Fin 3 → ℝ)
    (hW : ∀ a, HasDerivAt (fun s => W s a) (W0' a) (y 0)) :
    partialDeriv 0 (fun z => Ef k₁ k₂ z • W (z 0)) y = Ef k₁ k₂ y • W0' := by
  apply pd_of
  intro a
  have hfun : (fun t => (fun z => Ef k₁ k₂ z • W (z 0)) (Function.update y 0 t) a) =
      fun t => Ef k₁ k₂ y * W t a := by
    funext t
    simp [Ef, Function.update_apply]
  rw [hfun]
  exact (hW a).const_mul _

theorem pdE1 (k₁ k₂ : ℤ) (W : ℝ → Fin 2 → ℂ) (y : Fin 3 → ℝ) :
    partialDeriv 1 (fun z => Ef k₁ k₂ z • W (z 0)) y =
      (Complex.I * (k₁ : ℂ)) • (Ef k₁ k₂ y • W (y 0)) := by
  apply pd_of
  intro a
  have h1 := ((((ofReal_id_deriv (y 1)).const_mul (k₁ : ℂ)).add_const
    ((k₂ : ℂ) * (y 2 : ℂ))).const_mul Complex.I).cexp.mul_const (W (y 0) a)
  have hfun : (fun t => (fun z => Ef k₁ k₂ z • W (z 0)) (Function.update y 1 t) a) =
      fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (t : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) * W (y 0) a := by
    funext t
    simp [Ef, Function.update_apply]
  rw [hfun]
  refine h1.congr_deriv ?_
  simp only [Ef, Pi.smul_apply, smul_eq_mul]
  ring

theorem pdE2 (k₁ k₂ : ℤ) (W : ℝ → Fin 2 → ℂ) (y : Fin 3 → ℝ) :
    partialDeriv 2 (fun z => Ef k₁ k₂ z • W (z 0)) y =
      (Complex.I * (k₂ : ℂ)) • (Ef k₁ k₂ y • W (y 0)) := by
  apply pd_of
  intro a
  have h1 := ((((ofReal_id_deriv (y 2)).const_mul (k₂ : ℂ)).const_add
    ((k₁ : ℂ) * (y 1 : ℂ))).const_mul Complex.I).cexp.mul_const (W (y 0) a)
  have hfun : (fun t => (fun z => Ef k₁ k₂ z • W (z 0)) (Function.update y 2 t) a) =
      fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (t : ℂ))) * W (y 0) a := by
    funext t
    simp [Ef, Function.update_apply]
  rw [hfun]
  refine h1.congr_deriv ?_
  simp only [Ef, Pi.smul_apply, smul_eq_mul]
  ring

/-- The one-dimensional reduced Dirac operator. -/
noncomputable def Tv (f g : ℝ → ℝ) (k₁ k₂ : ℤ) (t : ℝ) (w w' : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-Complex.I * w' 1 + ((k₁ : ℂ) + (f t : ℂ)) * (-Complex.I * w 1) + ((k₂ : ℂ) + (g t : ℂ)) * w 0,
    -Complex.I * w' 0 + ((k₁ : ℂ) + (f t : ℂ)) * (Complex.I * w 0) - ((k₂ : ℂ) + (g t : ℂ)) * w 1]

theorem diracE (f g : ℝ → ℝ) (k₁ k₂ : ℤ) (W : ℝ → Fin 2 → ℂ) (W0' : Fin 2 → ℂ) (y : Fin 3 → ℝ)
    (hW : ∀ a, HasDerivAt (fun s => W s a) (W0' a) (y 0)) :
    spinCDirac (fun z => ![0, f (z 0), g (z 0)]) (fun z => Ef k₁ k₂ z • W (z 0)) y =
      Ef k₁ k₂ y • Tv f g k₁ k₂ (y 0) (W (y 0)) W0' := by
  unfold spinCDirac
  rw [Fin.sum_univ_three, pdE0 k₁ k₂ W W0' y hW, pdE1, pdE2]
  ext b
  fin_cases b <;>
    simp [Tv, pauli0, pauli1, pauli2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, I_cube, I_four] <;> ring

end OMA.P14269

namespace OMA.P14269

theorem part4 (f g : ℝ → ℝ) (f' g' : ℝ) (k₁ k₂ : ℤ) (u u' u'' : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ)
      (hf : HasDerivAt f f' (x 0))
      (hg : HasDerivAt g g' (x 0))
      (hu : ∀ (t : ℝ) (a : Fin 2), HasDerivAt (fun s => u s a) (u' t a) t)
      (hu' : ∀ a : Fin 2, HasDerivAt (fun s => u' s a) (u'' (x 0) a) (x 0)) :
      let α : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![0, f (y 0), g (y 0)]
      let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y =>
        Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)
      let A : Matrix (Fin 2) (Fin 2) ℂ :=
        ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
      Matrix.conjTranspose A = A ∧
      (((f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1 = 0) ↔ (f' = 0 ∧ g' = 0)) ∧
      spinCDirac α (spinCDirac α ψ) x =
        Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) •
          (-u'' (x 0) + Matrix.mulVec A (u (x 0))) := by
  intro α ψ A
  refine ⟨?_, ?_, ?_⟩
  · show Matrix.conjTranspose (((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1) =
        ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauli1, pauli2, Complex.ext_iff]
  · constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h10 := congrFun (congrFun h 1) 0
      simp [pauli1, pauli2] at h00 h10
      exact ⟨h00, h10⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · let d0 : ℂ := -Complex.I * u'' (x 0) 1 +
        ((f' : ℂ) * (-Complex.I * u (x 0) 1) + ((k₁ : ℂ) + (f (x 0) : ℂ)) * (-Complex.I * u' (x 0) 1)) +
        ((g' : ℂ) * u (x 0) 0 + ((k₂ : ℂ) + (g (x 0) : ℂ)) * u' (x 0) 0)
    let d1 : ℂ := -Complex.I * u'' (x 0) 0 +
        ((f' : ℂ) * (Complex.I * u (x 0) 0) + ((k₁ : ℂ) + (f (x 0) : ℂ)) * (Complex.I * u' (x 0) 0)) -
        ((g' : ℂ) * u (x 0) 1 + ((k₂ : ℂ) + (g (x 0) : ℂ)) * u' (x 0) 1)
    have hfC := hf.ofReal_comp
    have hgC := hg.ofReal_comp
    have hW2 : ∀ a, HasDerivAt (fun s => Tv f g k₁ k₂ s (u s) (u' s) a) (![d0, d1] a) (x 0) := by
      intro a
      fin_cases a
      · have h := (((hu' 1).const_mul (-Complex.I)).add ((hfC.const_add (k₁ : ℂ)).mul
          ((hu (x 0) 1).const_mul (-Complex.I)))).add ((hgC.const_add (k₂ : ℂ)).mul (hu (x 0) 0))
        have hfun : (fun s => Tv f g k₁ k₂ s (u s) (u' s) 0) = fun s =>
            -Complex.I * u' s 1 + ((k₁ : ℂ) + (f s : ℂ)) * (-Complex.I * u s 1) +
              ((k₂ : ℂ) + (g s : ℂ)) * u s 0 := by
          funext s; simp [Tv]
        simp only [Fin.zero_eta, Fin.isValue]
        rw [hfun]
        exact h
      · have h := (((hu' 0).const_mul (-Complex.I)).add ((hfC.const_add (k₁ : ℂ)).mul
          ((hu (x 0) 0).const_mul Complex.I))).sub ((hgC.const_add (k₂ : ℂ)).mul (hu (x 0) 1))
        have hfun : (fun s => Tv f g k₁ k₂ s (u s) (u' s) 1) = fun s =>
            -Complex.I * u' s 0 + ((k₁ : ℂ) + (f s : ℂ)) * (Complex.I * u s 0) -
              ((k₂ : ℂ) + (g s : ℂ)) * u s 1 := by
          funext s; simp [Tv]
        simp only [Fin.mk_one, Fin.isValue]
        rw [hfun]
        exact h
    have h1 : spinCDirac α ψ = fun y => Ef k₁ k₂ y • Tv f g k₁ k₂ (y 0) (u (y 0)) (u' (y 0)) :=
      funext fun y => diracE f g k₁ k₂ u (u' (y 0)) y (fun a => hu (y 0) a)
    rw [h1, diracE f g k₁ k₂ (fun t => Tv f g k₁ k₂ t (u t) (u' t)) ![d0, d1] x hW2]
    show Ef k₁ k₂ x • _ = Ef k₁ k₂ x • _
    congr 1
    ext b
    fin_cases b <;>
      simp [Tv, A, d0, d1, pauli1, pauli2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      push_cast <;> ring_nf <;> simp only [Complex.I_sq, I_cube, I_four] <;> ring

end OMA.P14269

theorem OMA.solution : type_of% @OMA.S_mo_14269.main :=
  ⟨OMA.P14269.part1, ⟨OMA.P14269.part2a, OMA.P14269.part2b⟩, OMA.P14269.part3,
    OMA.P14269.part4⟩
