import OMAStatements.S_mo_66506_c2
import Mathlib

namespace P66506
open Matrix OMA.S_mo_66506_c2

variable {n : ℕ}

lemma herm_swap {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (v z : Fin n → ℂ) :
    star z ⬝ᵥ (A *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ z)) := by
  rw [Matrix.star_dotProduct, star_mulVec, hA.eq, ← dotProduct_mulVec]

lemma expand {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (z v : Fin n → ℂ) (t : ℝ) :
    symbol A (z + t • v) = symbol A z + t * (2 * (star v ⬝ᵥ (A *ᵥ z)).re) + t ^ 2 * symbol A v := by
  have h1 : t • v = (t : ℂ) • v := by ext i; simp
  have h2 := herm_swap hA v z
  unfold symbol
  rw [h1, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h2]
  simp
  ring

lemma lineD {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (z v : Fin n → ℂ) :
    lineDeriv ℝ (symbol A) z v = 2 * (star v ⬝ᵥ (A *ᵥ z)).re := by
  unfold lineDeriv
  simp_rw [expand hA]
  have h : HasDerivAt (fun t : ℝ => symbol A z + t * (2 * (star v ⬝ᵥ (A *ᵥ z)).re)
      + t ^ 2 * symbol A v) (0 + 1 * (2 * (star v ⬝ᵥ (A *ᵥ z)).re)
      + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * symbol A v) 0 :=
    (((hasDerivAt_const _ _).add ((hasDerivAt_id (0 : ℝ)).mul_const _))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  rw [h.deriv]; simp

lemma dq_symbol {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k : Fin n) (z : Fin n → ℂ) :
    dq (symbol A) k z = 2 * ((A *ᵥ z) k).re := by
  unfold dq; rw [lineD hA, ← Pi.single_star]; simp

lemma dp_symbol {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k : Fin n) (z : Fin n → ℂ) :
    dp (symbol A) k z = 2 * ((A *ᵥ z) k).im := by
  unfold dp; rw [lineD hA, ← Pi.single_star]; simp

lemma prodSym {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) :
    star z ⬝ᵥ ((A * B) *ᵥ z) = ∑ k, star ((A *ᵥ z) k) * (B *ᵥ z) k := by
  rw [← mulVec_mulVec, dotProduct_mulVec]
  have : star z ᵥ* A = star (A *ᵥ z) := by rw [star_mulVec, hA.eq]
  rw [this]; rfl

lemma metric {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    metricBracket (symbol A) (symbol B) = (fun z => 2 * symbol (A * B + B * A) z) := by
  funext z
  unfold metricBracket
  simp only [dq_symbol hA, dq_symbol hB, dp_symbol hA, dp_symbol hB]
  unfold symbol
  rw [add_mulVec, dotProduct_add, prodSym hA, prodSym hB, ← Finset.sum_add_distrib, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp; ring

lemma poisson {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    poissonBracket (symbol A) (symbol B) =
      (fun z => 2 * symbol ((-Complex.I) • (A * B - B * A)) z) := by
  funext z
  unfold poissonBracket
  simp only [dq_symbol hA, dq_symbol hB, dp_symbol hA, dp_symbol hB]
  unfold symbol
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, prodSym hA, prodSym hB,
    ← Finset.sum_sub_distrib, smul_eq_mul, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp; ring

lemma inj0 {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian) (h : ∀ z, symbol C z = 0) :
    C = 0 := by
  have h1 : ∀ z, C *ᵥ z = 0 := by
    intro z
    have e := expand hC z (C *ᵥ z) 1
    rw [h, h, h] at e
    have e2 : ((star (C *ᵥ z)) ⬝ᵥ (C *ᵥ z)).re = 0 := by linarith
    have e3 : ∑ k, ‖(C *ᵥ z) k‖ ^ 2 = 0 := by
      rw [← e2, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at e3
    funext k
    simpa using e3 k (Finset.mem_univ k)
  ext i j
  have := congrFun (h1 (Pi.single j 1)) i
  simpa using this

lemma sym_sub (C D : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    symbol (C - D) z = symbol C z - symbol D z := by
  unfold symbol; rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma sym_smul (c : ℝ) (D : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    symbol ((c : ℂ) • D) z = c * symbol D z := by
  unfold symbol; rw [smul_mulVec, dotProduct_smul]; simp

lemma inj {C D : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian) (hD : D.IsHermitian)
    (h : ∀ z, symbol C z = symbol D z) : C = D :=
  sub_eq_zero.1 (inj0 (hC.sub hD) fun z => by rw [sym_sub, h, sub_self])

lemma sym_one (z : Fin n → ℂ) : symbol (1 : Matrix (Fin n) (Fin n) ℂ) z = ∑ k, ‖z k‖ ^ 2 := by
  unfold symbol
  rw [one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp

lemma herm_anti {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B + B * A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq, add_comm]

lemma herm_smul (c : ℝ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ((c : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hA.eq]; simp

end P66506

open P66506 OMA.S_mo_66506_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_66506_c2.main := by
  intro n
  refine ⟨fun A B hA hB => ⟨poisson hA hB, metric hA hB, ?_, ?_⟩, ?_⟩
  · intro C hC
    have h2 : ((2 : ℂ) • (A * B + B * A)) = (((2 : ℝ) : ℂ) • (A * B + B * A)) := by norm_num
    rw [metric hA hB, h2]
    constructor
    · intro h
      refine inj hC (herm_smul 2 (herm_anti hA hB)) fun z => ?_
      rw [sym_smul, ← congrFun h z]
    · rintro rfl
      funext z
      rw [sym_smul]
  · intro c
    rw [metric hA hB]
    constructor
    · intro h z
      simp only [h, sym_smul, sym_one]; ring
    · intro h
      refine inj (herm_anti hA hB) (herm_smul c Matrix.isHermitian_one) fun z => ?_
      have := h z
      rw [sym_smul, sym_one]
      simp only at this
      linarith
  · intro hn
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).IsHermitian := Matrix.isHermitian_one
    refine ⟨1, 1, 1, h1, h1, h1, ?_⟩
    have e : metricBracket (symbol (1 : Matrix (Fin n) (Fin n) ℂ)) (symbol 1)
        = symbol (((4 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [metric h1 h1]; funext z
      have : (1 * 1 + 1 * 1 : Matrix (Fin n) (Fin n) ℂ) = ((2 : ℝ) : ℂ) • 1 := by
        norm_num [two_smul]
      rw [this, sym_smul, sym_smul]; ring
    rw [e, metric h1 (herm_smul 4 h1)]
    intro h
    have h3 := congrFun h (Pi.single ⟨0, hn⟩ 1)
    have h4 : (1 * (((4 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
        + (((4 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * 1) = ((8 : ℝ) : ℂ) • 1 := by
      rw [one_mul, mul_one, ← add_smul]; norm_num
    have h5 : symbol (1 : Matrix (Fin n) (Fin n) ℂ) (Pi.single ⟨0, hn⟩ 1) = 1 := by
      simp [symbol]
    simp only [Pi.add_apply, h4, sym_smul, h5, Pi.zero_apply] at h3
    norm_num at h3
