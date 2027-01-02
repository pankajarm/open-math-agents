import OMAStatements.S_mo_304780_c2
import Mathlib

namespace P_mo_304780_c2
open OMA.S_mo_304780_c2

variable {K : Type} [Field K]

theorem exNe {a : Fin 2 → K} (ha : a ≠ 0) : ∃ i, a i ≠ 0 := Function.ne_iff.mp ha

theorem tensInj {a : Fin 2 → K} (ha : a ≠ 0) {v w : Fin 4 → K} (h : tens a v = tens a w) :
    v = w := by
  obtain ⟨i, hi⟩ := exNe ha
  funext j
  exact mul_left_cancel₀ hi (congrFun (congrFun h i) j)

/-- A `2 x 4` matrix with vanishing minors factors. -/
theorem factor (x : Fin 2 → Fin 4 → K) (h : ∀ i j, x 0 i * x 1 j = x 0 j * x 1 i) :
    ∃ a : Fin 2 → K, a ≠ 0 ∧ ∃ v : Fin 4 → K, x = tens a v := by
  by_cases h0 : x 0 = 0
  · refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), x 1, ?_⟩
    funext i j
    fin_cases i
    · simp [tens, h0]
    · simp [tens]
  · obtain ⟨m, hm⟩ : ∃ m, x 0 m ≠ 0 := Function.ne_iff.mp h0
    refine ⟨![1, x 1 m / x 0 m], fun h => one_ne_zero (congrFun h 0), x 0, ?_⟩
    funext i j
    fin_cases i
    · simp [tens]
    · simp only [tens, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      linear_combination h m j

theorem minors (x : Fin 2 → Fin 4 → K)
    (h1 : x 1 0 * x 0 1 - x 0 0 * x 1 1 = 0) (h2 : -(x 1 1 * x 0 3) + x 0 1 * x 1 3 = 0)
    (h3 : -(x 1 0 * x 0 3) + x 0 0 * x 1 3 = 0) (h4 : -(x 1 1 * x 0 2) + x 0 1 * x 1 2 = 0)
    (h5 : -(x 1 0 * x 0 2) + x 0 0 * x 1 2 = 0) (h6 : x 1 2 * x 0 3 - x 0 2 * x 1 3 = 0) :
    ∀ i j, x 0 i * x 1 j = x 0 j * x 1 i := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination -h1
  · linear_combination h5
  · linear_combination h3
  · linear_combination h1
  · linear_combination h4
  · linear_combination h2
  · linear_combination -h5
  · linear_combination -h4
  · linear_combination -h6
  · linear_combination -h3
  · linear_combination -h2
  · linear_combination h6

theorem ofTens {a : Fin 2 → K} (ha : a ≠ 0) (v : Fin 4 → K) (r : Fin 4 → K)
    (h0 : tens a v 0 0 * r 0 + tens a v 0 1 * r 1 + tens a v 0 2 * r 2 + tens a v 0 3 * r 3 = 0)
    (h1 : tens a v 1 0 * r 0 + tens a v 1 1 * r 1 + tens a v 1 2 * r 2 + tens a v 1 3 * r 3 = 0) :
    ∑ j, v j * r j = 0 := by
  rw [Fin.sum_univ_four]
  simp only [tens] at h0 h1
  obtain ⟨i, hi⟩ := exNe ha
  refine (mul_eq_zero.mp (?_ : a i * _ = 0)).resolve_left hi
  fin_cases i
  · simp only [Fin.zero_eta]; linear_combination h0
  · simp only [Fin.mk_one]; linear_combination h1

theorem fibreOne (x y : Fin 2 → Fin 4 → K) :
    InFibre 1 0 x y ↔ ∃ a : Fin 2 → K, a ≠ 0 ∧ InQ a x y := by
  constructor
  · rintro ⟨b1, b2, b3, b4, h1, h2, h3, h4, h5, h6⟩
    simp only [one_mul, zero_mul, add_zero] at h1 h2 h3 h4 h5 h6
    obtain ⟨a, ha, v, rfl⟩ := factor x (minors x h1 h2 h3 h4 h5 h6)
    exact ⟨a, ha, v, rfl, ofTens ha v _ b1 b3, ofTens ha v _ b2 b4⟩
  · rintro ⟨a, -, v, rfl, h0, h1⟩
    rw [Fin.sum_univ_four] at h0 h1
    simp only [InFibre, tens]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination a 0 * h0
    · linear_combination a 0 * h1
    · linear_combination a 1 * h0
    · linear_combination a 1 * h1
    all_goals ring

/-- Exchanging `x` and `y` exchanges the two poles. -/
theorem swap (x y : Fin 2 → Fin 4 → K) : InFibre 0 1 x y ↔ InFibre 1 0 y x := by
  simp only [InFibre, one_mul, zero_mul, zero_add, add_zero]
  constructor
  · rintro ⟨b1, b2, b3, b4, h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination b1
    · linear_combination b3
    · linear_combination b2
    · linear_combination b4
    · linear_combination -h6
    · linear_combination h5
    · linear_combination -h4
    · linear_combination -h3
    · linear_combination h2
    · linear_combination -h1
  · rintro ⟨b1, b2, b3, b4, h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination b1
    · linear_combination b3
    · linear_combination b2
    · linear_combination b4
    · linear_combination -h6
    · linear_combination h5
    · linear_combination -h4
    · linear_combination -h3
    · linear_combination h2
    · linear_combination -h1

theorem scale (a : Fin 2 → K) (c : K) (hc : c ≠ 0) (x y : Fin 2 → Fin 4 → K) :
    InQ (c • a) x y ↔ InQ a x y := by
  constructor
  · rintro ⟨v, rfl, h0, h1⟩
    refine ⟨c • v, ?_, ?_, ?_⟩
    · funext i j; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  · rintro ⟨v, rfl, h0, h1⟩
    refine ⟨c⁻¹ • v, ?_, ?_, ?_⟩
    · funext i j; simp only [tens, Pi.smul_apply, smul_eq_mul]; field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]

theorem meet (a b : Fin 2 → K) (hd : a 0 * b 1 - a 1 * b 0 ≠ 0) (x y : Fin 2 → Fin 4 → K) :
    (InQ a x y ∧ InQ b x y) ↔ x = 0 := by
  constructor
  · rintro ⟨⟨v, rfl, -, -⟩, ⟨w, hw, -, -⟩⟩
    have hv : v = 0 := by
      funext j
      have e0 : a 0 * v j = b 0 * w j := congrFun (congrFun hw 0) j
      have e1 : a 1 * v j = b 1 * w j := congrFun (congrFun hw 1) j
      refine (mul_eq_zero.mp ?_).resolve_left hd
      linear_combination b 1 * e0 - b 0 * e1
    subst hv
    funext i j
    simp [tens]
  · rintro rfl
    have h : ∀ c : Fin 2 → K, InQ c 0 y := fun c =>
      ⟨0, by funext i j; simp [tens], by simp, by simp⟩
    exact ⟨h a, h b⟩

theorem line (a : Fin 2 → K) (ha : a ≠ 0) (y : Fin 2 → Fin 4 → K) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧
      ∀ c : K, InQ a (c • tens a v) y ∧ (c • tens a v = 0 ↔ c = 0) := by
  obtain ⟨v, h, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of y : Matrix (Fin 2) (Fin 4) K).mulVecLin)
      (by simp))
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
  have hk : ∀ k, ∑ j, v j * y k j = 0 := by
    intro k
    have := congrFun h k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨v, hv, fun c => ⟨⟨c • v, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · funext i j; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hk, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hk, mul_zero]
  · intro h0
    refine (smul_eq_zero.mp h0).resolve_right fun ht => hv (tensInj ha (ht.trans ?_))
    funext i j; simp [tens]
  · rintro rfl; exact zero_smul _ _

end P_mo_304780_c2

theorem OMA.solution : type_of% @OMA.S_mo_304780_c2.main := by
  intro K _
  refine ⟨P_mo_304780_c2.fibreOne,
    fun x y => (P_mo_304780_c2.swap x y).trans (P_mo_304780_c2.fibreOne y x),
    fun a ha => ⟨fun v w h => P_mo_304780_c2.tensInj ha h, fun v y => ⟨?_, ?_⟩⟩,
    P_mo_304780_c2.scale, P_mo_304780_c2.meet, P_mo_304780_c2.line⟩
  · rintro ⟨w, hw, h⟩
    rwa [P_mo_304780_c2.tensInj ha hw]
  · exact fun h => ⟨v, rfl, h⟩
