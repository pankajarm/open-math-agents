import OMAStatements.S_mo_513914_c2
import Mathlib

namespace Y3_513914
open Matrix OMA.S_mo_513914_c2

variable {F : Type} [Field F]

/-- equal pure tensors, one side nonzero -/
lemma left_of_eq {p q u w : Fin 2 → F} (hw : w ≠ 0) (h : vecMulVec p w = vecMulVec u q) : ∃ a : F, p = a • u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  simp only [Pi.zero_apply] at hj
  refine ⟨q j / w j, ?_⟩
  ext i
  have := congrFun (congrFun h i) j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at *
  field_simp
  linear_combination this

lemma right_of_eq {p q u w : Fin 2 → F} (hu : u ≠ 0) (h : vecMulVec u p = vecMulVec q w) : ∃ b : F, p = b • w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  simp only [Pi.zero_apply] at hj
  refine ⟨q j / u j, ?_⟩
  ext i
  have := congrFun (congrFun h j) i
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at *
  field_simp
  linear_combination this

lemma inv1 (A : SpecialLinearGroup (Fin 2) F) :
    ((A⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) = 1 := congrArg Subtype.val (inv_mul_cancel A)

lemma inv2 (A : SpecialLinearGroup (Fin 2) F) :
    (A : Matrix (Fin 2) (Fin 2) F) * ((A⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := congrArg Subtype.val (mul_inv_cancel A)

lemma mulVec_ne (A : SpecialLinearGroup (Fin 2) F) {u : Fin 2 → F} (hu : u ≠ 0) : (A : Matrix (Fin 2) (Fin 2) F) *ᵥ u ≠ 0 := by
  intro h
  apply hu
  have : ((A⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ u) = u := by
    rw [mulVec_mulVec, inv1, one_mulVec]
  rw [← this, h, mulVec_zero]

lemma vecMul_ne (A : SpecialLinearGroup (Fin 2) F) {u : Fin 2 → F} (hu : u ≠ 0) : u ᵥ* (A : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  intro h
  apply hu
  have : (u ᵥ* (A : Matrix (Fin 2) (Fin 2) F)) ᵥ* ((A⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = u := by
    rw [vecMul_vecMul, inv2, vecMul_one]
  rw [← this, h, zero_vecMul]

lemma singular (X : Matrix (Fin 2) (Fin 2) F) (hX : X ≠ 0) (hd : X.det = 0) : ∃ u w : Fin 2 → F, u ≠ 0 ∧ w ≠ 0 ∧
    X = vecMulVec u w := by
  rw [det_fin_two] at hd
  have : ∃ i j, X i j ≠ 0 := by
    by_contra h; push Not at h; exact hX (by ext i j; exact h i j)
  obtain ⟨i, j, hij⟩ := this
  have key : ∀ i j k l, X k l * X i j = X k j * X i l := by
    simp only [Fin.forall_fin_two]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      first | trivial | ring1 | linear_combination hd | linear_combination -hd
  refine ⟨fun k => X k j, fun l => X i l / X i j, fun h => hij (congrFun h i), fun h => ?_, ?_⟩
  · have := congrFun h j; simp [hij] at this
  · ext k l
    simp only [vecMulVec_apply]
    field_simp
    exact key i j k l

lemma stab_sing (A B : SpecialLinearGroup (Fin 2) F) (u w : Fin 2 → F) (hu : u ≠ 0) (hw : w ≠ 0) :
    Stab A B (vecMulVec u w) ↔ (∃ a : F, (A : Matrix (Fin 2) (Fin 2) F) *ᵥ u = a • u) ∧ (∃ b : F, w ᵥ* (B : Matrix (Fin 2) (Fin 2) F) = b • w) := by
  constructor
  · rintro ⟨t, ht, h⟩
    rw [mul_vecMulVec, vecMulVec_mul] at h
    have h' : vecMulVec ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ u) w = vecMulVec u (t • (w ᵥ* (B : Matrix (Fin 2) (Fin 2) F))) := by rw [h, vecMulVec_smul]
    refine ⟨left_of_eq hw h', ?_⟩
    obtain ⟨b, hb⟩ := right_of_eq hu h'.symm
    exact ⟨t⁻¹ * b, by rw [mul_smul, ← hb, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact mulVec_ne A hu (by rw [ha, zero_smul])
    have hb0 : b ≠ 0 := by rintro rfl; exact vecMul_ne B hw (by rw [hb, zero_smul])
    refine ⟨a / b, div_ne_zero ha0 hb0, ?_⟩
    rw [mul_vecMulVec, vecMulVec_mul, ha, hb, vecMulVec_smul, smul_vecMulVec, smul_smul, div_mul_cancel₀ _ hb0]

lemma nonsing (X : Matrix (Fin 2) (Fin 2) F) (hX : X.det ≠ 0) (A B : SpecialLinearGroup (Fin 2) F) :
    Stab A B X ↔ ((A : Matrix (Fin 2) (Fin 2) F) = X * (B : Matrix (Fin 2) (Fin 2) F) * X⁻¹ ∨ (A : Matrix (Fin 2) (Fin 2) F) = -(X * (B : Matrix (Fin 2) (Fin 2) F) * X⁻¹)) := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.2 hX
  constructor
  · rintro ⟨t, ht, h⟩
    have hA : (A : Matrix (Fin 2) (Fin 2) F) = t • (X * (B : Matrix (Fin 2) (Fin 2) F) * X⁻¹) := by
      rw [← smul_mul_assoc, ← h, mul_nonsing_inv_cancel_right _ _ hu]
    have hdet := congrArg Matrix.det h
    have dA : (A : Matrix (Fin 2) (Fin 2) F).det = 1 := A.2
    have dB : (B : Matrix (Fin 2) (Fin 2) F).det = 1 := B.2
    rw [det_mul, det_smul, det_mul, dA, dB] at hdet
    simp only [Fintype.card_fin, one_mul, mul_one] at hdet
    have h2 : t ^ 2 = 1 := mul_right_cancel₀ hX (by rw [← hdet, one_mul])
    rcases mul_self_eq_one_iff.1 ((sq t).symm.trans h2) with rfl | rfl
    · left; simpa using hA
    · right; simpa using hA
  · rintro (h | h)
    · exact ⟨1, one_ne_zero, by rw [h, nonsing_inv_mul_cancel_right _ _ hu, one_smul]⟩
    · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by rw [h, neg_mul, nonsing_inv_mul_cancel_right _ _ hu, neg_one_smul]⟩

lemma two (u : Fin 2 → F) (hu : u ≠ 0) (A B : SpecialLinearGroup (Fin 2) F) :
      (∀ w, (vecMulVec u w).det = 0) ∧
      ((∀ w, ∃ w', (A : Matrix (Fin 2) (Fin 2) F) * vecMulVec u w * ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = vecMulVec u w') ↔ ∃ a : F, (A : Matrix (Fin 2) (Fin 2) F) *ᵥ u = a • u) ∧
      ((∀ v, ∃ v', (A : Matrix (Fin 2) (Fin 2) F) * vecMulVec v u * ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = vecMulVec v' u) ↔ ∃ b : F, u ᵥ* (B : Matrix (Fin 2) (Fin 2) F) = b • u) := by
  refine ⟨fun w => by rw [det_fin_two]; simp only [vecMulVec_apply]; ring, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨w', h'⟩ := h u
    rw [mul_vecMulVec, vecMulVec_mul] at h'
    exact left_of_eq (vecMul_ne B⁻¹ hu) h'
  · rintro ⟨a, ha⟩ w
    exact ⟨a • (w ᵥ* ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)), by rw [mul_vecMulVec, vecMulVec_mul, ha, vecMulVec_smul, smul_vecMulVec]⟩
  · obtain ⟨v', h'⟩ := h u
    rw [mul_vecMulVec, vecMulVec_mul] at h'
    obtain ⟨b, hb⟩ := right_of_eq (mulVec_ne A hu) h'
    have hb0 : b ≠ 0 := by rintro rfl; exact vecMul_ne B⁻¹ hu (by rw [hb, zero_smul])
    refine ⟨b⁻¹, ?_⟩
    have e : (u ᵥ* ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ᵥ* (B : Matrix (Fin 2) (Fin 2) F) = u := by rw [vecMul_vecMul, inv1, vecMul_one]
    rw [hb, smul_vecMul] at e
    nth_rewrite 2 [← e]
    rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
  · rintro ⟨b, hb⟩ v
    have hb0 : b ≠ 0 := by rintro rfl; exact vecMul_ne B hu (by rw [hb, zero_smul])
    have e : (u ᵥ* (B : Matrix (Fin 2) (Fin 2) F)) ᵥ* ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = u := by rw [vecMul_vecMul, inv2, vecMul_one]
    have e' : u ᵥ* ((B⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = b⁻¹ • u := by
      rw [hb, smul_vecMul] at e
      nth_rewrite 2 [← e]
      rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    exact ⟨b⁻¹ • ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ v), by rw [mul_vecMulVec, vecMulVec_mul, e', vecMulVec_smul, smul_vecMulVec]⟩

end Y3_513914

theorem OMA.solution : type_of% @OMA.S_mo_513914_c2.main := by
  intro F _
  refine ⟨fun X hX hd => ?_, fun X hX A B => Y3_513914.nonsing X hX A B, fun u hu A B => Y3_513914.two u hu A B⟩
  obtain ⟨u, w, hu, hw, rfl⟩ := Y3_513914.singular X hX hd
  exact ⟨u, w, hu, hw, rfl, fun A B => Y3_513914.stab_sing A B u w hu hw⟩
