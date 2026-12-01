import OMAStatements.S_mo_351392
import Mathlib

namespace OMA.W205c

open ValuativeRel OMA.S_mo_351392

universe u

variable {F : Type u} [Field F] [ValuativeRel F]

lemma memO (x : F) : x ∈ Integers F ↔ valuation F x ≤ 1 := Iff.rfl

lemma scale_val (γ : (ValueGroupWithZero F)ˣ) : valuation F (scale γ) = γ :=
  Classical.choose_spec (valuation_surjective (γ : ValueGroupWithZero F))

lemma scale_ne (γ : (ValueGroupWithZero F)ˣ) : scale γ ≠ 0 := by
  intro h
  have := scale_val γ
  rw [h, map_zero] at this
  exact γ.ne_zero this.symm

lemma isUnit_of_val (x : Integers F) (h : valuation F (x : F) = 1) : IsUnit x := by
  have hx : (x : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have hi : (x : F)⁻¹ ∈ Integers F := by
    rw [memO, map_inv₀, h, inv_one]
  refine ⟨⟨x, ⟨_, hi⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext; simp [hx]
  · apply Subtype.ext; simp [hx]

lemma val_entry (R X Q : Matrix (Fin 2) (Fin 2) F) (ρ : ValueGroupWithZero F)
    (hR : ∀ i j, valuation F (R i j) ≤ 1) (hQ : ∀ i j, valuation F (Q i j) ≤ 1)
    (hX : ∀ i j, valuation F (X i j) ≤ ρ) (i j : Fin 2) :
    valuation F ((R * X * Q) i j) ≤ ρ := by
  rw [Matrix.mul_apply]
  apply Valuation.map_sum_le
  intro l _
  rw [Matrix.mul_apply, map_mul]
  have : valuation F (∑ k, R i k * X k l) ≤ ρ := by
    apply Valuation.map_sum_le
    intro k _
    rw [map_mul]
    calc valuation F (R i k) * valuation F (X k l) ≤ 1 * ρ := mul_le_mul' (hR i k) (hX k l)
      _ = ρ := one_mul ρ
  calc valuation F (∑ k, R i k * X k l) * valuation F (Q l j) ≤ ρ * 1 := mul_le_mul' this (hQ l j)
    _ = ρ := mul_one ρ

/-- the conjugation identity behind the cyclic vector -/
lemma conj_id (A : Matrix (Fin 2) (Fin 2) F) (s x v0 v1 : F) (hs : s ≠ 0) :
    let m00 := A 0 0 / s - x
    let m01 := A 0 1 / s
    let m10 := A 1 0 / s
    let m11 := A 1 1 / s - x
    A * !![v0, m00 * v0 + m01 * v1; v1, m10 * v0 + m11 * v1] =
      !![v0, m00 * v0 + m01 * v1; v1, m10 * v0 + m11 * v1] *
        (s • (x • (1 : Matrix (Fin 2) (Fin 2) F) + companion (m00 + m11) (m00 * m11 - m01 * m10))) := by
  intro m00 m01 m10 m11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m00, m01, m10, m11, companion, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring


lemma vdiv (a s : F) (hs : s ≠ 0) (h : valuation F a ≤ valuation F s) :
    valuation F (a / s) ≤ 1 := by
  have hv : valuation F s ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hv)]
  exact h

lemma vdiv_eq (a s : F) (hs : s ≠ 0) (h : valuation F a = valuation F s) :
    valuation F (a / s) = 1 := by
  have hv : valuation F s ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  rw [map_div₀, h, div_self hv]

lemma build (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (γ : (ValueGroupWithZero F)ˣ)
    (q : ScalarCoset F) (v0 v1 : F) (h0 : v0 ∈ Integers F) (h1 : v1 ∈ Integers F)
    (i00 : A 0 0 / scale γ - q.out ∈ Integers F) (i01 : A 0 1 / scale γ ∈ Integers F)
    (i10 : A 1 0 / scale γ ∈ Integers F) (i11 : A 1 1 / scale γ - q.out ∈ Integers F)
    (hdet : valuation F (v0 * ((A 1 0 / scale γ) * v0 + (A 1 1 / scale γ - q.out) * v1) -
      ((A 0 0 / scale γ - q.out) * v0 + (A 0 1 / scale γ) * v1) * v1) = 1) :
    ∃ B : Matrix (Fin 2) (Fin 2) F,
      B.det ≠ 0 ∧ IsRepresentative B ∧ IntegralConjugate A B := by
  set s := scale γ with hsdef
  set x := q.out with hxdef
  have hs : s ≠ 0 := scale_ne γ
  set m00 := A 0 0 / s - x
  set m01 := A 0 1 / s
  set m10 := A 1 0 / s
  set m11 := A 1 1 / s - x
  let O := Integers F
  have it : m00 + m11 ∈ O := add_mem i00 i11
  have id : m00 * m11 - m01 * m10 ∈ O := sub_mem (mul_mem i00 i11) (mul_mem i01 i10)
  have w0 : m00 * v0 + m01 * v1 ∈ O := add_mem (mul_mem i00 h0) (mul_mem i01 h1)
  have w1 : m10 * v0 + m11 * v1 ∈ O := add_mem (mul_mem i10 h0) (mul_mem i11 h1)
  let Pm : Matrix (Fin 2) (Fin 2) (Integers F) :=
    !![⟨v0, h0⟩, ⟨_, w0⟩; ⟨v1, h1⟩, ⟨_, w1⟩]
  have hPdet : IsUnit Pm.det := by
    apply isUnit_of_val
    rw [Matrix.det_fin_two_of]
    simpa using hdet
  let P : Matrix.GeneralLinearGroup (Fin 2) (Integers F) :=
    ((Matrix.isUnit_iff_isUnit_det Pm).2 hPdet).unit
  have hPF : (P : Matrix (Fin 2) (Fin 2) (Integers F)).map (Integers F).toSubring.subtype =
      !![v0, m00 * v0 + m01 * v1; v1, m10 * v0 + m11 * v1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have key := conj_id A s x v0 v1 hs
  refine ⟨s • (x • (1 : Matrix (Fin 2) (Fin 2) F) + companion (m00 + m11) (m00 * m11 - m01 * m10)),
    ?_, ?_, ?_⟩
  · intro hB
    have := congrArg Matrix.det key
    rw [Matrix.det_mul, Matrix.det_mul, hB, mul_zero] at this
    have hP0 : (!![v0, m00 * v0 + m01 * v1; v1, m10 * v0 + m11 * v1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      intro h0'
      have : valuation F (v0 * (m10 * v0 + m11 * v1) - (m00 * v0 + m01 * v1) * v1) = 0 := by
        rw [h0', map_zero]
      rw [hdet] at this
      exact one_ne_zero this
    exact hA ((mul_eq_zero.1 this).resolve_right hP0)
  · right
    exact ⟨γ, q, ⟨_, it⟩, ⟨_, id⟩, rfl⟩
  · refine ⟨P, ?_⟩
    simp only
    rw [hPF]
    exact key


lemma exists_rep (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) F,
      B.det ≠ 0 ∧ IsRepresentative B ∧ IntegralConjugate A B := by
  set ℓ := max (max (valuation F (A 0 1)) (valuation F (A 1 0))) (valuation F (A 1 1 - A 0 0))
    with hℓdef
  by_cases hℓ : ℓ = 0
  · have e1 : valuation F (A 0 1) ≤ ℓ := le_trans (le_max_left _ _) (le_max_left _ _)
    have e2 : valuation F (A 1 0) ≤ ℓ := le_trans (le_max_right _ _) (le_max_left _ _)
    have e3 : valuation F (A 1 1 - A 0 0) ≤ ℓ := le_max_right _ _
    rw [hℓ, le_zero_iff, Valuation.zero_iff] at e1 e2 e3
    refine ⟨A, hA, Or.inl ⟨A 0 0, ?_⟩, ⟨1, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2] <;> linear_combination e3
    · simp
  · let γ : (ValueGroupWithZero F)ˣ := Units.mk0 ℓ hℓ
    have hvs : valuation F (scale γ) = ℓ := scale_val γ
    have hs : scale γ ≠ 0 := scale_ne γ
    let q : ScalarCoset F := QuotientAddGroup.mk (A 0 0 / scale γ)
    have hq : (QuotientAddGroup.mk q.out : ScalarCoset F) = QuotientAddGroup.mk (A 0 0 / scale γ) :=
      QuotientAddGroup.out_eq' q
    have i00 : A 0 0 / scale γ - q.out ∈ Integers F := by
      have := QuotientAddGroup.eq.1 hq
      have e : A 0 0 / scale γ - q.out = -q.out + A 0 0 / scale γ := by ring
      rw [e]; exact this
    have e1 : valuation F (A 0 1) ≤ ℓ := le_trans (le_max_left _ _) (le_max_left _ _)
    have e2 : valuation F (A 1 0) ≤ ℓ := le_trans (le_max_right _ _) (le_max_left _ _)
    have e3 : valuation F (A 1 1 - A 0 0) ≤ ℓ := le_max_right _ _
    have i01 : A 0 1 / scale γ ∈ Integers F := vdiv _ _ hs (hvs ▸ e1)
    have i10 : A 1 0 / scale γ ∈ Integers F := vdiv _ _ hs (hvs ▸ e2)
    have i11 : A 1 1 / scale γ - q.out ∈ Integers F := by
      have e : A 1 1 / scale γ - q.out = (A 1 1 - A 0 0) / scale γ + (A 0 0 / scale γ - q.out) := by
        field_simp; ring
      rw [e]; exact add_mem (vdiv _ _ hs (hvs ▸ e3)) i00
    have z0 : (0:F) ∈ Integers F := zero_mem _
    have o1 : (1:F) ∈ Integers F := one_mem _
    by_cases ha : valuation F (A 1 0) = ℓ
    · refine build A hA γ q 1 0 o1 z0 i00 i01 i10 i11 ?_
      have e : (1:F) * ((A 1 0 / scale γ) * 1 + (A 1 1 / scale γ - q.out) * 0) -
          ((A 0 0 / scale γ - q.out) * 1 + (A 0 1 / scale γ) * 0) * 0 = A 1 0 / scale γ := by ring
      rw [e]; exact vdiv_eq _ _ hs (hvs ▸ ha)
    by_cases hb : valuation F (A 0 1) = ℓ
    · refine build A hA γ q 0 1 z0 o1 i00 i01 i10 i11 ?_
      have e : (0:F) * ((A 1 0 / scale γ) * 0 + (A 1 1 / scale γ - q.out) * 1) -
          ((A 0 0 / scale γ - q.out) * 0 + (A 0 1 / scale γ) * 1) * 1 = -(A 0 1 / scale γ) := by ring
      rw [e, Valuation.map_neg]; exact vdiv_eq _ _ hs (hvs ▸ hb)
    · have ha' : valuation F (A 1 0) < ℓ := lt_of_le_of_ne e2 ha
      have hb' : valuation F (A 0 1) < ℓ := lt_of_le_of_ne e1 hb
      have hc : valuation F (A 1 1 - A 0 0) = ℓ := by
        rcases max_choice (max (valuation F (A 0 1)) (valuation F (A 1 0)))
          (valuation F (A 1 1 - A 0 0)) with h | h
        · exfalso
          rw [← hℓdef] at h
          rcases max_choice (valuation F (A 0 1)) (valuation F (A 1 0)) with h' | h'
          · rw [h'] at h; exact hb h.symm
          · rw [h'] at h; exact ha h.symm
        · rw [← hℓdef] at h; exact h.symm
      refine build A hA γ q 1 1 o1 o1 i00 i01 i10 i11 ?_
      have e : (1:F) * ((A 1 0 / scale γ) * 1 + (A 1 1 / scale γ - q.out) * 1) -
          ((A 0 0 / scale γ - q.out) * 1 + (A 0 1 / scale γ) * 1) * 1 =
          ((A 1 1 - A 0 0) + (A 1 0 - A 0 1)) / scale γ := by field_simp; ring
      rw [e]
      apply vdiv_eq _ _ hs
      rw [hvs, Valuation.map_add_eq_of_lt_left, hc]
      rw [hc]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha' hb')


lemma gl_data (A B1 B2 : Matrix (Fin 2) (Fin 2) F) (c1 : IntegralConjugate A B1)
    (c2 : IntegralConjugate A B2) :
    ∃ Q R : Matrix (Fin 2) (Fin 2) F, (∀ i j, valuation F (Q i j) ≤ 1) ∧
      (∀ i j, valuation F (R i j) ≤ 1) ∧ Q * R = 1 ∧ R * Q = 1 ∧ B1 * Q = Q * B2 := by
  obtain ⟨P1, h1⟩ := c1
  obtain ⟨P2, h2⟩ := c2
  simp only at h1 h2
  let f := (Integers F).toSubring.subtype
  have hm : ∀ G H : Matrix.GeneralLinearGroup (Fin 2) (Integers F),
      ((G * H : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) : Matrix (Fin 2) (Fin 2) _).map f =
        (G : Matrix (Fin 2) (Fin 2) _).map f * (H : Matrix (Fin 2) (Fin 2) _).map f := by
    intro G H; rw [Units.val_mul, Matrix.map_mul]
  have hinv : ∀ G : Matrix.GeneralLinearGroup (Fin 2) (Integers F),
      (G : Matrix (Fin 2) (Fin 2) _).map f * ((G⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) :
        Matrix (Fin 2) (Fin 2) _).map f = 1 ∧
      ((G⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) :
        Matrix (Fin 2) (Fin 2) _).map f * (G : Matrix (Fin 2) (Fin 2) _).map f = 1 := by
    intro G
    constructor
    · rw [← hm, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]
    · rw [← hm, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]
  have hint : ∀ G : Matrix.GeneralLinearGroup (Fin 2) (Integers F), ∀ i j,
      valuation F (((G : Matrix (Fin 2) (Fin 2) _).map f) i j) ≤ 1 :=
    fun G i j => ((G : Matrix (Fin 2) (Fin 2) (Integers F)) i j).2
  set P1F := (P1 : Matrix (Fin 2) (Fin 2) _).map f
  set P2F := (P2 : Matrix (Fin 2) (Fin 2) _).map f
  set P1i := ((P1⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) : Matrix (Fin 2) (Fin 2) _).map f
  set P2i := ((P2⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) : Matrix (Fin 2) (Fin 2) _).map f
  obtain ⟨a1, a2⟩ := hinv P1
  obtain ⟨b1, b2⟩ := hinv P2
  refine ⟨P1i * P2F, P2i * P1F, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [← hm]; exact hint _ i j
  · intro i j; rw [← hm]; exact hint _ i j
  · calc P1i * P2F * (P2i * P1F) = P1i * (P2F * P2i) * P1F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [b1, Matrix.mul_one, a2]
  · calc P2i * P1F * (P1i * P2F) = P2i * (P1F * P1i) * P2F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a1, Matrix.mul_one, b2]
  · have e1 : P1i * A = B1 * P1i := by
      calc P1i * A = P1i * A * (P1F * P1i) := by rw [a1, Matrix.mul_one]
        _ = P1i * (A * P1F) * P1i := by simp only [Matrix.mul_assoc]
        _ = (P1i * P1F) * B1 * P1i := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = B1 * P1i := by rw [a2, Matrix.one_mul]
    calc B1 * (P1i * P2F) = (B1 * P1i) * P2F := by rw [Matrix.mul_assoc]
      _ = P1i * (A * P2F) := by rw [← e1, Matrix.mul_assoc]
      _ = P1i * P2F * B2 := by rw [h2, Matrix.mul_assoc]


lemma lev (γ1 γ2 : (ValueGroupWithZero F)ˣ) (q1 q2 : ScalarCoset F) (t1 d1 t2 d2 : Integers F)
    (Q R : Matrix (Fin 2) (Fin 2) F) (hQ : ∀ i j, valuation F (Q i j) ≤ 1)
    (hR : ∀ i j, valuation F (R i j) ≤ 1) (RQ : R * Q = 1)
    (h : normalForm γ2 q2 t2 d2 = R * normalForm γ1 q1 t1 d1 * Q) :
    valuation F (scale γ2) ≤ γ1 ∧
      valuation F (scale γ2 * q2.out - scale γ1 * q1.out) ≤ γ1 := by
  set x := scale γ1 * q1.out
  have hX : normalForm γ1 q1 t1 d1 - x • (1 : Matrix (Fin 2) (Fin 2) F) =
      scale γ1 • companion (t1 : F) (d1 : F) := by
    simp only [normalForm, x, smul_add, smul_smul]
    abel
  have hRX : R * (normalForm γ1 q1 t1 d1 - x • (1 : Matrix (Fin 2) (Fin 2) F)) * Q =
      normalForm γ2 q2 t2 d2 - x • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, RQ]
  have hent : ∀ i j, valuation F ((scale γ1 • companion (t1 : F) (d1 : F)) i j) ≤ γ1 := by
    have ht : valuation F (t1 : F) ≤ 1 := t1.2
    have hd : valuation F (d1 : F) ≤ 1 := d1.2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [companion, scale_val] <;> first | exact hd | exact ht
  have key := val_entry R _ Q γ1 hR hQ (hX ▸ hent)
  rw [hRX] at key
  constructor
  · have := key 1 0
    simpa [normalForm, companion] using this
  · have := key 0 0
    simpa [normalForm, companion, x] using this


lemma uniq (B1 B2 Q R : Matrix (Fin 2) (Fin 2) F) (hQ : ∀ i j, valuation F (Q i j) ≤ 1)
    (hR : ∀ i j, valuation F (R i j) ≤ 1) (QR : Q * R = 1) (RQ : R * Q = 1)
    (hc : B1 * Q = Q * B2) (r1 : IsRepresentative B1) (r2 : IsRepresentative B2) : B1 = B2 := by
  have e2 : B2 = R * B1 * Q := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, RQ, Matrix.one_mul]
  have e1 : B1 = Q * B2 * R := by rw [← hc, Matrix.mul_assoc, QR, Matrix.mul_one]
  rcases r2 with ⟨b, rfl⟩ | ⟨γ2, q2, t2, d2, rfl⟩
  · rw [e1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, QR]
  rcases r1 with ⟨a, rfl⟩ | ⟨γ1, q1, t1, d1, rfl⟩
  · rw [e2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, RQ]
  obtain ⟨l1, m1⟩ := lev γ1 γ2 q1 q2 t1 d1 t2 d2 Q R hQ hR RQ e2
  obtain ⟨l2, -⟩ := lev γ2 γ1 q2 q1 t2 d2 t1 d1 R Q hR hQ QR e1
  rw [scale_val] at l1 l2
  have hγ : γ1 = γ2 := Units.ext (le_antisymm l2 l1)
  subst hγ
  have hs := scale_ne γ1
  have hq : q1 = q2 := by
    have : q2.out - q1.out ∈ Integers F := by
      have e : q2.out - q1.out = (scale γ1 * q2.out - scale γ1 * q1.out) / scale γ1 := by
        field_simp
      rw [e]; exact vdiv _ _ hs (by rw [scale_val]; exact m1)
    rw [← QuotientAddGroup.out_eq' q1, ← QuotientAddGroup.out_eq' q2]
    apply QuotientAddGroup.eq.2
    have e : -q1.out + q2.out = q2.out - q1.out := by ring
    rw [e]; exact this
  subst hq
  have htr : Matrix.trace (normalForm γ1 q1 t1 d1) = Matrix.trace (normalForm γ1 q1 t2 d2) := by
    rw [e2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, QR, Matrix.one_mul]
  have hdt : Matrix.det (normalForm γ1 q1 t1 d1) = Matrix.det (normalForm γ1 q1 t2 d2) := by
    rw [e2, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det R), mul_assoc,
      ← Matrix.det_mul, RQ, Matrix.det_one, mul_one]
  simp [normalForm, companion, Matrix.trace_fin_two, Matrix.det_fin_two] at htr hdt
  have ht : t1 = t2 := by
    rcases htr with h | h
    · exact h
    · exact absurd h hs
  subst ht
  have hd : (d1 : F) = d2 := by
    have : scale γ1 * scale γ1 * ((d1 : F) - d2) = 0 := by linear_combination hdt
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (mul_self_eq_zero.1 h) hs
    · exact sub_eq_zero.1 h
  rw [Subtype.ext hd]

end OMA.W205c

open OMA.W205c in
theorem OMA.solution : type_of% @OMA.S_mo_351392.main := by
  intro F _ _ _ _ A hA
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_rep A hA
  refine ⟨B, ⟨hB1, hB2, hB3⟩, ?_⟩
  rintro B' ⟨-, hB2', hB3'⟩
  obtain ⟨Q, R, hQ, hR, QR, RQ, hc⟩ := gl_data A B' B hB3' hB3
  exact uniq B' B Q R hQ hR QR RQ hc hB2' hB2
