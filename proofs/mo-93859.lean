import OMAStatements.S_mo_93859
import Mathlib

-- Credit: @pankajarm

namespace OMA.X938

open OMA.S_mo_93859

theorem part1 : ∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ M : Sym3 K,
      sym3Det M ≠ 0 ↔
        ∀ x0 x1 x2 : K, gradQuad M x0 x1 x2 = (0, 0, 0) → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  intro K _ h2 M
  let A : Matrix (Fin 3) (Fin 3) K :=
    !![M.a00, M.a01, M.a02; M.a01, M.a11, M.a12; M.a02, M.a12, M.a22]
  have hdet : A.det = sym3Det M := by
    simp only [A, Matrix.det_fin_three, sym3Det]
    simp
    ring
  have hg : ∀ x0 x1 x2 : K, gradQuad M x0 x1 x2 = (0, 0, 0) ↔ Matrix.mulVec A ![x0, x1, x2] = 0 := by
    intro x0 x1 x2
    simp only [gradQuad, Prod.mk.injEq, mul_eq_zero, h2, false_or]
    constructor
    · rintro ⟨e1, e2, e3⟩
      ext i
      fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination e1
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination e2
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination e3
    · intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
      exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩
  rw [← hdet]
  constructor
  · intro hd x0 x1 x2 hx
    rw [hg] at hx
    by_contra hne
    apply hd
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![x0, x1, x2], ?_, hx⟩
    intro hv
    apply hne
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  · intro h hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hv' : v = ![v 0, v 1, v 2] := by
      ext i; fin_cases i <;> rfl
    rw [hv'] at hv
    obtain ⟨a, b, c⟩ := h (v 0) (v 1) (v 2) ((hg _ _ _).mpr hv)
    apply hv0
    rw [hv']
    ext i; fin_cases i <;> simp [a, b, c]

theorem part2 : ∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ a0 a1 a2 : Jet2 K,
      a0.c0 ≠ 0 → a1.c0 ≠ 0 → a2.c0 = 0 →
      (jet2IsSmooth a2 ↔ jet2IsSmooth (sym3DetJet2 (sym3DiagJet2 a0 a1 a2))) := by
  intro K _ _ a0 a1 a2 h0 h1 h2
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := a0
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := a1
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := a2
  simp only at h0 h1 h2
  subst h2
  simp only [jet2IsSmooth, sym3DetJet2, sym3DiagJet2, jet2Sub, jet2Add, jet2Mul, jet2Two,
    jet2Zero]
  have hp : p0 * q0 ≠ 0 := mul_ne_zero h0 h1
  constructor
  · rintro ⟨-, h | h⟩
    · refine ⟨by ring, Or.inl ?_⟩
      have : p0 * q0 * r1 ≠ 0 := mul_ne_zero hp h
      intro hc; apply this; linear_combination hc
    · refine ⟨by ring, Or.inr ?_⟩
      have : p0 * q0 * r2 ≠ 0 := mul_ne_zero hp h
      intro hc; apply this; linear_combination hc
  · rintro ⟨-, h | h⟩
    · refine ⟨by simp, Or.inl ?_⟩
      intro hc; apply h; rw [hc]; ring
    · refine ⟨by simp, Or.inr ?_⟩
      intro hc; apply h; rw [hc]; ring

theorem resZero {K : Type*} [Field K] (b1 m1 d1 b2 m2 d2 x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h1 : binQuadEval b1 m1 d1 x y = 0) (h2 : binQuadEval b2 m2 d2 x y = 0) :
    binQuadRes b1 m1 d1 b2 m2 d2 = 0 := by
  simp only [binQuadEval, binQuadRes] at *
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    have hb1 : b1 = 0 := by
      have : b1 * x ^ 2 = 0 := by linear_combination h1
      simpa [hx] using this
    have hb2 : b2 = 0 := by
      have : b2 * x ^ 2 = 0 := by linear_combination h2
      simpa [hx] using this
    subst hb1 hb2; ring
  · set s := x * y⁻¹ with hs
    have hx : x = s * y := by rw [hs, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have e1 : b1 * s ^ 2 + m1 * s + d1 = 0 := by
      have : y ^ 2 * (b1 * s ^ 2 + m1 * s + d1) = 0 := by rw [hx] at h1; linear_combination h1
      simpa [hy2] using this
    have e2 : b2 * s ^ 2 + m2 * s + d2 = 0 := by
      have : y ^ 2 * (b2 * s ^ 2 + m2 * s + d2) = 0 := by rw [hx] at h2; linear_combination h2
      simpa [hy2] using this
    have hd1 : d1 = -(b1 * s ^ 2 + m1 * s) := by linear_combination e1
    have hd2 : d2 = -(b2 * s ^ 2 + m2 * s) := by linear_combination e2
    rw [hd1, hd2]; ring

theorem resL0 {K : Type*} [Field K]
    (hyp : ∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0)
    (b1 m1 b2 m2 d2 : K) (hr : binQuadRes b1 m1 0 b2 m2 d2 = 0) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval b1 m1 0 x y = 0 ∧ binQuadEval b2 m2 d2 x y = 0 := by
  have hf : binQuadRes b1 m1 0 b2 m2 d2 = d2 * (b2 * m1 ^ 2 - m2 * m1 * b1 + d2 * b1 ^ 2) := by
    simp only [binQuadRes]; ring
  rw [hf] at hr
  rcases mul_eq_zero.mp hr with h | h
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [binQuadEval], by simp [binQuadEval, h]⟩
  · by_cases hm : m1 = 0 ∧ b1 = 0
    · obtain ⟨hm1, hb1⟩ := hm
      subst hm1 hb1
      obtain ⟨x, y, hxy, hq⟩ := hyp b2 m2 d2
      exact ⟨x, y, hxy, by simp [binQuadEval], hq⟩
    · refine ⟨m1, -b1, ?_, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        exact hm ⟨hc.1, neg_eq_zero.mp hc.2⟩
      · simp only [binQuadEval]; ring
      · simp only [binQuadEval]; linear_combination h

theorem resExists {K : Type*} [Field K]
    (hyp : ∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0)
    (b1 m1 d1 b2 m2 d2 : K) (hr : binQuadRes b1 m1 d1 b2 m2 d2 = 0) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval b1 m1 d1 x y = 0 ∧ binQuadEval b2 m2 d2 x y = 0 := by
  obtain ⟨x, y, hxy, hq⟩ := hyp b1 m1 d1
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    have hb1 : b1 = 0 := by
      have : b1 * x ^ 2 = 0 := by simp only [binQuadEval] at hq; linear_combination hq
      simpa [hx] using this
    subst hb1
    have hr' : binQuadRes d1 m1 0 d2 m2 b2 = 0 := by
      simp only [binQuadRes] at hr ⊢; linear_combination hr
    obtain ⟨X, Y, hXY, h1, h2⟩ := resL0 hyp d1 m1 d2 m2 b2 hr'
    refine ⟨Y, X, by tauto, ?_, ?_⟩
    · simp only [binQuadEval] at h1 ⊢; linear_combination h1
    · simp only [binQuadEval] at h2 ⊢; linear_combination h2
  · set s := x * y⁻¹ with hs
    have hx : x = s * y := by rw [hs, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have e1 : b1 * s ^ 2 + m1 * s + d1 = 0 := by
      have : y ^ 2 * (b1 * s ^ 2 + m1 * s + d1) = 0 := by
        simp only [binQuadEval] at hq; rw [hx] at hq; linear_combination hq
      simpa [hy2] using this
    have hd1 : d1 = -(b1 * s ^ 2 + m1 * s) := by linear_combination e1
    have hr' : binQuadRes b1 (2 * b1 * s + m1) 0 b2 (2 * b2 * s + m2)
        (b2 * s ^ 2 + m2 * s + d2) = 0 := by
      simp only [binQuadRes] at hr ⊢; rw [hd1] at hr; linear_combination hr
    obtain ⟨X, Y, hXY, h1, h2⟩ := resL0 hyp _ _ _ _ _ hr'
    refine ⟨X + s * Y, Y, ?_, ?_, ?_⟩
    · by_cases hY : Y = 0
      · subst hY; left; simpa using hXY.resolve_right (by simp)
      · exact Or.inr hY
    · simp only [binQuadEval] at h1 ⊢; rw [hd1]; linear_combination h1
    · simp only [binQuadEval] at h2 ⊢; linear_combination h2

theorem part3 : ∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ M : Sym3 (Jet2 K),
      M.a00.c0 ≠ 0 → M.a01 = jet2Zero → M.a02 = jet2Zero →
      M.a11.c0 = 0 → M.a12.c0 = 0 → M.a22.c0 = 0 →
      let Δ := sym3DetJet2 M
      Δ.c0 = 0 ∧ Δ.cu = 0 ∧ Δ.cv = 0 ∧
      Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
        M.a00.c0 ^ 2 *
          binQuadRes M.a11.cu (2 * M.a12.cu) M.a22.cu M.a11.cv (2 * M.a12.cv) M.a22.cv ∧
      (jet2IsODP Δ →
        ∀ x1 x2 : K,
          binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
          binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
          x1 = 0 ∧ x2 = 0) ∧
      ((∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0) →
        (jet2IsODP Δ ↔
          ∀ x1 x2 : K,
            binQuadEval M.a11.cu (2 * M.a12.cu) M.a22.cu x1 x2 = 0 →
            binQuadEval M.a11.cv (2 * M.a12.cv) M.a22.cv x1 x2 = 0 →
            x1 = 0 ∧ x2 = 0)) := by
  intro K _ _ M h00 h01 h02 h11 h12 h22
  obtain ⟨a00, a01, a02, a11, a12, a22⟩ := M
  simp only at h00 h01 h02 h11 h12 h22
  subst h01 h02
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := a00
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := a11
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := a12
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := a22
  simp only at h00 h11 h12 h22
  subst h11 h12 h22
  intro Δ
  have hc0 : Δ.c0 = 0 := by
    simp only [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero]; ring
  have hcu : Δ.cu = 0 := by
    simp only [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero]; ring
  have hcv : Δ.cv = 0 := by
    simp only [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero]; ring
  have hdisc : Δ.cuv ^ 2 - 4 * Δ.cuu * Δ.cvv =
      p0 ^ 2 * binQuadRes q1 (2 * r1) u1 q2 (2 * r2) u2 := by
    simp only [Δ, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero, binQuadRes]; ring
  simp only
  have hp2 : p0 ^ 2 ≠ 0 := pow_ne_zero 2 h00
  have fwd : jet2IsODP Δ → ∀ x1 x2 : K,
      binQuadEval q1 (2 * r1) u1 x1 x2 = 0 → binQuadEval q2 (2 * r2) u2 x1 x2 = 0 →
      x1 = 0 ∧ x2 = 0 := by
    intro hO x1 x2 e1 e2
    by_contra hne
    have hxy : x1 ≠ 0 ∨ x2 ≠ 0 := by tauto
    have := resZero _ _ _ _ _ _ _ _ hxy e1 e2
    apply hO.2.2.2
    rw [hdisc, this, mul_zero]
  refine ⟨hc0, hcu, hcv, hdisc, fwd, fun hyp => ⟨fwd, ?_⟩⟩
  intro hno
  refine ⟨hc0, hcu, hcv, ?_⟩
  rw [hdisc]
  apply mul_ne_zero hp2
  intro hr
  obtain ⟨x, y, hxy, e1, e2⟩ := resExists hyp _ _ _ _ _ _ hr
  have := hno x y e1 e2
  tauto

theorem part4 : ((∀ {R : Type*} [CommRing R] (t s x0 x1 x2 : R),
        t * s = 1 → arithConicEq t x0 x1 x2 = arithConicEq s x0 (t * x1) x2) ∧
     (∀ t : ℚ, t ≠ 0 → sym3Det (arithConicMat t) ≠ 0) ∧
     (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ x y t : K,
        arithConicEq t x y 1 = 0 → (2 * x ≠ 0 ∨ 2 * t * y ≠ 0 ∨ y ^ 2 ≠ 0)) ∧
     (∀ {K : Type*} [Field K], (2 : K) = 0 → ∀ x y t : K,
        arithConicEq t x y 1 = 0 → (y ^ 2 ≠ 0 ∨ (y = 0 ∧ x = 1))) ∧
     (∀ u y t : ℤ, arithConicEq t (1 + u) y 1 = 2 + 2 * u + u ^ 2 + t * y ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ t s x0 x1 x2 h
    simp only [arithConicEq]
    linear_combination (-(t * x1 ^ 2)) * h
  · intro t ht
    simp only [sym3Det, arithConicMat]
    simpa using ht
  · intro K _ h2 x y t h
    by_contra hc
    push Not at hc
    obtain ⟨a, -, c⟩ := hc
    have hx : x = 0 := by simpa [h2] using a
    have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp c
    subst hx hy
    simp [arithConicEq] at h
  · intro K _ h2 x y t h
    by_cases hy : y = 0
    · subst hy
      right
      refine ⟨rfl, ?_⟩
      have : (x - 1) ^ 2 = 0 := by
        simp only [arithConicEq] at h
        linear_combination h - x * h2
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linear_combination this
    · left; exact pow_ne_zero 2 hy
  · intro u y t
    simp only [arithConicEq]; ring

theorem part5 : ∀ {K : Type*} [Field K], (2 : K) = 0 → ∀ t r : K, r ^ 2 = t →
      (∀ x0 x1 x2 : K, arithConicEq t x0 x1 x2 = (x0 + r * x1 + x2) ^ 2) ∧
      4 * sym3Det (arithConicMat t) = 0 := by
  intro K _ h2 t r hr
  refine ⟨?_, ?_⟩
  · intro x0 x1 x2
    simp only [arithConicEq]
    linear_combination (-(x0 * r * x1 + x0 * x2 + r * x1 * x2)) * h2 - x1 ^ 2 * hr
  · simp only [sym3Det, arithConicMat]
    linear_combination (2 * t) * h2

end OMA.X938

theorem OMA.solution : type_of% @OMA.S_mo_93859.main :=
  ⟨OMA.X938.part1, OMA.X938.part2, OMA.X938.part3, OMA.X938.part4, OMA.X938.part5⟩
