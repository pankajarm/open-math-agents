import OMAStatements.S_mo_257607
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_257607_Proof

open OMA.S_mo_257607

private lemma part1 (F : Type) [Field F] (a b c ξ₁ ξ₂ : F) :
    cayleyQuad a b c (1, 0, octZero) = 0 ∧
    cayleyQuad a b c (ξ₁, ξ₂, octZero) = ξ₁ * ξ₂ := by
  simp [cayleyQuad, octNorm, quatNorm, quadNorm, octZero]

private lemma part2 (F : Type) [Field F] (a b c : F) (x y : Oct F) :
    octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y ∧
    octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
  rcases x with ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩
  rcases y with ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩
  constructor
  · simp only [octNorm, octMul, quatNorm, quatMul, quatConj, quatAdd, quatSmul,
      quadNorm, quadMul, quadConj, quadAdd, quadSmul, quadNeg]
    ring
  · simp only [octNorm, octMul, octConj, octSmul, quatNorm, quatMul, quatConj, quatAdd,
      quatSmul, quatNeg, quadNorm, quadMul, quadConj, quadAdd, quadSmul, quadNeg]
    congr 1 <;> congr 1 <;> congr 1 <;> ring

private lemma octMul_zero_left {F : Type} [Field F] (a b c : F) (y : Oct F) :
    octMul a b c octZero y = octZero := by
  rcases y with ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩
  simp [octMul, octZero, quatMul, quatConj, quatAdd, quatSmul,
    quadMul, quadConj, quadAdd, quadSmul, quadNeg]

private lemma part3 (F : Type) [Field F] (a b c : F) (u : Oct F)
    (hu : u ≠ octZero) (hnu : octNorm a b c u = 0) :
    (∀ x : Oct F, octNorm a b c (octMul a b c u x) = 0) ∧
    (∀ z : Oct F, octMul a b c u z = octZero → octNorm a b c z = 0) := by
  constructor
  · intro x
    rw [(part2 F a b c x u |> fun _ => (part2 F a b c u x).1), hnu, zero_mul]
  · intro z huz
    have h1 : octSmul (octNorm a b c z) u = octZero := by
      rw [← (part2 F a b c z u).2, huz, octMul_zero_left]
    by_contra hnz
    apply hu
    rcases u with ⟨⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩, ⟨⟨u5, u6⟩, ⟨u7, u8⟩⟩⟩
    simp only [octSmul, octZero, quatSmul, quadSmul, Oct.mk.injEq, Quat.mk.injEq,
      Quad.mk.injEq] at h1 ⊢
    rcases h1 with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
    exact ⟨⟨⟨(mul_eq_zero.mp h1).resolve_left hnz, (mul_eq_zero.mp h2).resolve_left hnz⟩,
            ⟨(mul_eq_zero.mp h3).resolve_left hnz, (mul_eq_zero.mp h4).resolve_left hnz⟩⟩,
           ⟨⟨(mul_eq_zero.mp h5).resolve_left hnz, (mul_eq_zero.mp h6).resolve_left hnz⟩,
            ⟨(mul_eq_zero.mp h7).resolve_left hnz, (mul_eq_zero.mp h8).resolve_left hnz⟩⟩⟩

private lemma octNorm_neg1_eq_zero (u : Oct ℚ) (h : octNorm (-1) (-1) (-1) u = 0) :
    u = octZero := by
  rcases u with ⟨⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩, ⟨⟨u5, u6⟩, ⟨u7, u8⟩⟩⟩
  simp only [octNorm, quatNorm, quadNorm] at h
  simp only [octZero, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
  have hsq : ∀ x : ℚ, 0 ≤ x * x := fun x => mul_self_nonneg x
  have h1 : u1 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h2 : u2 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h3 : u3 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h4 : u4 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h5 : u5 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h6 : u6 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h7 : u7 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  have h8 : u8 = 0 := by nlinarith [hsq u1, hsq u2, hsq u3, hsq u4, hsq u5, hsq u6, hsq u7, hsq u8]
  exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩

private lemma cayleyQuad_lincomb {F : Type} [Field F] (a b c s t : F)
    (v w : F × F × Oct F) :
    cayleyQuad a b c (vecAdd (vecSmul s v) (vecSmul t w)) =
      s * s * cayleyQuad a b c v + s * t * cayleyPolar a b c v w + t * t * cayleyQuad a b c w := by
  rcases v with ⟨v1, v2, ⟨⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩, ⟨⟨u5, u6⟩, ⟨u7, u8⟩⟩⟩⟩
  rcases w with ⟨w1, w2, ⟨⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩, ⟨⟨z5, z6⟩, ⟨z7, z8⟩⟩⟩⟩
  simp only [cayleyQuad, cayleyPolar, vecAdd, vecSmul, octAdd, octSmul, octNorm,
    quatAdd, quatSmul, quatNorm, quadAdd, quadSmul, quadNorm]
  ring

private lemma part4 (v w : ℚ × ℚ × Oct ℚ)
    (hv : cayleyQuad (-1) (-1) (-1) v = 0)
    (hw : cayleyQuad (-1) (-1) (-1) w = 0)
    (hvw : cayleyPolar (-1) (-1) (-1) v w = 0) :
    ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero) := by
  rcases v with ⟨v1, v2, u⟩
  rcases w with ⟨w1, w2, z⟩
  by_cases hv1 : v1 = 0
  · subst hv1
    have hu : u = octZero := by
      apply octNorm_neg1_eq_zero
      simp only [cayleyQuad, zero_mul, zero_sub, neg_eq_zero] at hv
      exact hv
    subst hu
    by_cases hw1 : w1 = 0
    · subst hw1
      have hz : z = octZero := by
        apply octNorm_neg1_eq_zero
        simp only [cayleyQuad, zero_mul, zero_sub, neg_eq_zero] at hw
        exact hw
      subst hz
      by_cases hv2 : v2 = 0
      · subst hv2
        refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        simp [vecAdd, vecSmul, octAdd, octSmul, octZero, quatAdd, quatSmul, quadAdd, quadSmul]
      · refine ⟨w2, -v2, Or.inr (neg_ne_zero.mpr hv2), ?_⟩
        simp [vecAdd, vecSmul, octAdd, octSmul, octZero, quatAdd, quatSmul, quadAdd, quadSmul]
        ring
    · have hv2 : v2 = 0 := by
        simp only [cayleyPolar, cayleyQuad, vecAdd, octAdd, octNorm, octZero,
          quatAdd, quatNorm, quadAdd, quadNorm] at hvw
        have : v2 * w1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hw1
      subst hv2
      refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      simp [vecAdd, vecSmul, octAdd, octSmul, octZero, quatAdd, quatSmul, quadAdd, quadSmul]
  · by_cases hw1 : w1 = 0
    · subst hw1
      have hz : z = octZero := by
        apply octNorm_neg1_eq_zero
        simp only [cayleyQuad, zero_mul, zero_sub, neg_eq_zero] at hw
        exact hw
      subst hz
      have hw2 : w2 = 0 := by
        simp only [cayleyPolar, cayleyQuad, vecAdd, octAdd, octNorm, octZero,
          quatAdd, quatNorm, quadAdd, quadNorm] at hvw
        have : v1 * w2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hv1
      subst hw2
      refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      simp [vecAdd, vecSmul, octAdd, octSmul, octZero, quatAdd, quatSmul, quadAdd, quadSmul]
    · refine ⟨w1, -v1, Or.inl hw1, ?_⟩
      have hq : cayleyQuad (-1) (-1) (-1) (vecAdd (vecSmul w1 (v1, v2, u)) (vecSmul (-v1) (w1, w2, z))) = 0 := by
        rw [cayleyQuad_lincomb, hv, hw, hvw]; ring
      have hfst : (vecAdd (vecSmul w1 (v1, v2, u)) (vecSmul (-v1) (w1, w2, z))).1 = 0 := by
        simp only [vecAdd, vecSmul]; ring
      have hoct : octAdd (octSmul w1 u) (octSmul (-v1) z) = octZero := by
        apply octNorm_neg1_eq_zero
        have hq' := hq
        simp only [cayleyQuad, hfst, zero_mul, zero_sub, neg_eq_zero] at hq'
        exact hq'
      have hnorm_eq : w1 * w1 * octNorm (-1) (-1) (-1) u = v1 * v1 * octNorm (-1) (-1) (-1) z := by
        rcases u with ⟨⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩, ⟨⟨u5, u6⟩, ⟨u7, u8⟩⟩⟩
        rcases z with ⟨⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩, ⟨⟨z5, z6⟩, ⟨z7, z8⟩⟩⟩
        simp only [octAdd, octSmul, octZero, quatAdd, quatSmul, quadAdd, quadSmul,
          Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq] at hoct
        rcases hoct with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
        simp only [octNorm, quatNorm, quadNorm]
        have e1 : w1 * u1 = v1 * z1 := by linarith
        have e2 : w1 * u2 = v1 * z2 := by linarith
        have e3 : w1 * u3 = v1 * z3 := by linarith
        have e4 : w1 * u4 = v1 * z4 := by linarith
        have e5 : w1 * u5 = v1 * z5 := by linarith
        have e6 : w1 * u6 = v1 * z6 := by linarith
        have e7 : w1 * u7 = v1 * z7 := by linarith
        have e8 : w1 * u8 = v1 * z8 := by linarith
        calc w1 * w1 * (u1 * u1 - -1 * (u2 * u2) - -1 * (u3 * u3 - -1 * (u4 * u4)) -
                -1 * (u5 * u5 - -1 * (u6 * u6) - -1 * (u7 * u7 - -1 * (u8 * u8))))
            = (w1 * u1) ^ 2 + (w1 * u2) ^ 2 + (w1 * u3) ^ 2 + (w1 * u4) ^ 2 +
              (w1 * u5) ^ 2 + (w1 * u6) ^ 2 + (w1 * u7) ^ 2 + (w1 * u8) ^ 2 := by ring
          _ = (v1 * z1) ^ 2 + (v1 * z2) ^ 2 + (v1 * z3) ^ 2 + (v1 * z4) ^ 2 +
              (v1 * z5) ^ 2 + (v1 * z6) ^ 2 + (v1 * z7) ^ 2 + (v1 * z8) ^ 2 := by
              rw [e1, e2, e3, e4, e5, e6, e7, e8]
          _ = v1 * v1 * (z1 * z1 - -1 * (z2 * z2) - -1 * (z3 * z3 - -1 * (z4 * z4)) -
                -1 * (z5 * z5 - -1 * (z6 * z6) - -1 * (z7 * z7 - -1 * (z8 * z8)))) := by ring
      have hv_eq : octNorm (-1) (-1) (-1) u = v1 * v2 := by
        simp only [cayleyQuad] at hv; linarith
      have hw_eq : octNorm (-1) (-1) (-1) z = w1 * w2 := by
        simp only [cayleyQuad] at hw; linarith
      rw [hv_eq, hw_eq] at hnorm_eq
      have hsnd : w1 * v2 + -v1 * w2 = 0 := by
        have hfac : v1 * w1 * (w1 * v2 + -v1 * w2) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hv1 hw1)
      simp only [vecAdd, vecSmul, Prod.mk.injEq]
      exact ⟨by ring, hsnd, hoct⟩

private def splitBasis {F : Type} [Field F] : Fin 5 → F × F × Oct F
  | ⟨0, _⟩ => (1, 0, octZero)
  | ⟨1, _⟩ => (0, 0, ⟨⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩)
  | ⟨2, _⟩ => (0, 0, ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩⟩⟩)
  | ⟨3, _⟩ => (0, 0, ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩⟩⟩)
  | ⟨4, _⟩ => (0, 0, ⟨⟨⟨0, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩⟩⟩)

private lemma part5 (F : Type) [Field F] (a b : F) :
    ∃ e : Fin 5 → F × F × Oct F,
      (∀ i : Fin 5, cayleyQuad a b 1 (e i) = 0) ∧
      (∀ i j : Fin 5, cayleyPolar a b 1 (e i) (e j) = 0) ∧
      (∀ s : Fin 5 → F,
        vecAdd (vecSmul (s 0) (e 0))
          (vecAdd (vecSmul (s 1) (e 1))
            (vecAdd (vecSmul (s 2) (e 2))
              (vecAdd (vecSmul (s 3) (e 3)) (vecSmul (s 4) (e 4))))) = (0, 0, octZero) →
        ∀ i : Fin 5, s i = 0) := by
  have hprop : ∀ i : Fin 5, (splitBasis (F := F) i).2.1 = 0 ∧
      (splitBasis (F := F) i).2.2.fst = (splitBasis (F := F) i).2.2.snd := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl⟩
    | 4 => exact ⟨rfl, rfl⟩
  have hq0 : ∀ v : F × F × Oct F, v.2.1 = 0 → v.2.2.fst = v.2.2.snd →
      cayleyQuad a b 1 v = 0 := by
    intro v h1 h2
    simp [cayleyQuad, octNorm, h1, h2]
  refine ⟨splitBasis, ?_, ?_, ?_⟩
  · intro i
    exact hq0 _ (hprop i).1 (hprop i).2
  · intro i j
    simp only [cayleyPolar, hq0 _ (hprop i).1 (hprop i).2, hq0 _ (hprop j).1 (hprop j).2]
    have hadd1 : (vecAdd (splitBasis (F := F) i) (splitBasis j)).2.1 = 0 := by
      simp [vecAdd, (hprop i).1, (hprop j).1]
    have hadd2 : (vecAdd (splitBasis (F := F) i) (splitBasis j)).2.2.fst =
        (vecAdd (splitBasis (F := F) i) (splitBasis j)).2.2.snd := by
      simp [vecAdd, octAdd, (hprop i).2, (hprop j).2]
    rw [hq0 _ hadd1 hadd2]; ring
  · intro s hs ⟨i, hi⟩
    simp only [splitBasis, vecAdd, vecSmul, octAdd, octSmul, octZero,
      quatAdd, quatSmul, quadAdd, quadSmul, Prod.mk.injEq, Oct.mk.injEq,
      Quat.mk.injEq, Quad.mk.injEq, mul_zero, mul_one, add_zero, zero_add] at hs
    rcases hs with ⟨h0, _, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, _⟩⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4

end OMA.S_mo_257607_Proof

theorem OMA.solution : type_of% @OMA.S_mo_257607.main :=
  ⟨OMA.S_mo_257607_Proof.part1,
   OMA.S_mo_257607_Proof.part2,
   OMA.S_mo_257607_Proof.part3,
   OMA.S_mo_257607_Proof.part4,
   OMA.S_mo_257607_Proof.part5⟩
