import OMAStatements.S_mo_435816
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace OMA_mo_435816

open OMA.S_mo_435816

-- Part 1: Quaternions and 1-instantons
private lemma qnormSq_nonneg (x : Quat) : 0 ≤ qnormSq x := by
  dsimp [qnormSq]; positivity

private lemma qnormSq_pos_of_ne_zero (x : Quat) (hx : x ≠ qzero) : 0 < qnormSq x := by
  rcases x with ⟨r, i, j, k⟩
  dsimp [qnormSq]
  by_contra h
  have hr : r = 0 := by nlinarith
  have hi : i = 0 := by nlinarith
  have hj : j = 0 := by nlinarith
  have hk : k = 0 := by nlinarith
  exact hx (by subst hr; subst hi; subst hj; subst hk; rfl)

private lemma qmul_assoc_eq (a b c : Quat) : qmul (qmul a b) c = qmul a (qmul b c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  dsimp [qmul]; congr 1 <;> ring

private lemma qmul_add_left (a b c : Quat) : qmul a (qadd b c) = qadd (qmul a b) (qmul a c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  dsimp [qmul, qadd]; congr 1 <;> ring

private lemma qmul_add_right (a b c : Quat) : qmul (qadd a b) c = qadd (qmul a c) (qmul b c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  dsimp [qmul, qadd]; congr 1 <;> ring

private lemma qadd_assoc_eq (a b c : Quat) : qadd (qadd a b) c = qadd a (qadd b c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  dsimp [qadd]; congr 1 <;> ring

private lemma qadd_comm_eq (a b : Quat) : qadd a b = qadd b a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  dsimp [qadd]; congr 1 <;> ring

private lemma qmul_one_left (a : Quat) : qmul qone a = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp [qmul, qone]; congr 1 <;> ring

private lemma qmul_zero_left (a : Quat) : qmul qzero a = qzero := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp [qmul, qzero]; congr 1 <;> ring

private lemma qmul_zero_right (a : Quat) : qmul a qzero = qzero := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp [qmul, qzero]; congr 1 <;> ring

private lemma qadd_zero_left (a : Quat) : qadd qzero a = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp [qadd, qzero]; congr 1 <;> ring

private lemma qadd_zero_right (a : Quat) : qadd a qzero = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  dsimp [qadd, qzero]; congr 1 <;> ring

private lemma part1a : IsADHM1 stdInstanton1 := by
  constructor
  · intro x1 x2
    rcases x1 with ⟨a0, a1, a2, a3⟩
    rcases x2 with ⟨b0, b1, b2, b3⟩
    dsimp [qIsReal, gram1, stdInstanton1, qadd, qmul, qconj, qzero, qone]
    refine ⟨by ring, by ring, by ring⟩
  · intro x1 x2 hx
    have hre : (gram1 stdInstanton1 x1 x2).re = qnormSq x2 + qnormSq x1 := by
      rcases x1 with ⟨a0, a1, a2, a3⟩
      rcases x2 with ⟨b0, b1, b2, b3⟩
      dsimp [gram1, stdInstanton1, qadd, qmul, qconj, qzero, qone, qnormSq]
      ring
    rw [hre]
    rcases hx with hx1 | hx2
    · linarith [qnormSq_pos_of_ne_zero x1 hx1, qnormSq_nonneg x2]
    · linarith [qnormSq_pos_of_ne_zero x2 hx2, qnormSq_nonneg x1]

private lemma gram1_confAct1 (g : Mat2H) (D : ADHM1) (x1 x2 : Quat) :
    gram1 (confAct1 g D) x1 x2 =
    gram1 D (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)) (qadd (qmul g.2.1 x1) (qmul g.2.2 x2)) := by
  dsimp only [gram1, confAct1]
  have hv0 : qadd (qmul (qadd (qmul D.1.1 g.1.1) (qmul D.2.1 g.2.1)) x1)
                  (qmul (qadd (qmul D.1.1 g.1.2) (qmul D.2.1 g.2.2)) x2) =
             qadd (qmul D.1.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                  (qmul D.2.1 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) := by
    simp only [qmul_add_left, qmul_add_right, qmul_assoc_eq]
    rw [qadd_assoc_eq, qadd_assoc_eq]
    congr 1
    rw [← qadd_assoc_eq, qadd_comm_eq (qmul D.2.1 (qmul g.2.1 x1)), qadd_assoc_eq]
  have hv1 : qadd (qmul (qadd (qmul D.1.2 g.1.1) (qmul D.2.2 g.2.1)) x1)
                  (qmul (qadd (qmul D.1.2 g.1.2) (qmul D.2.2 g.2.2)) x2) =
             qadd (qmul D.1.2 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                  (qmul D.2.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) := by
    simp only [qmul_add_left, qmul_add_right, qmul_assoc_eq]
    rw [qadd_assoc_eq, qadd_assoc_eq]
    congr 1
    rw [← qadd_assoc_eq, qadd_comm_eq (qmul D.2.2 (qmul g.2.1 x1)), qadd_assoc_eq]
  rw [hv0, hv1]

private lemma part1b (g : Mat2H) (D : ADHM1) (hg : IsInv2H g) (hD : IsADHM1 D) :
    IsADHM1 (confAct1 g D) := by
  constructor
  · intro x1 x2
    rw [gram1_confAct1]
    exact hD.1 _ _
  · intro x1 x2 hx
    rw [gram1_confAct1]
    apply hD.2
    by_contra hy
    push_neg at hy
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨ginv, _, hginv⟩ := hg
    have h11 : qadd (qmul ginv.1.1 g.1.1) (qmul ginv.1.2 g.2.1) = qone :=
      congrArg (fun m => m.1.1) hginv
    have h12 : qadd (qmul ginv.1.1 g.1.2) (qmul ginv.1.2 g.2.2) = qzero :=
      congrArg (fun m => m.1.2) hginv
    have h21 : qadd (qmul ginv.2.1 g.1.1) (qmul ginv.2.2 g.2.1) = qzero :=
      congrArg (fun m => m.2.1) hginv
    have h22 : qadd (qmul ginv.2.1 g.1.2) (qmul ginv.2.2 g.2.2) = qone :=
      congrArg (fun m => m.2.2) hginv
    have hx1 : x1 = qzero := by
      have h0 : qadd (qmul ginv.1.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                     (qmul ginv.1.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) = qzero := by
        rw [hy1, hy2, qmul_zero_right, qmul_zero_right, qadd_zero_left]
      have hl : qadd (qmul ginv.1.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                     (qmul ginv.1.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) = x1 := by
        calc qadd (qmul ginv.1.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                  (qmul ginv.1.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2)))
            = qadd (qmul (qadd (qmul ginv.1.1 g.1.1) (qmul ginv.1.2 g.2.1)) x1)
                   (qmul (qadd (qmul ginv.1.1 g.1.2) (qmul ginv.1.2 g.2.2)) x2) := by
                simp only [qmul_add_left, qmul_add_right, qmul_assoc_eq]
                rw [qadd_assoc_eq, qadd_assoc_eq]
                congr 1
                rw [← qadd_assoc_eq, qadd_comm_eq (qmul ginv.1.1 (qmul g.1.2 x2)), qadd_assoc_eq]
          _ = x1 := by rw [h11, h12, qmul_one_left, qmul_zero_left, qadd_zero_right]
      rw [← hl, h0]
    have hx2 : x2 = qzero := by
      have h0 : qadd (qmul ginv.2.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                     (qmul ginv.2.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) = qzero := by
        rw [hy1, hy2, qmul_zero_right, qmul_zero_right, qadd_zero_left]
      have hl : qadd (qmul ginv.2.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                     (qmul ginv.2.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2))) = x2 := by
        calc qadd (qmul ginv.2.1 (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)))
                  (qmul ginv.2.2 (qadd (qmul g.2.1 x1) (qmul g.2.2 x2)))
            = qadd (qmul (qadd (qmul ginv.2.1 g.1.1) (qmul ginv.2.2 g.2.1)) x1)
                   (qmul (qadd (qmul ginv.2.1 g.1.2) (qmul ginv.2.2 g.2.2)) x2) := by
                simp only [qmul_add_left, qmul_add_right, qmul_assoc_eq]
                rw [qadd_assoc_eq, qadd_assoc_eq]
                congr 1
                rw [← qadd_assoc_eq, qadd_comm_eq (qmul ginv.2.1 (qmul g.1.2 x2)), qadd_assoc_eq]
          _ = x2 := by rw [h21, h22, qmul_zero_left, qmul_one_left, qadd_zero_left]
      rw [← hl, h0]
    rcases hx with h | h
    · exact h hx1
    · exact h hx2

private lemma part1c (lam : Rat) (b : Quat) (hlam : 0 < lam) :
    ∃ g : Mat2H, IsInv2H g ∧ confAct1 g stdInstanton1 = affineInstanton1 lam b := by
  let g : Mat2H := ((qone, qneg b), (qzero, ⟨lam, 0, 0, 0⟩))
  let ginv : Mat2H := ((qone, qsmul lam⁻¹ b), (qzero, ⟨lam⁻¹, 0, 0, 0⟩))
  have hne : lam ≠ 0 := ne_of_gt hlam
  refine ⟨g, ⟨ginv, ?_, ?_⟩, ?_⟩
  · rcases b with ⟨b0, b1, b2, b3⟩
    dsimp [g, ginv, mat2H_mul, mat2H_id, qadd, qmul, qneg, qsmul, qone, qzero]
    simp only [Prod.mk.injEq, Quat.mk.injEq]
    refine ⟨⟨⟨by ring, by ring, by ring, by ring⟩,
             ⟨by field_simp [hne]; ring, by field_simp [hne]; ring, by field_simp [hne]; ring, by field_simp [hne]; ring⟩⟩,
            ⟨⟨by ring, by ring, by ring, by ring⟩,
             ⟨by field_simp [hne]; ring, by ring, by ring, by ring⟩⟩⟩
  · rcases b with ⟨b0, b1, b2, b3⟩
    dsimp [g, ginv, mat2H_mul, mat2H_id, qadd, qmul, qneg, qsmul, qone, qzero]
    simp only [Prod.mk.injEq, Quat.mk.injEq]
    refine ⟨⟨⟨by ring, by ring, by ring, by ring⟩,
             ⟨by field_simp [hne]; ring, by field_simp [hne]; ring, by field_simp [hne]; ring, by field_simp [hne]; ring⟩⟩,
            ⟨⟨by ring, by ring, by ring, by ring⟩,
             ⟨by field_simp [hne]; ring, by ring, by ring, by ring⟩⟩⟩
  · rcases b with ⟨b0, b1, b2, b3⟩
    dsimp [g, confAct1, stdInstanton1, affineInstanton1, qadd, qmul, qneg, qone, qzero]
    simp only [Prod.mk.injEq, Quat.mk.injEq]
    refine ⟨⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩,
            ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩⟩

-- Part 2: Standard 2-instanton family
private lemma gram2_std_re (rho : Rat) (x1 x2 : Quat) (r c : Fin 2) :
    (gram2 (stdInstanton2 rho) x1 x2 r c).re = phiStd2 rho (nullConeMap x1 x2) r c := by
  rcases x1 with ⟨a0, a1, a2, a3⟩
  rcases x2 with ⟨b0, b1, b2, b3⟩
  fin_cases r <;> fin_cases c <;>
    (simp [gram2, stdInstanton2, phiStd2, nullConeMap, qadd, qmul, qconj, qneg, qsmul, qzero, qone, qI, qnormSq]; ring)

private lemma minkQ_nullCone (x1 x2 : Quat) : minkQ (nullConeMap x1 x2) = 0 := by
  rcases x1 with ⟨a0, a1, a2, a3⟩
  rcases x2 with ⟨b0, b1, b2, b3⟩
  dsimp [minkQ, nullConeMap, qnormSq, qmul, qconj]
  ring

private lemma part2 (rho : Rat) (hrho : rho ≠ 0) :
    IsADHM2 (stdInstanton2 rho) ∧
    (∀ x1 x2 : Quat, ∀ r c : Fin 2,
      (gram2 (stdInstanton2 rho) x1 x2 r c).re = phiStd2 rho (nullConeMap x1 x2) r c) ∧
    (∀ a b c : Rat,
      let h : Herm2 := ⟨-((1 + rho ^ 2 / 2) ^ 2) * a, a, 0, 0, b, c⟩
      (∀ r c' : Fin 2, phiStd2 rho h r c' = 0) ∧
      ((a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → minkQ h < 0)) ∧
    (∀ v w0 w1 : Rat,
      let c0 := (1 + rho ^ 2 / 2) ^ 2
      let t := (1 + rho ^ 2 / 2) * v
      let h : Herm2 := ⟨c0 * v, v, w0, w1, 0, 0⟩
      minkQ h = t ^ 2 - w0 ^ 2 - w1 ^ 2 ∧
      phiStd2 rho h 0 0 * phiStd2 rho h 1 1 - (phiStd2 rho h 0 1) ^ 2 =
        (2 + rho ^ 2) ^ 2 * t ^ 2 - 4 * w0 ^ 2 - rho ^ 4 * w1 ^ 2) ∧
    (let mu0 := (2 + rho ^ 2) ^ 2
     let mu1 : Rat := 4
     let mu2 := rho ^ 4
     (mu0 + mu1 + mu2) ^ 2 = 4 * (mu0 * mu1 + mu1 * mu2 + mu2 * mu0)) := by
  refine ⟨?_, gram2_std_re rho, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x1 x2 r c
      rcases x1 with ⟨a0, a1, a2, a3⟩
      rcases x2 with ⟨b0, b1, b2, b3⟩
      fin_cases r <;> fin_cases c <;>
        (simp [qIsReal, gram2, stdInstanton2, qadd, qmul, qconj, qneg, qsmul, qzero, qone, qI];
         refine ⟨by ring, by ring, by ring⟩)
    · intro x1 x2
      rw [gram2_std_re, gram2_std_re]
      simp [phiStd2]
    · intro x1 x2 hx
      rw [gram2_std_re, gram2_std_re, gram2_std_re]
      set h := nullConeMap x1 x2
      have hmink : h.u * h.v = h.w0 ^ 2 + h.w1 ^ 2 + h.w2 ^ 2 + h.w3 ^ 2 := by
        have := minkQ_nullCone x1 x2; dsimp [minkQ] at this; linarith
      have hu : 0 ≤ h.u := qnormSq_nonneg x1
      have hv : 0 ≤ h.v := qnormSq_nonneg x2
      have huv_pos : 0 < h.u ∨ 0 < h.v := by
        rcases hx with hx1 | hx2
        · left; exact qnormSq_pos_of_ne_zero x1 hx1
        · right; exact qnormSq_pos_of_ne_zero x2 hx2
      have hrho2 : 0 < rho ^ 2 := sq_pos_of_ne_zero hrho
      have hc0 : 1 < (1 + rho ^ 2 / 2) ^ 2 := by nlinarith
      simp only [phiStd2, Fin.val_zero, Fin.val_one]
      constructor
      · have hw0 : h.w0 ^ 2 ≤ h.u * h.v := by nlinarith [sq_nonneg h.w1, sq_nonneg h.w2, sq_nonneg h.w3]
        have hsum : 0 ≤ h.u + h.v + 2 * h.w0 := by
          by_contra hlt
          push_neg at hlt
          have : (h.u + h.v) ^ 2 < (2 * h.w0) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (h.u - h.v)]
        rcases huv_pos with hu_pos | hv_pos
        · by_cases hv0 : h.v = 0
          · have : h.w0 = 0 := by nlinarith
            nlinarith
          · have hv_pos : 0 < h.v := lt_of_le_of_ne hv (Ne.symm hv0)
            nlinarith
        · nlinarith
      · have hdet_eq : (h.u + (1 + rho ^ 2 / 2) ^ 2 * h.v + 2 * h.w0) *
            (h.u + (1 + rho ^ 2 / 2) ^ 2 * h.v - 2 * h.w0) - (-(rho ^ 2) * h.w1) ^ 2 =
            (h.u - (1 + rho ^ 2 / 2) ^ 2 * h.v) ^ 2 +
            4 * (h.u * h.v - h.w0 ^ 2) +
            rho ^ 4 * (h.u * h.v - h.w1 ^ 2) +
            4 * rho ^ 2 * (h.u * h.v) := by ring
        rw [hdet_eq]
        have h1 : 0 ≤ h.u * h.v - h.w0 ^ 2 := by nlinarith [sq_nonneg h.w1, sq_nonneg h.w2, sq_nonneg h.w3]
        have h2 : 0 ≤ h.u * h.v - h.w1 ^ 2 := by nlinarith [sq_nonneg h.w0, sq_nonneg h.w2, sq_nonneg h.w3]
        have hrho4 : 0 < rho ^ 4 := by positivity
        have h3 : 0 ≤ rho ^ 4 * (h.u * h.v - h.w1 ^ 2) := mul_nonneg (le_of_lt hrho4) h2
        have h4 : 0 ≤ 4 * rho ^ 2 * (h.u * h.v) := by positivity
        by_cases hu0 : h.u = 0
        · rcases huv_pos with hu_pos | hv_pos
          · linarith
          · have hsq : 0 < (h.u - (1 + rho ^ 2 / 2) ^ 2 * h.v) ^ 2 := by
              rw [hu0]; have : 0 < (1 + rho ^ 2 / 2) ^ 2 * h.v := by nlinarith
              nlinarith
            linarith
        · by_cases hv0 : h.v = 0
          · have hu_pos : 0 < h.u := lt_of_le_of_ne hu (Ne.symm hu0)
            have hsq : 0 < (h.u - (1 + rho ^ 2 / 2) ^ 2 * h.v) ^ 2 := by
              rw [hv0]; nlinarith
            linarith
          · have hu_pos : 0 < h.u := lt_of_le_of_ne hu (Ne.symm hu0)
            have hv_pos : 0 < h.v := lt_of_le_of_ne hv (Ne.symm hv0)
            have h4pos : 0 < 4 * rho ^ 2 * (h.u * h.v) := by positivity
            linarith [sq_nonneg (h.u - (1 + rho ^ 2 / 2) ^ 2 * h.v)]
  · intro a b c
    constructor
    · intro r c'
      fin_cases r <;> fin_cases c' <;> simp [phiStd2]
    · intro habc
      dsimp [minkQ]
      have hpos : 0 < (1 + rho ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg rho]
      rcases habc with ha | hb | hc
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg c]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb, sq_nonneg c]
      · nlinarith [sq_nonneg a, sq_nonneg b, sq_pos_of_ne_zero hc]
  · intro v w0 w1
    constructor
    · dsimp [minkQ]; ring
    · simp [phiStd2]; ring
  · ring

-- Part 3: Full O(2, 1) × ℚˣ conformal and gauge invariance of I(M)
private def mat3Id : Mat3 :=
  fun i j => if i = j then 1 else 0

private def mat3Adj (A : Mat3) : Mat3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => A 1 1 * A 2 2 - A 1 2 * A 2 1
    | 0, 1 => -(A 0 1 * A 2 2 - A 0 2 * A 2 1)
    | 0, 2 => A 0 1 * A 1 2 - A 0 2 * A 1 1
    | 1, 0 => -(A 1 0 * A 2 2 - A 1 2 * A 2 0)
    | 1, 1 => A 0 0 * A 2 2 - A 0 2 * A 2 0
    | 1, 2 => -(A 0 0 * A 1 2 - A 0 2 * A 1 0)
    | 2, 0 => A 1 0 * A 2 1 - A 1 1 * A 2 0
    | 2, 1 => -(A 0 0 * A 2 1 - A 0 1 * A 2 0)
    | 2, 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0
    | _, _ => 0

private lemma mat3Mul_assoc (A B C : Mat3) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i j; dsimp [mat3Mul]; ring

private lemma mat3Mul_id_left (A : Mat3) : mat3Mul mat3Id A = A := by
  funext i j; fin_cases i <;> fin_cases j <;> (simp [mat3Mul, mat3Id])

private lemma mat3Mul_id_right (A : Mat3) : mat3Mul A mat3Id = A := by
  funext i j; fin_cases i <;> fin_cases j <;> (simp [mat3Mul, mat3Id])

private lemma mat3J_sq : mat3Mul mat3J mat3J = mat3Id := by
  funext i j; fin_cases i <;> fin_cases j <;> (simp [mat3Mul, mat3J, mat3Id])

private lemma mat3Det_mul (A B : Mat3) : mat3Det (mat3Mul A B) = mat3Det A * mat3Det B := by
  dsimp [mat3Det, mat3Mul]; ring

private lemma mat3Det_T (A : Mat3) : mat3Det (mat3T A) = mat3Det A := by
  dsimp [mat3Det, mat3T]; ring

private lemma mat3Det_smul (a : Rat) (A : Mat3) : mat3Det (mat3Smul a A) = a ^ 3 * mat3Det A := by
  dsimp [mat3Det, mat3Smul]; ring

private lemma mat3Det_J : mat3Det mat3J = 1 := by
  simp [mat3Det, mat3J]

private lemma mat3Tr_mul_comm (A B : Mat3) : mat3Tr (mat3Mul A B) = mat3Tr (mat3Mul B A) := by
  dsimp [mat3Tr, mat3Mul]; ring

private lemma mat3Tr_smul (a : Rat) (A : Mat3) : mat3Tr (mat3Smul a A) = a * mat3Tr A := by
  dsimp [mat3Tr, mat3Smul]; ring

private lemma mat3Mul_smul_right (a : Rat) (A B : Mat3) :
    mat3Mul A (mat3Smul a B) = mat3Smul a (mat3Mul A B) := by
  funext i j; dsimp [mat3Mul, mat3Smul]; ring

private lemma mat3Mul_adj_right (A : Mat3) :
    mat3Mul A (mat3Adj A) = mat3Smul (mat3Det A) mat3Id := by
  funext i j; fin_cases i <;> fin_cases j <;> (simp [mat3Mul, mat3Adj, mat3Smul, mat3Det, mat3Id]; ring)

private lemma isO21_det_sq (P : Mat3) (hP : IsO21 P) : mat3Det P ^ 2 = 1 := by
  have h := congrArg mat3Det hP
  rw [mat3Det_mul, mat3Det_T, mat3Det_mul, mat3Det_J] at h
  linarith

private lemma isO21_right (P : Mat3) (hP : IsO21 P) :
    mat3Mul P (mat3Mul mat3J (mat3T P)) = mat3J := by
  have hdet2 : mat3Det P ^ 2 = 1 := isO21_det_sq P hP
  have hdet : mat3Det P ≠ 0 := by intro h; rw [h] at hdet2; norm_num at hdet2
  let Q : Mat3 := mat3Mul mat3J (mat3T P)
  have hQP : mat3Mul (mat3Mul Q mat3J) P = mat3Id := by
    calc mat3Mul (mat3Mul Q mat3J) P
        = mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul mat3J P)) := by
            simp only [Q, mat3Mul_assoc]
      _ = mat3Mul mat3J mat3J := by rw [hP]
      _ = mat3Id := mat3J_sq
  have hQeq : mat3Mul Q mat3J = mat3Smul (mat3Det P)⁻¹ (mat3Adj P) := by
    have h1 : mat3Mul (mat3Mul (mat3Mul Q mat3J) P) (mat3Adj P) = mat3Adj P := by
      rw [hQP, mat3Mul_id_left]
    rw [mat3Mul_assoc, mat3Mul_adj_right, mat3Mul_smul_right, mat3Mul_id_right] at h1
    funext i j
    have hij := congrFun (congrFun h1 i) j
    dsimp [mat3Smul] at hij ⊢
    field_simp [hdet]
    linarith
  have hPQ : mat3Mul P (mat3Mul Q mat3J) = mat3Id := by
    rw [hQeq, mat3Mul_smul_right, mat3Mul_adj_right]
    funext i j
    dsimp [mat3Smul, mat3Id]
    split_ifs <;> field_simp [hdet]
  calc mat3Mul P (mat3Mul mat3J (mat3T P))
      = mat3Mul (mat3Mul P Q) mat3Id := (mat3Mul_id_right _).symm
    _ = mat3Mul (mat3Mul P Q) (mat3Mul mat3J mat3J) := by rw [mat3J_sq]
    _ = mat3Mul (mat3Mul P (mat3Mul Q mat3J)) mat3J := by simp only [mat3Mul_assoc]
    _ = mat3Mul mat3Id mat3J := by rw [hPQ]
    _ = mat3J := mat3Mul_id_left mat3J

private lemma part3 (M P : Mat3) (alpha : Rat) (hP : IsO21 P) (halpha : alpha ≠ 0) :
    confInv (mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul M P))) = confInv M := by
  dsimp only [confInv]
  rw [mat3Mul_smul_right, mat3Det_smul, mat3Tr_smul]
  have hdet : mat3Det (mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P))) = mat3Det (mat3Mul mat3J M) := by
    rw [mat3Det_mul, mat3Det_mul, mat3Det_T, mat3Det_mul, mat3Det_mul]
    have h := isO21_det_sq P hP
    calc mat3Det mat3J * (mat3Det P * (mat3Det M * mat3Det P))
        = mat3Det mat3J * mat3Det M * mat3Det P ^ 2 := by ring
      _ = mat3Det mat3J * mat3Det M := by rw [h]; ring
  have htr : mat3Tr (mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P))) = mat3Tr (mat3Mul mat3J M) := by
    calc mat3Tr (mat3Mul mat3J (mat3Mul (mat3T P) (mat3Mul M P)))
        = mat3Tr (mat3Mul (mat3Mul mat3J (mat3Mul (mat3T P) M)) P) := by simp only [mat3Mul_assoc]
      _ = mat3Tr (mat3Mul P (mat3Mul mat3J (mat3Mul (mat3T P) M))) := mat3Tr_mul_comm _ _
      _ = mat3Tr (mat3Mul (mat3Mul P (mat3Mul mat3J (mat3T P))) M) := by simp only [mat3Mul_assoc]
      _ = mat3Tr (mat3Mul mat3J M) := by rw [isO21_right P hP]
  rw [hdet, htr]
  by_cases ht : mat3Tr (mat3Mul mat3J M) = 0
  · simp [ht]
  · have hpow : alpha ^ 3 ≠ 0 := pow_ne_zero 3 halpha
    rw [mul_pow]
    field_simp [hpow, ht]

-- Part 4: Closed form, sharp maximum 1/54, duality, and strict monotonicity
private lemma confInv_stdDetMat (rho : Rat) :
    confInv (stdDetMat rho) = rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) := by
  have hden : 2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3 ≠ 0 := by
    have : 0 < rho ^ 4 + 2 * rho ^ 2 + 4 := by positivity
    positivity
  have h1 : mat3Det (mat3Mul mat3J (stdDetMat rho)) = 4 * (rho ^ 4 * (rho ^ 2 + 2) ^ 2) := by
    simp [mat3Det, mat3Mul, mat3J, stdDetMat]
    ring
  have h2 : mat3Tr (mat3Mul mat3J (stdDetMat rho)) = 2 * (rho ^ 4 + 2 * rho ^ 2 + 4) := by
    simp [mat3Tr, mat3Mul, mat3J, stdDetMat]
    ring
  dsimp only [confInv]
  rw [h1, h2]
  field_simp [hden]
  ring

private lemma part4 :
    (∀ rho : Rat, rho ≠ 0 →
      confInv (stdDetMat rho) = rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) ∧
      confInv (stdDetMat rho) ≤ 1 / 54 ∧
      (confInv (stdDetMat rho) = 1 / 54 ↔ rho ^ 2 = 2) ∧
      confInv (stdDetMat (2 / rho)) = confInv (stdDetMat rho)) ∧
    (∀ rho1 rho2 : Rat, 0 < rho1 ^ 2 → rho1 ^ 2 < rho2 ^ 2 → rho2 ^ 2 ≤ 2 →
      confInv (stdDetMat rho1) < confInv (stdDetMat rho2) ∧
      ¬ ∃ (P : Mat3) (alpha : Rat),
        IsO21 P ∧ alpha ≠ 0 ∧
        mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul (stdDetMat rho1) P)) = stdDetMat rho2) := by
  constructor
  · intro rho hrho
    have hclosed := confInv_stdDetMat rho
    have hden_pos : 0 < 2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3 := by
      have : 0 < rho ^ 4 + 2 * rho ^ 2 + 4 := by positivity
      positivity
    have hdiff : (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3 - 27 * rho ^ 4 * (rho ^ 2 + 2) ^ 2 =
        (rho ^ 2 - 2) ^ 2 * (rho ^ 8 + 10 * rho ^ 6 + 33 * rho ^ 4 + 40 * rho ^ 2 + 16) := by ring
    have hfac_pos : 0 < rho ^ 8 + 10 * rho ^ 6 + 33 * rho ^ 4 + 40 * rho ^ 2 + 16 := by positivity
    refine ⟨hclosed, ?_, ?_, ?_⟩
    · rw [hclosed, div_le_div_iff₀ hden_pos (by norm_num : (0 : Rat) < 54)]
      nlinarith [sq_nonneg (rho ^ 2 - 2)]
    · rw [hclosed, div_eq_div_iff (ne_of_gt hden_pos) (by norm_num : (54 : Rat) ≠ 0)]
      constructor
      · intro heq
        have h0 : (rho ^ 2 - 2) ^ 2 * (rho ^ 8 + 10 * rho ^ 6 + 33 * rho ^ 4 + 40 * rho ^ 2 + 16) = 0 := by
          linarith
        have hsq : (rho ^ 2 - 2) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hfac_pos)
        have hsub : rho ^ 2 - 2 = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · intro h2
        have h4 : rho ^ 4 = 4 := by nlinarith
        rw [h4, h2]; norm_num
    · rw [confInv_stdDetMat (2 / rho), hclosed]
      have h1 : (2 / rho) ^ 4 + 2 * (2 / rho) ^ 2 + 4 ≠ 0 := by positivity
      have h2 : rho ^ 4 + 2 * rho ^ 2 + 4 ≠ 0 := by positivity
      field_simp [hrho, h1, h2]
      ring
  · intro rho1 rho2 h1pos h12 h2le
    have hlt : confInv (stdDetMat rho1) < confInv (stdDetMat rho2) := by
      rw [confInv_stdDetMat rho1, confInv_stdDetMat rho2]
      set x := rho1 ^ 2
      set y := rho2 ^ 2
      have hx : 0 < x := h1pos
      have hy : 0 < y := lt_trans hx h12
      have hd1 : 0 < 2 * (x ^ 2 + 2 * x + 4) ^ 3 := by positivity
      have hd2 : 0 < 2 * (y ^ 2 + 2 * y + 4) ^ 3 := by positivity
      have hx2 : rho1 ^ 4 = x ^ 2 := by ring
      have hy2 : rho2 ^ 4 = y ^ 2 := by ring
      rw [hx2, hy2, div_lt_div_iff₀ hd1 hd2]
      -- Express via s1 = x + 4/x > s2 = y + 4/y > 0
      set s1 := x + 4 / x
      set s2 := y + 4 / y
      have hs2_pos : 0 < s2 := add_pos hy (div_pos (by norm_num) hy)
      have hs_lt : s2 < s1 := by
        have : s1 - s2 = (y - x) * (4 - x * y) / (x * y) := by
          dsimp only [s1, s2]; field_simp [ne_of_gt hx, ne_of_gt hy]; ring
        have hxy : x * y < 4 := by nlinarith
        have hnum : 0 < (y - x) * (4 - x * y) := mul_pos (by linarith) (by linarith)
        have hden : 0 < x * y := mul_pos hx hy
        linarith [div_pos hnum hden]
      have hrel1 : x ^ 2 * (x + 2) ^ 2 = x ^ 3 * (s1 + 4) := by
        dsimp only [s1]; field_simp [ne_of_gt hx]; ring
      have hrel2 : y ^ 2 * (y + 2) ^ 2 = y ^ 3 * (s2 + 4) := by
        dsimp only [s2]; field_simp [ne_of_gt hy]; ring
      have hden1 : (x ^ 2 + 2 * x + 4) ^ 3 = x ^ 3 * (s1 + 2) ^ 3 := by
        dsimp only [s1]; field_simp [ne_of_gt hx]; ring
      have hden2 : (y ^ 2 + 2 * y + 4) ^ 3 = y ^ 3 * (s2 + 2) ^ 3 := by
        dsimp only [s2]; field_simp [ne_of_gt hy]; ring
      rw [hrel1, hrel2, hden1, hden2]
      have hdiff : (s2 + 4) * (s1 + 2) ^ 3 - (s1 + 4) * (s2 + 2) ^ 3 =
          (s1 - s2) * (s1 ^ 2 * s2 + s1 * s2 ^ 2 + 4 * s1 ^ 2 + 10 * s1 * s2 +
            4 * s2 ^ 2 + 24 * s1 + 24 * s2 + 40) := by ring
      have hs1_pos : 0 < s1 := lt_trans hs2_pos hs_lt
      have hpos_fac : 0 < (s1 - s2) * (s1 ^ 2 * s2 + s1 * s2 ^ 2 + 4 * s1 ^ 2 + 10 * s1 * s2 +
          4 * s2 ^ 2 + 24 * s1 + 24 * s2 + 40) := by
        apply mul_pos (by linarith)
        positivity
      have hxy3 : 0 < 2 * x ^ 3 * y ^ 3 := by positivity
      have hfinal : (x ^ 3 * (s1 + 4)) * (2 * (y ^ 3 * (s2 + 2) ^ 3)) <
          (y ^ 3 * (s2 + 4)) * (2 * (x ^ 3 * (s1 + 2) ^ 3)) := by
        have hrew : (y ^ 3 * (s2 + 4)) * (2 * (x ^ 3 * (s1 + 2) ^ 3)) -
            (x ^ 3 * (s1 + 4)) * (2 * (y ^ 3 * (s2 + 2) ^ 3)) =
            (2 * x ^ 3 * y ^ 3) * ((s2 + 4) * (s1 + 2) ^ 3 - (s1 + 4) * (s2 + 2) ^ 3) := by ring
        nlinarith [mul_pos hxy3 (by linarith : 0 < (s2 + 4) * (s1 + 2) ^ 3 - (s1 + 4) * (s2 + 2) ^ 3)]
      exact hfinal
    refine ⟨hlt, ?_⟩
    rintro ⟨P, alpha, hP, halpha, heq⟩
    have hinv := part3 (stdDetMat rho1) P alpha hP halpha
    rw [heq] at hinv
    linarith

end OMA_mo_435816

theorem OMA.solution : type_of% @OMA.S_mo_435816.main := by
  exact ⟨⟨OMA_mo_435816.part1a, OMA_mo_435816.part1b, OMA_mo_435816.part1c⟩,
    OMA_mo_435816.part2, OMA_mo_435816.part3, OMA_mo_435816.part4⟩
