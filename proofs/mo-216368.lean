import OMAStatements.S_mo_216368
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Matrix OMA.S_mo_216368

namespace OMA.S_mo_216368.Proof

private def eMat {R : Type*} [Zero R] {n : Nat} (i j : Fin n) (a : R) :
    Matrix (Fin n) (Fin n) R :=
  fun r c => if r = i ∧ c = j then a else 0

/-! ### Part 1: Lorentz Cone Automorphisms -/

private def minkowskiBilin (n : Nat) (x y : Fin (n + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

private lemma minkowskiBilin_self (n : Nat) (x : Fin (n + 1) → ℝ) :
    minkowskiBilin n x x = minkowskiForm n x := by
  simp only [minkowskiBilin, minkowskiForm, sq]

private lemma minkowskiBilin_symm (n : Nat) (x y : Fin (n + 1) → ℝ) :
    minkowskiBilin n x y = minkowskiBilin n y x := by
  simp only [minkowskiBilin, mul_comm]

private lemma minkowskiForm_add (n : Nat) (x y : Fin (n + 1) → ℝ) :
    minkowskiForm n (x + y) =
      minkowskiForm n x + 2 * minkowskiBilin n x y + minkowskiForm n y := by
  simp only [minkowskiForm, minkowskiBilin, Pi.add_apply]
  have hsum : ∑ i : Fin n, (x i.succ + y i.succ) ^ 2 =
      ∑ i : Fin n, (x i.succ) ^ 2 + 2 * ∑ i : Fin n, x i.succ * y i.succ +
      ∑ i : Fin n, (y i.succ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma minkowskiForm_smul (n : Nat) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    minkowskiForm n (c • x) = c ^ 2 * minkowskiForm n x := by
  simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma minkowskiBilin_eq_half (n : Nat) (x y : Fin (n + 1) → ℝ) :
    2 * minkowskiBilin n x y =
      minkowskiForm n (x + y) - minkowskiForm n x - minkowskiForm n y := by
  rw [minkowskiForm_add]; ring

private lemma minkowskiBilin_pos_of_cone (n : Nat) {x y : Fin (n + 1) → ℝ}
    (hx : IsLorentzCone n x) (hy : IsLorentzCone n y) :
    0 < minkowskiBilin n x y := by
  have hcs : (∑ i : Fin n, x i.succ * y i.succ) ^ 2 ≤
      (∑ i : Fin n, (x i.succ) ^ 2) * (∑ i : Fin n, (y i.succ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
  have hx2 : ∑ i : Fin n, (x i.succ) ^ 2 < (x 0) ^ 2 := by
    have := hx.2; unfold minkowskiForm at this; linarith
  have hy2 : ∑ i : Fin n, (y i.succ) ^ 2 < (y 0) ^ 2 := by
    have := hy.2; unfold minkowskiForm at this; linarith
  have hxs : 0 ≤ ∑ i : Fin n, (x i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hys : 0 ≤ ∑ i : Fin n, (y i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hprod : (∑ i : Fin n, (x i.succ) ^ 2) * (∑ i : Fin n, (y i.succ) ^ 2) <
      (x 0) ^ 2 * (y 0) ^ 2 :=
    mul_lt_mul'' hx2 hy2 hxs hys
  have hsq : (∑ i : Fin n, x i.succ * y i.succ) ^ 2 < (x 0 * y 0) ^ 2 := by
    calc (∑ i : Fin n, x i.succ * y i.succ) ^ 2
        ≤ (∑ i : Fin n, (x i.succ) ^ 2) * (∑ i : Fin n, (y i.succ) ^ 2) := hcs
      _ < (x 0) ^ 2 * (y 0) ^ 2 := hprod
      _ = (x 0 * y 0) ^ 2 := by ring
  have hxy0 : 0 < x 0 * y 0 := mul_pos hx.1 hy.1
  have hlt : ∑ i : Fin n, x i.succ * y i.succ < x 0 * y 0 := by nlinarith
  unfold minkowskiBilin; linarith

private lemma lorentz_preserves_bilin (n : Nat)
    (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hQ : ∀ x, minkowskiForm n (L x) = minkowskiForm n x) (x y : Fin (n + 1) → ℝ) :
    minkowskiBilin n (L x) (L y) = minkowskiBilin n x y := by
  have h := minkowskiBilin_eq_half n (L x) (L y)
  have h' := minkowskiBilin_eq_half n x y
  rw [← map_add, hQ, hQ, hQ] at h
  linarith

private lemma orthochronous_preserves_cone (n : Nat)
    (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hL : IsOrthochronousLorentz n L) (x : Fin (n + 1) → ℝ) :
    IsLorentzCone n x ↔ IsLorentzCone n (L x) := by
  have he0 : IsLorentzCone n (Pi.single 0 (1 : ℝ)) := by
    refine ⟨by simp, ?_⟩
    unfold minkowskiForm
    simp [Pi.single_apply]
  have hLe0 : IsLorentzCone n (L (Pi.single 0 1)) := by
    refine ⟨hL.2, ?_⟩
    rw [hL.1]; exact he0.2
  have hLsymm_Q : ∀ y, minkowskiForm n (L.symm y) = minkowskiForm n y := by
    intro y
    have := hL.1 (L.symm y)
    simpa using this.symm
  have hLsymm_e0 : IsLorentzCone n (L.symm (Pi.single 0 1)) := by
    have hpos : 0 < minkowskiBilin n (L (Pi.single 0 1)) (Pi.single 0 1) :=
      minkowskiBilin_pos_of_cone n hLe0 he0
    have hbil : minkowskiBilin n (L (Pi.single 0 1)) (Pi.single 0 1) =
        L.symm (Pi.single 0 1) 0 := by
      have h1 := lorentz_preserves_bilin n L hL.1 (Pi.single 0 1) (L.symm (Pi.single 0 1))
      simp only [LinearEquiv.apply_symm_apply] at h1
      rw [h1]
      unfold minkowskiBilin
      simp [Pi.single_apply]
    refine ⟨by linarith, ?_⟩
    rw [hLsymm_Q]; exact he0.2
  constructor
  · intro hx
    refine ⟨?_, by rw [hL.1]; exact hx.2⟩
    have hpos : 0 < minkowskiBilin n x (L.symm (Pi.single 0 1)) :=
      minkowskiBilin_pos_of_cone n hx hLsymm_e0
    have hbil := lorentz_preserves_bilin n L hL.1 x (L.symm (Pi.single 0 1))
    simp only [LinearEquiv.apply_symm_apply] at hbil
    have h0 : minkowskiBilin n (L x) (Pi.single 0 1) = L x 0 := by
      unfold minkowskiBilin
      simp [Pi.single_apply]
    linarith
  · intro hLx
    refine ⟨?_, by rw [← hL.1]; exact hLx.2⟩
    have hpos : 0 < minkowskiBilin n (L x) (L (Pi.single 0 1)) :=
      minkowskiBilin_pos_of_cone n hLx hLe0
    have hbil := lorentz_preserves_bilin n L hL.1 x (Pi.single 0 1)
    have h0 : minkowskiBilin n x (Pi.single 0 1) = x 0 := by
      unfold minkowskiBilin
      simp [Pi.single_apply]
    linarith

private lemma null_cone_preserved (n : Nat)
    (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x))
    (x : Fin (n + 1) → ℝ) (hx0 : 0 < x 0) (hxQ : minkowskiForm n x = 0) :
    minkowskiForm n (T x) = 0 := by
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  have he0_cone : IsLorentzCone n e0 := by
    refine ⟨by simp [e0], ?_⟩
    unfold minkowskiForm
    simp [e0]
  have hTe0 : IsLorentzCone n (T e0) := (hT e0).mp he0_cone
  -- For all ε > 0, x + ε • e0 ∈ Λ_n, so T(x) + ε • T(e0) ∈ Λ_n.
  have hpos_eps : ∀ ε : ℝ, 0 < ε → IsLorentzCone n (T x + ε • T e0) := by
    intro ε hε
    have hxε : IsLorentzCone n (x + ε • e0) := by
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_eq_same, mul_one]
        linarith
      · rw [minkowskiForm_add, hxQ, minkowskiForm_smul]
        have hbil : minkowskiBilin n x (ε • e0) = ε * x 0 := by
          unfold minkowskiBilin
          simp [e0, mul_comm]
        have he0Q : minkowskiForm n e0 = 1 := by
          unfold minkowskiForm; simp [e0]
        rw [hbil, he0Q]
        nlinarith
    have := (hT (x + ε • e0)).mp hxε
    simpa [map_add, map_smul] using this
  -- Hence T(x) 0 ≥ 0 and minkowskiForm n (T x) ≥ 0.
  have hTx0_nonneg : 0 ≤ T x 0 := by
    by_contra hlt
    push_neg at hlt
    let ε := -(T x 0) / (2 * T e0 0)
    have hε : 0 < ε := div_pos (by linarith) (by linarith [hTe0.1])
    have h1 := (hpos_eps ε hε).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hmul : ε * T e0 0 = -(T x 0) / 2 := by
      dsimp only [ε]; field_simp [hTe0.1.ne']
    linarith
  have hQ_nonneg : 0 ≤ minkowskiForm n (T x) := by
    by_contra hlt
    push_neg at hlt
    let a := minkowskiForm n (T e0)
    let b := 2 * minkowskiBilin n (T x) (T e0)
    let c := minkowskiForm n (T x)
    -- Pick ε > 0 small enough that c + b*ε + a*ε^2 < 0
    let M := |b| + a + 1
    have hM : 0 < M := by dsimp only [M, a]; linarith [abs_nonneg b, hTe0.2]
    let ε := min 1 (-c / (2 * M))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ -c / (2 * M) := min_le_right _ _
    have hQpos := (hpos_eps ε hε).2
    rw [minkowskiForm_add, minkowskiForm_smul] at hQpos
    have hbil_smul : minkowskiBilin n (T x) (ε • T e0) = ε * minkowskiBilin n (T x) (T e0) := by
      unfold minkowskiBilin
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcomm : ∑ i : Fin n, T x i.succ * (ε * T e0 i.succ) =
          ε * ∑ i : Fin n, T x i.succ * T e0 i.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcomm]; ring
    rw [hbil_smul] at hQpos
    have hεM : ε * M ≤ -c / 2 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)).mp hε2
      linarith
    have hle_b : 2 * (ε * minkowskiBilin n (T x) (T e0)) ≤ ε * |b| := by
      have : b ≤ |b| := le_abs_self b
      nlinarith
    have hle_a : ε ^ 2 * a ≤ ε * a := by
      have ha : 0 < a := hTe0.2
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right hεsq ha.le
    have : c + 2 * (ε * minkowskiBilin n (T x) (T e0)) + ε ^ 2 * a ≤ c + ε * M := by
      dsimp only [M, a, b, c] at *; linarith
    linarith
  -- Also T(x) ∉ Λ_n since x ∉ Λ_n.
  have hnot : ¬ IsLorentzCone n (T x) := by
    intro h
    have := (hT x).mpr h
    linarith [this.2]
  -- If T(x) 0 = 0 then minkowskiForm n (T x) = -∑ (T x i.succ)^2 ≤ 0.
  -- If T(x) 0 > 0 then ¬ (0 < minkowskiForm n (T x)), so minkowskiForm n (T x) ≤ 0.
  have hQ_nonpos : minkowskiForm n (T x) ≤ 0 := by
    rcases lt_or_eq_of_le hTx0_nonneg with hgt | heq
    · by_contra hpos
      push_neg at hpos
      exact hnot ⟨hgt, hpos⟩
    · unfold minkowskiForm
      rw [← heq]
      have hsum : 0 ≤ ∑ i : Fin n, (T x i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
  linarith

private lemma part1 (n : Nat) (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
      ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
        0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x := by
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  have he0_cone : IsLorentzCone n e0 := by
    refine ⟨by simp [e0], ?_⟩
    unfold minkowskiForm; simp [e0]
  have he0_Q : minkowskiForm n e0 = 1 := by
    unfold minkowskiForm; simp [e0]
  constructor
  · intro hT
    have hTe0 : IsLorentzCone n (T e0) := (hT e0).mp he0_cone
    let c := minkowskiForm n (T e0)
    have hc : 0 < c := hTe0.2
    -- Prove minkowskiForm n (T x) = c * minkowskiForm n x for all x.
    let B : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun x y =>
      minkowskiBilin n (T x) (T y) - c * minkowskiBilin n x y
    let D : (Fin (n + 1) → ℝ) → ℝ := fun x =>
      minkowskiForm n (T x) - c * minkowskiForm n x
    have hD_self : ∀ x, D x = B x x := by
      intro x; simp only [D, B, minkowskiBilin_self]
    have hD_add : ∀ x y, D (x + y) = D x + 2 * B x y + D y := by
      intro x y
      simp only [D, B, map_add, minkowskiForm_add]; ring
    have hD_e0 : D e0 = 0 := by
      simp only [D, c, he0_Q, mul_one, sub_self]
    have hD_ei_and_B : ∀ i : Fin n,
        D (Pi.single i.succ 1) = 0 ∧ B e0 (Pi.single i.succ 1) = 0 := by
      intro i
      let ei : Fin (n + 1) → ℝ := Pi.single i.succ 1
      have hQp : minkowskiForm n (e0 + ei) = 0 := by
        unfold minkowskiForm
        have h0 : (e0 + ei) 0 = 1 := by simp [e0, ei]
        have hs : ∑ j : Fin n, ((e0 + ei) j.succ) ^ 2 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [e0, ei]
          · intro j _ hji
            have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
            simp [e0, ei, hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h0, hs]; norm_num
      have hQm : minkowskiForm n (e0 + (-ei)) = 0 := by
        unfold minkowskiForm
        have h0 : (e0 + (-ei)) 0 = 1 := by simp [e0, ei]
        have hs : ∑ j : Fin n, ((e0 + (-ei)) j.succ) ^ 2 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [e0, ei]
          · intro j _ hji
            have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
            simp [e0, ei, hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [h0, hs]; norm_num
      have hDp : D (e0 + ei) = 0 := by
        have hnull := null_cone_preserved n T hT (e0 + ei) (by simp [e0, ei]) hQp
        simp only [D, hnull, hQp, mul_zero, sub_zero]
      have hDm : D (e0 + (-ei)) = 0 := by
        have hnull := null_cone_preserved n T hT (e0 + (-ei)) (by simp [e0, ei]) hQm
        simp only [D, hnull, hQm, mul_zero, sub_zero]
      have h1 := hD_add e0 ei
      have h2 := hD_add e0 (-ei)
      have hDneg : D (-ei) = D ei := by
        simp only [D, map_neg, minkowskiForm, Pi.neg_apply, neg_sq]
      have hBneg : B e0 (-ei) = -B e0 ei := by
        simp only [B, map_neg, minkowskiBilin, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        ring
      rw [hDp, hD_e0] at h1
      rw [hDm, hD_e0, hDneg, hBneg] at h2
      exact ⟨by linarith, by linarith⟩
    have hB_ij : ∀ i j : Fin n, i ≠ j → B (Pi.single i.succ 1) (Pi.single j.succ 1) = 0 := by
      intro i j hij
      let ei : Fin (n + 1) → ℝ := Pi.single i.succ 1
      let ej : Fin (n + 1) → ℝ := Pi.single j.succ 1
      let v : Fin (n + 1) → ℝ := Real.sqrt 2 • e0 + (ei + ej)
      have hv0 : 0 < v 0 := by
        have : v 0 = Real.sqrt 2 := by simp [v, e0, ei, ej]
        rw [this]; positivity
      have hvQ : minkowskiForm n v = 0 := by
        unfold minkowskiForm
        have h0 : v 0 = Real.sqrt 2 := by simp [v, e0, ei, ej]
        have hs : ∑ k : Fin n, (v k.succ) ^ 2 = 2 := by
          have hterm : ∀ k : Fin n, (v k.succ) ^ 2 =
              (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
            intro k
            by_cases hki : k = i
            · subst hki
              have hkj : k ≠ j := hij
              have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
              simp [v, e0, ei, ej, hkj, hne]
            · by_cases hkj : k = j
              · subst hkj
                have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
                simp [v, e0, ei, ej, hki, hne]
              · have hnei : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
                have hnej : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
                simp [v, e0, ei, ej, hki, hkj, hnei, hnej]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          norm_num
        rw [h0, hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hDv : D v = 0 := by
        have hnull := null_cone_preserved n T hT v hv0 hvQ
        simp only [D, hnull, hvQ, mul_zero, sub_zero]
      have hDsmul : D (Real.sqrt 2 • e0) = 0 := by
        simp only [D, map_smul, minkowskiForm_smul]
        have := hD_e0; simp only [D] at this
        have : minkowskiForm n (T e0) = c * minkowskiForm n e0 := by linarith
        rw [this]; ring
      have hB_left_smul : ∀ (a : ℝ) (x y : Fin (n + 1) → ℝ), B (a • x) y = a * B x y := by
        intro a x y
        simp only [B, map_smul, minkowskiBilin, Pi.smul_apply, smul_eq_mul]
        have hs1 : ∑ k : Fin n, a * T x k.succ * T y k.succ =
            a * ∑ k : Fin n, T x k.succ * T y k.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have hs2 : ∑ k : Fin n, a * x k.succ * y k.succ =
            a * ∑ k : Fin n, x k.succ * y k.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hs1, hs2]; ring
      have hB_right_add : ∀ x y z : Fin (n + 1) → ℝ, B x (y + z) = B x y + B x z := by
        intro x y z
        simp only [B, map_add, minkowskiBilin, Pi.add_apply]
        have hs1 : ∑ k : Fin n, T x k.succ * (T y k.succ + T z k.succ) =
            ∑ k : Fin n, T x k.succ * T y k.succ + ∑ k : Fin n, T x k.succ * T z k.succ := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        have hs2 : ∑ k : Fin n, x k.succ * (y k.succ + z k.succ) =
            ∑ k : Fin n, x k.succ * y k.succ + ∑ k : Fin n, x k.succ * z k.succ := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hs1, hs2]; ring
      have h1 := hD_add (Real.sqrt 2 • e0) (ei + ej)
      rw [hDv, hDsmul, hB_left_smul, hB_right_add, (hD_ei_and_B i).2, (hD_ei_and_B j).2,
        hD_add ei ej, (hD_ei_and_B i).1, (hD_ei_and_B j).1] at h1
      linarith
    have hB_basis : ∀ a b : Fin (n + 1), B (Pi.single a 1) (Pi.single b 1) = 0 := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases ?_ (fun j => ?_) b
        · rw [← hD_self]; exact hD_e0
        · exact (hD_ei_and_B j).2
      · refine Fin.cases ?_ (fun j => ?_) b
        · have hsymm : B (Pi.single i.succ 1) e0 = B e0 (Pi.single i.succ 1) := by
            simp only [B, minkowskiBilin_symm]
          rw [hsymm]; exact (hD_ei_and_B i).2
        · by_cases hij : i = j
          · subst hij; rw [← hD_self]; exact (hD_ei_and_B i).1
          · exact hB_ij i j hij
    have hB_all : ∀ x y, B x y = 0 := by
      have hB_left_add : ∀ x1 x2 y, B (x1 + x2) y = B x1 y + B x2 y := by
        intro x1 x2 y
        have hsymm : ∀ u v, B u v = B v u := fun u v => by simp only [B, minkowskiBilin_symm]
        rw [hsymm, hsymm x1, hsymm x2]
        simp only [B, map_add, minkowskiBilin, Pi.add_apply]
        have hs1 : ∑ k : Fin n, T y k.succ * (T x1 k.succ + T x2 k.succ) =
            ∑ k : Fin n, T y k.succ * T x1 k.succ + ∑ k : Fin n, T y k.succ * T x2 k.succ := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        have hs2 : ∑ k : Fin n, y k.succ * (x1 k.succ + x2 k.succ) =
            ∑ k : Fin n, y k.succ * x1 k.succ + ∑ k : Fin n, y k.succ * x2 k.succ := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hs1, hs2]; ring
      have hB_left_smul : ∀ (a : ℝ) x y, B (a • x) y = a * B x y := by
        intro a x y
        simp only [B, map_smul, minkowskiBilin, Pi.smul_apply, smul_eq_mul]
        have hs1 : ∑ k : Fin n, a * T x k.succ * T y k.succ =
            a * ∑ k : Fin n, T x k.succ * T y k.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have hs2 : ∑ k : Fin n, a * x k.succ * y k.succ =
            a * ∑ k : Fin n, x k.succ * y k.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hs1, hs2]; ring
      have hB_left_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → (Fin (n + 1) → ℝ)) y,
          B (∑ a ∈ s, f a) y = ∑ a ∈ s, B (f a) y := by
        intro s f y
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty, B, map_zero, minkowskiBilin, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, sub_zero, mul_zero]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hB_left_add, ih]
      have hB_right_sum : ∀ x (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → (Fin (n + 1) → ℝ)),
          B x (∑ b ∈ s, f b) = ∑ b ∈ s, B x (f b) := by
        intro x s f
        have hsymm : ∀ u v, B u v = B v u := fun u v => by simp only [B, minkowskiBilin_symm]
        rw [hsymm, hB_left_sum]
        refine Finset.sum_congr rfl fun b _ => hsymm _ _
      intro x y
      have hx : x = ∑ a : Fin (n + 1), x a • Pi.single a (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hy : y = ∑ b : Fin (n + 1), y b • Pi.single b (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, hy, hB_left_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hB_left_smul, hB_right_sum]
      have : ∑ b : Fin (n + 1), B (Pi.single a 1) (y b • Pi.single b 1) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hsymm : B (Pi.single a 1) (y b • Pi.single b 1) =
            B (y b • Pi.single b 1) (Pi.single a 1) := by simp only [B, minkowskiBilin_symm]
        rw [hsymm, hB_left_smul, hB_basis, mul_zero]
      rw [this, mul_zero]
    have hTQ : ∀ x, minkowskiForm n (T x) = c * minkowskiForm n x := by
      intro x
      have := hB_all x x
      rw [← hD_self] at this
      simp only [D] at this
      linarith
    let lam : ℝ := Real.sqrt c
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hc
    let L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      T.trans (LinearEquiv.smulOfNeZero ℝ (Fin (n + 1) → ℝ) lam⁻¹ (inv_ne_zero hlam_pos.ne'))
    have hL_apply : ∀ x, L x = lam⁻¹ • T x := fun _ => rfl
    have hL_orth : IsOrthochronousLorentz n L := by
      refine ⟨fun x => ?_, ?_⟩
      · rw [hL_apply, minkowskiForm_smul, hTQ]
        have hsq : lam ^ 2 = c := Real.sq_sqrt hc.le
        field_simp [hlam_pos.ne']
        rw [hsq]
      · rw [hL_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hlam_pos) hTe0.1
    refine ⟨(lam, L), ⟨hlam_pos, hL_orth, fun x => ?_⟩, ?_⟩
    · rw [hL_apply, smul_inv_smul₀ hlam_pos.ne']
    · rintro ⟨lam', L'⟩ ⟨hlam'_pos, hL'_orth, hTL'⟩
      have hlam'_sq : lam' ^ 2 = c := by
        have h1 : minkowskiForm n (T e0) = lam' ^ 2 * minkowskiForm n (L' e0) := by
          rw [hTL' e0, minkowskiForm_smul]
        rw [hL'_orth.1 e0, he0_Q, mul_one] at h1
        exact h1.symm
      have hlam_eq : lam' = lam := by
        dsimp only [lam]
        rw [← hlam'_sq, Real.sqrt_sq hlam'_pos.le]
      have hL_eq : L' = L := by
        refine LinearEquiv.ext fun x => ?_
        have h1 : lam • L' x = lam • L x := by
          rw [← hlam_eq, ← hTL' x, hlam_eq, hL_apply, smul_inv_smul₀ hlam_pos.ne']
        exact smul_right_injective _ hlam_pos.ne' h1
      exact Prod.ext hlam_eq hL_eq
  · rintro ⟨⟨lam, L⟩, ⟨hlam_pos, hL_orth, hTL⟩, _⟩ x
    rw [orthochronous_preserves_cone n L hL_orth x, hTL x]
    constructor
    · rintro ⟨h0, hQ⟩
      refine ⟨by simp [Pi.smul_apply, smul_eq_mul]; exact mul_pos hlam_pos h0, ?_⟩
      rw [minkowskiForm_smul]
      exact mul_pos (sq_pos_of_pos hlam_pos) hQ
    · rintro ⟨h0, hQ⟩
      rw [minkowskiForm_smul] at hQ
      refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul] at h0
        exact pos_of_mul_pos_right h0 hlam_pos.le
      · exact pos_of_mul_pos_right hQ (sq_nonneg lam)

/-! ### Part 2: Real Symmetric Positive Definite Matrices -/

private lemma part2 (n : Nat) :
    (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
      X.PosDef ↔ (g.1 * X * g.1ᵀ).PosDef) ∧
    (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * g.1ᵀ = X) ↔
        g = 1 ∨ g = -1) := by
  have hconj : ∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
      X.PosDef → (g.1 * X * g.1ᵀ).PosDef := by
    intro g X hX
    have hHerm : (g.1 * X * g.1ᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hX ⊢
    refine ⟨hHerm, fun v hv => ?_⟩
    have hgv : g.1ᵀ *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      have h1 : (g⁻¹.1)ᵀ *ᵥ (g.1ᵀ *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv,
        Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact h1
    have hq := hX.2 hgv
    have heq : star v ⬝ᵥ (g.1 * X * g.1ᵀ) *ᵥ v = star (g.1ᵀ *ᵥ v) ⬝ᵥ X *ᵥ (g.1ᵀ *ᵥ v) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [heq]; exact hq
  refine ⟨fun g X => ⟨hconj g X, fun h => ?_⟩, fun g => ?_⟩
  · have h1 := hconj g⁻¹ (g.1 * X * g.1ᵀ) h
    have heq : g⁻¹.1 * (g.1 * X * g.1ᵀ) * (g⁻¹.1)ᵀ = X := by
      calc g⁻¹.1 * (g.1 * X * g.1ᵀ) * (g⁻¹.1)ᵀ
          = (g⁻¹.1 * g.1) * X * (g.1ᵀ * (g⁻¹.1)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹.1 * g.1) * X * (g⁻¹.1 * g.1)ᵀ := by rw [Matrix.transpose_mul]
        _ = 1 * X * 1ᵀ := by rw [Units.inv_mul]
        _ = X := by simp
    rwa [heq] at h1
  · constructor
    · intro hfix
      have h1_pd : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
        have hq : star v ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = ∑ k : Fin n, (v k) ^ 2 := by
          simp only [star_trivial, Matrix.one_mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ => (sq (v k)).symm
        rw [hq]
        rcases Function.ne_iff.mp hv with ⟨k, hk⟩
        exact Finset.sum_pos' (fun l _ => sq_nonneg (v l)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
      have hgg : g.1 * g.1ᵀ = 1 := by
        have := hfix 1 h1_pd
        simpa using this
      have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X = X * g.1 := by
        intro X hX
        have h1 := hfix X hX
        calc g.1 * X = g.1 * X * (g.1ᵀ * g.1) := by
              have hgtg : g.1ᵀ * g.1 = 1 := by
                have hgt : g.1ᵀ = g⁻¹.1 := by
                  calc g.1ᵀ = (g⁻¹.1 * g.1) * g.1ᵀ := by rw [Units.inv_mul, Matrix.one_mul]
                    _ = g⁻¹.1 * (g.1 * g.1ᵀ) := by rw [Matrix.mul_assoc]
                    _ = g⁻¹.1 := by rw [hgg, Matrix.mul_one]
                rw [hgt, Units.inv_mul]
              rw [hgtg, Matrix.mul_one]
          _ = (g.1 * X * g.1ᵀ) * g.1 := by simp only [Matrix.mul_assoc]
          _ = X * g.1 := by rw [h1]
      -- Diagonal: 1 + E_{jj} is PosDef.
      have hdiag : ∀ i j : Fin n, i ≠ j → g.1 i j = 0 := by
        intro i j hij
        let E : Matrix (Fin n) (Fin n) ℝ := eMat j j 1
        have hE_pd : (1 + E).PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v hv => ?_⟩
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
              Matrix.conjTranspose_eq_transpose_of_trivial]
            congr 1
            ext a b; simp [E, eMat, and_comm]
          · have h1 : star v ⬝ᵥ (1 + E) *ᵥ v = (∑ k : Fin n, (v k) ^ 2) + (v j) ^ 2 := by
              rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
              simp only [star_trivial, dotProduct, E, Matrix.mulVec, eMat]
              congr 1
              · refine Finset.sum_congr rfl fun k _ => by ring
              · rw [Finset.sum_eq_single j]
                · rw [Finset.sum_eq_single j]
                  · simp [sq]
                  · intro k _ hkj; simp [hkj]
                  · intro hj; exact absurd (Finset.mem_univ j) hj
                · intro k _ hkj
                  have : ∑ l : Fin n, (if k = j ∧ l = j then (1 : ℝ) else 0) * v l = 0 :=
                    Finset.sum_eq_zero fun l _ => by simp [hkj]
                  rw [this, mul_zero]
                · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [h1]
            have hne : ∃ k : Fin n, v k ≠ 0 := Function.ne_iff.mp hv
            rcases hne with ⟨k, hk⟩
            have hpos : 0 < ∑ l : Fin n, (v l) ^ 2 :=
              Finset.sum_pos' (fun l _ => sq_nonneg (v l)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
            linarith [sq_nonneg (v j)]
        have hc := hcomm (1 + E) hE_pd
        have hcE : g.1 * E = E * g.1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at hc
          exact add_left_cancel hc
        have hij_eq := congrFun (congrFun hcE i) j
        simp only [Matrix.mul_apply, E, eMat] at hij_eq
        rw [Finset.sum_eq_single j] at hij_eq
        · rw [Finset.sum_eq_single j] at hij_eq
          · simp [hij] at hij_eq
            exact hij_eq
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      -- Scalar: 2 • 1 + E_{ij} + E_{ji} is PosDef.
      have hscal : ∀ i j : Fin n, g.1 i i = g.1 j j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        · let E : Matrix (Fin n) (Fin n) ℝ := eMat i j 1 + eMat j i 1
          have hE_pd : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + E).PosDef := by
            rw [Matrix.posDef_iff_dotProduct_mulVec]
            refine ⟨?_, fun v hv => ?_⟩
            · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
              ext a b
              simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
                Matrix.one_apply, E, eMat]
              by_cases hab : a = b
              · subst hab; simp [and_comm]
              · simp [hab, Ne.symm hab, and_comm, add_comm]
            · have hq : star v ⬝ᵥ ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + E) *ᵥ v =
                  2 * (∑ k : Fin n, (v k) ^ 2) + 2 * (v i * v j) := by
                rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  dotProduct_add, dotProduct_smul, smul_eq_mul]
                simp only [star_trivial, dotProduct, E, Matrix.mulVec, Matrix.add_apply, eMat]
                have h1 : ∑ k : Fin n, v k * v k = ∑ k : Fin n, (v k) ^ 2 :=
                  Finset.sum_congr rfl fun k _ => (sq (v k)).symm
                have h2 : ∑ k : Fin n, v k * ∑ l : Fin n,
                    ((if k = i ∧ l = j then (1 : ℝ) else 0) +
                     (if k = j ∧ l = i then 1 else 0)) * v l = 2 * (v i * v j) := by
                  simp only [add_mul, Finset.sum_add_distrib, mul_add]
                  have ha : ∑ k : Fin n, v k * ∑ l : Fin n,
                      (if k = i ∧ l = j then (1 : ℝ) else 0) * v l = v i * v j := by
                    rw [Finset.sum_eq_single i]
                    · rw [Finset.sum_eq_single j]
                      · simp
                      · intro l _ hlj; simp [hlj]
                      · intro hj; exact absurd (Finset.mem_univ j) hj
                    · intro k _ hki
                      have : ∑ l : Fin n, (if k = i ∧ l = j then (1 : ℝ) else 0) * v l = 0 :=
                        Finset.sum_eq_zero fun l _ => by simp [hki]
                      rw [this, mul_zero]
                    · intro hi; exact absurd (Finset.mem_univ i) hi
                  have hb : ∑ k : Fin n, v k * ∑ l : Fin n,
                      (if k = j ∧ l = i then (1 : ℝ) else 0) * v l = v j * v i := by
                    rw [Finset.sum_eq_single j]
                    · rw [Finset.sum_eq_single i]
                      · simp
                      · intro l _ hli; simp [hli]
                      · intro hi; exact absurd (Finset.mem_univ i) hi
                    · intro k _ hkj
                      have : ∑ l : Fin n, (if k = j ∧ l = i then (1 : ℝ) else 0) * v l = 0 :=
                        Finset.sum_eq_zero fun l _ => by simp [hkj]
                      rw [this, mul_zero]
                    · intro hj; exact absurd (Finset.mem_univ j) hj
                  rw [ha, hb]; ring
                rw [h1, h2]
              rw [hq]
              have hne : ∃ k : Fin n, v k ≠ 0 := Function.ne_iff.mp hv
              rcases hne with ⟨k, hk⟩
              have hsum_pos : 0 < ∑ l : Fin n, (v l) ^ 2 :=
                Finset.sum_pos' (fun l _ => sq_nonneg (v l)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
              have hsum_ge : (v i) ^ 2 + (v j) ^ 2 ≤ ∑ l : Fin n, (v l) ^ 2 := by
                have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun l _ _ => sq_nonneg (v l))
                rw [Finset.sum_pair hij] at this
                exact this
              nlinarith [sq_nonneg (v i + v j)]
          have hc := hcomm ((2 : ℝ) • 1 + E) hE_pd
          have hcE : g.1 * E = E * g.1 := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.one_mul] at hc
            exact add_left_cancel hc
          have hij_eq := congrFun (congrFun hcE i) j
          simp only [Matrix.mul_apply, E, Matrix.add_apply, eMat] at hij_eq
          have hL : ∑ k : Fin n, g.1 i k *
              ((if k = i ∧ j = j then (1 : ℝ) else 0) +
               (if k = j ∧ j = i then 1 else 0)) = g.1 i i := by
            rw [Finset.sum_eq_single i]
            · simp [Ne.symm hij]
            · intro k _ hki; simp [hki, Ne.symm hij]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hR : ∑ k : Fin n,
              ((if i = i ∧ k = j then (1 : ℝ) else 0) +
               (if i = j ∧ k = i then 1 else 0)) * g.1 k j = g.1 j j := by
            rw [Finset.sum_eq_single j]
            · simp [hij]
            · intro k _ hkj; simp [hkj, hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          simp only [true_and, and_true] at hij_eq hL hR
          rw [hL, hR] at hij_eq
          exact hij_eq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · left; exact Subsingleton.elim g 1
      · let i0 : Fin n := ⟨0, hn⟩
        have hsq : (g.1 i0 i0) ^ 2 = 1 := by
          have h00 := congrFun (congrFun hgg i0) i0
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
          rw [Finset.sum_eq_single i0] at h00
          · linarith [sq (g.1 i0 i0)]
          · intro k _ hki; rw [hdiag i0 k (Ne.symm hki), zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i0) hi
        have hpm : g.1 i0 i0 = 1 ∨ g.1 i0 i0 = -1 := sq_eq_one_iff.mp hsq
        rcases hpm with h1 | hm1
        · left
          apply Units.ext
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq, hscal i i0, h1]
          · simp [Matrix.one_apply_ne hij, hdiag i j hij]
        · right
          apply Units.ext
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq, hscal i i0, hm1]
          · simp [Matrix.one_apply_ne hij, hdiag i j hij]
    · rintro (rfl | rfl) X _
      · simp
      · simp

/-! ### Part 3: Complex Hermitian Positive Definite Matrices -/

private lemma c_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma part3 (n : Nat) :
    (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ),
      IsHermPosDefC X ↔ IsHermPosDefC (g.1 * X * g.1ᴴ)) ∧
    (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = X) ↔
        ∃ u : ℂ, Complex.normSq u = 1 ∧ g.1 = u • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X ↔ IsHermPosDefC Xᵀ) ∧
    (2 ≤ n → ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = Xᵀ) := by
  have hconj : ∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ),
      IsHermPosDefC X → IsHermPosDefC (g.1 * X * g.1ᴴ) := by
    intro g X ⟨hHerm, hpos⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHerm.eq, Matrix.mul_assoc]
    · have hgv : g.1ᴴ *ᵥ v ≠ 0 := by
        intro h0
        apply hv
        have h1 : (g⁻¹.1)ᴴ *ᵥ (g.1ᴴ *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Units.mul_inv,
          Matrix.conjTranspose_one, Matrix.one_mulVec] at h1
        exact h1
      have heq : star v ⬝ᵥ (g.1 * X * g.1ᴴ) *ᵥ v = star (g.1ᴴ *ᵥ v) ⬝ᵥ X *ᵥ (g.1ᴴ *ᵥ v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        congr 1
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [heq]; exact hpos (g.1ᴴ *ᵥ v) hgv
  have h1_pd : IsHermPosDefC (1 : Matrix (Fin n) (Fin n) ℂ) := by
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    have hq : (star v ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v).re =
        ∑ k : Fin n, Complex.normSq (v k) := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, c_re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp
    rw [hq]
    rcases Function.ne_iff.mp hv with ⟨k, hk⟩
    exact Finset.sum_pos' (fun l _ => Complex.normSq_nonneg (v l))
      ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
  have hEii_pd : ∀ i : Fin n, IsHermPosDefC ((1 : Matrix (Fin n) (Fin n) ℂ) +
      eMat i i 1) := by
    intro i
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
      congr 1
      ext a b
      simp only [Matrix.conjTranspose_apply, eMat]
      by_cases h : a = i ∧ b = i
      · simp [h.1, h.2]
      · have h' : ¬ (b = i ∧ a = i) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
        simp [h, h']
    · have hq : (star v ⬝ᵥ (1 + eMat i i (1 : ℂ)) *ᵥ v).re =
          (∑ k : Fin n, Complex.normSq (v k)) + Complex.normSq (v i) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
        congr 1
        · simp only [dotProduct, Pi.star_apply, c_re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
        · simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat, c_re_sum]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [and_self, if_true, one_mul]
              rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
            · intro k _ hki; simp [hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hki
            have : ∑ l : Fin n, (if k = i ∧ l = i then (1 : ℂ) else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hki]
            rw [this, mul_zero, Complex.zero_re]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hq]
      rcases Function.ne_iff.mp hv with ⟨k, hk⟩
      have hpos : 0 < ∑ l : Fin n, Complex.normSq (v l) :=
        Finset.sum_pos' (fun l _ => Complex.normSq_nonneg (v l))
          ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
      linarith [Complex.normSq_nonneg (v i)]
  have hEij_pd : ∀ (i j : Fin n) (hij : i ≠ j) (w : ℂ), Complex.normSq w = 1 →
      IsHermPosDefC ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (eMat i j w + eMat j i (star w))) := by
    intro i j hij w hw
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, eMat, star_add, star_smul]
      by_cases hab : a = b
      · subst hab
        have h1 : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        have h2 : ¬ (a = j ∧ a = i) := fun ⟨h1, h2⟩ => hij (h2.symm.trans h1)
        simp [h1, h2]
      · simp only [hab, Ne.symm hab, if_false, smul_zero, zero_add]
        by_cases h1 : b = i ∧ a = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij]
        · by_cases h2 : b = j ∧ a = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij]
          · have h1' : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
            have h2' : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
            simp [h1, h2, h1', h2']
    · have hq : (star v ⬝ᵥ ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          (eMat i j w + eMat j i (star w))) *ᵥ v).re =
          2 * (∑ k : Fin n, Complex.normSq (v k)) + 2 * (star (v i) * w * v j).re := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
          Complex.add_re]
        have h0 : ((2 : ℂ) * (star v ⬝ᵥ v)).re = 2 * ∑ k : Fin n, Complex.normSq (v k) := by
          rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
          congr 1
          simp only [dotProduct, Pi.star_apply, c_re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
        have h2 : (star v ⬝ᵥ (eMat i j w) *ᵥ v).re =
            (star (v i) * w * v j).re := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [mul_assoc]
            · intro l _ hlj; simp [hlj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hki
            have : ∑ l : Fin n, (if k = i ∧ l = j then w else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hki]
            rw [this, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have h3 : (star v ⬝ᵥ (eMat j i (star w)) *ᵥ v).re =
            (star (v i) * w * v j).re := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp only [and_self, if_true]
              have hstar : star (star (v i) * w * v j) = star (v j) * (star w * v i) := by
                simp only [star_mul', star_star]; ring
              rw [← hstar, Complex.star_def, Complex.conj_re]
            · intro l _ hli; simp [hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hkj
            have : ∑ l : Fin n, (if k = j ∧ l = i then star w else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hkj]
            rw [this, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [h0, h2, h3]; ring
      rw [hq]
      rcases Function.ne_iff.mp hv with ⟨k, hk⟩
      have hsum_pos : 0 < ∑ l : Fin n, Complex.normSq (v l) :=
        Finset.sum_pos' (fun l _ => Complex.normSq_nonneg (v l))
          ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
      have hsum_ge : Complex.normSq (v i) + Complex.normSq (v j) ≤
          ∑ l : Fin n, Complex.normSq (v l) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun l _ _ => Complex.normSq_nonneg (v l))
        rwa [Finset.sum_pair hij] at this
      have hsq : 0 ≤ Complex.normSq (v i + w * v j) := Complex.normSq_nonneg _
      have hexp : Complex.normSq (v i + w * v j) =
          Complex.normSq (v i) + Complex.normSq (v j) + 2 * (star (v i) * w * v j).re := by
        have h1 : Complex.normSq (w * v j) = Complex.normSq (v j) := by
          rw [map_mul, hw, one_mul]
        rw [Complex.normSq_add, h1]
        have h2 : (v i * star (w * v j)).re = (star (v i) * w * v j).re := by
          have : star (star (v i) * w * v j) = v i * star (w * v j) := by
            simp only [star_mul', star_star, mul_assoc, mul_comm]
          rw [← this, Complex.star_def, Complex.conj_re]
        rw [← Complex.star_def]
        linarith
      linarith
  refine ⟨fun g X => ⟨hconj g X, fun h => ?_⟩, fun g => ?_, fun X => ?_, fun hn => ?_⟩
  · have h1 := hconj g⁻¹ (g.1 * X * g.1ᴴ) h
    have heq : g⁻¹.1 * (g.1 * X * g.1ᴴ) * (g⁻¹.1)ᴴ = X := by
      calc g⁻¹.1 * (g.1 * X * g.1ᴴ) * (g⁻¹.1)ᴴ
          = (g⁻¹.1 * g.1) * X * (g.1ᴴ * (g⁻¹.1)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹.1 * g.1) * X * (g⁻¹.1 * g.1)ᴴ := by rw [Matrix.conjTranspose_mul]
        _ = 1 * X * 1ᴴ := by rw [Units.inv_mul]
        _ = X := by simp
    rwa [heq] at h1
  · constructor
    · intro hfix
      have hgg : g.1 * g.1ᴴ = 1 := by simpa using hfix 1 h1_pd
      have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X = X * g.1 := by
        intro X hX
        have h1 := hfix X hX
        have hghg : g.1ᴴ * g.1 = 1 := by
          have hgh : g.1ᴴ = g⁻¹.1 := by
            calc g.1ᴴ = (g⁻¹.1 * g.1) * g.1ᴴ := by rw [Units.inv_mul, Matrix.one_mul]
              _ = g⁻¹.1 * (g.1 * g.1ᴴ) := by rw [Matrix.mul_assoc]
              _ = g⁻¹.1 := by rw [hgg, Matrix.mul_one]
          rw [hgh, Units.inv_mul]
        calc g.1 * X = g.1 * X * (g.1ᴴ * g.1) := by rw [hghg, Matrix.mul_one]
          _ = (g.1 * X * g.1ᴴ) * g.1 := by simp only [Matrix.mul_assoc]
          _ = X * g.1 := by rw [h1]
      have hdiag : ∀ i j : Fin n, i ≠ j → g.1 i j = 0 := by
        intro i j hij
        have hc := hcomm (1 + eMat j j 1) (hEii_pd j)
        have hcE : g.1 * eMat j j 1 = eMat j j 1 * g.1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at hc
          exact add_left_cancel hc
        have hij_eq := congrFun (congrFun hcE i) j
        simp only [Matrix.mul_apply, eMat] at hij_eq
        rw [Finset.sum_eq_single j] at hij_eq
        · rw [Finset.sum_eq_single j] at hij_eq
          · simp [hij] at hij_eq; exact hij_eq
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hscal : ∀ i j : Fin n, g.1 i i = g.1 j j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        · let E := eMat i j (1 : ℂ) + eMat j i (star (1 : ℂ))
          have hc := hcomm ((2 : ℂ) • 1 + E) (hEij_pd i j hij 1 (by simp))
          have hcE : g.1 * E = E * g.1 := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.one_mul] at hc
            exact add_left_cancel hc
          have hij_eq := congrFun (congrFun hcE i) j
          simp only [Matrix.mul_apply, E, Matrix.add_apply, eMat, star_one] at hij_eq
          have hL : ∑ k : Fin n, g.1 i k *
              ((if k = i ∧ j = j then (1 : ℂ) else 0) +
               (if k = j ∧ j = i then 1 else 0)) = g.1 i i := by
            rw [Finset.sum_eq_single i]
            · simp [Ne.symm hij]
            · intro k _ hki; simp [hki, Ne.symm hij]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hR : ∑ k : Fin n,
              ((if i = i ∧ k = j then (1 : ℂ) else 0) +
               (if i = j ∧ k = i then 1 else 0)) * g.1 k j = g.1 j j := by
            rw [Finset.sum_eq_single j]
            · simp [hij]
            · intro k _ hkj; simp [hkj, hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          simp only [true_and, and_true] at hij_eq hL hR
          rw [hL, hR] at hij_eq
          exact hij_eq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, by simp, Subsingleton.elim _ _⟩
      · let i0 : Fin n := ⟨0, hn⟩
        refine ⟨g.1 i0 i0, ?_, ?_⟩
        · have h00 := congrFun (congrFun hgg i0) i0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
          rw [Finset.sum_eq_single i0] at h00
          · have hre := congrArg Complex.re h00
            rw [Complex.star_def, Complex.mul_conj] at hre
            simpa using hre
          · intro k _ hki; rw [hdiag i0 k (Ne.symm hki), zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i0) hi
        · ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq, hscal i i0]
          · simp [Matrix.one_apply_ne hij, hdiag i j hij]
    · rintro ⟨u, hu, hgu⟩ X _
      rw [hgu, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have hmul : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj, hu]; simp
      rw [mul_comm, hmul, one_smul]
  · have htr : ∀ Y : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC Y → IsHermPosDefC Yᵀ := by
      intro Y ⟨hHerm, hpos⟩
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian]
        ext i j
        have := congrFun (congrFun hHerm.eq j) i
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
      · have hsv : star v ≠ 0 := by
          intro h0; apply hv
          have := congrArg star h0; simpa using this
        have hq := hpos (star v) hsv
        have heq : (star v ⬝ᵥ Yᵀ *ᵥ v).re = (star (star v) ⬝ᵥ Y *ᵥ star v).re := by
          have h1 : star (star v ⬝ᵥ Yᵀ *ᵥ v) = star (star v) ⬝ᵥ Y *ᵥ star v := by
            simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.transpose_apply,
              star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            have hY : star (Y y x) = Y x y := congrFun (congrFun hHerm.eq x) y
            rw [hY, mul_comm]
          rw [← h1, Complex.star_def, Complex.conj_re]
        rw [heq]; exact hq
    exact ⟨htr X, fun h => by simpa using htr Xᵀ h⟩
  · rintro ⟨g, hfix⟩
    have hgg : g.1 * g.1ᴴ = 1 := by simpa using hfix 1 h1_pd
    have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X = Xᵀ * g.1 := by
      intro X hX
      have h1 := hfix X hX
      have hghg : g.1ᴴ * g.1 = 1 := by
        have hgh : g.1ᴴ = g⁻¹.1 := by
          calc g.1ᴴ = (g⁻¹.1 * g.1) * g.1ᴴ := by rw [Units.inv_mul, Matrix.one_mul]
            _ = g⁻¹.1 * (g.1 * g.1ᴴ) := by rw [Matrix.mul_assoc]
            _ = g⁻¹.1 := by rw [hgg, Matrix.mul_one]
        rw [hgh, Units.inv_mul]
      calc g.1 * X = g.1 * X * (g.1ᴴ * g.1) := by rw [hghg, Matrix.mul_one]
        _ = (g.1 * X * g.1ᴴ) * g.1 := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * g.1 := by rw [h1]
    have hdiag : ∀ i j : Fin n, i ≠ j → g.1 i j = 0 := by
      intro i j hij
      have hc := hcomm (1 + eMat j j 1) (hEii_pd j)
      have htrE : (1 + eMat j j (1 : ℂ))ᵀ = 1 + eMat j j 1 := by
        rw [Matrix.transpose_add, Matrix.transpose_one]
        congr 1
        ext a b; simp [eMat, and_comm]
      rw [htrE] at hc
      have hcE : g.1 * eMat j j 1 = eMat j j 1 * g.1 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at hc
        exact add_left_cancel hc
      have hij_eq := congrFun (congrFun hcE i) j
      simp only [Matrix.mul_apply, eMat] at hij_eq
      rw [Finset.sum_eq_single j] at hij_eq
      · rw [Finset.sum_eq_single j] at hij_eq
        · simp [hij] at hij_eq; exact hij_eq
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    -- Use E1 = E_{01} + E_{10} to get g 0 0 = g 1 1.
    have h00_11 : g.1 i0 i0 = g.1 i1 i1 := by
      let E := eMat i0 i1 (1 : ℂ) + eMat i1 i0 (star (1 : ℂ))
      have hc := hcomm ((2 : ℂ) • 1 + E) (hEij_pd i0 i1 h01 1 (by simp))
      have htrE : ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + E)ᵀ = (2 : ℂ) • 1 + E := by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          E, eMat, star_one]
        by_cases hab : a = b
        · subst hab; simp [and_comm]
        · simp [hab, Ne.symm hab, and_comm, add_comm]
      rw [htrE] at hc
      have hcE : g.1 * E = E * g.1 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul] at hc
        exact add_left_cancel hc
      have h := congrFun (congrFun hcE i0) i1
      simp only [Matrix.mul_apply, E, Matrix.add_apply, eMat,
        Matrix.of_apply, star_one] at h
      have hL : ∑ k : Fin n, g.1 i0 k *
          ((if k = i0 ∧ i1 = i1 then (1 : ℂ) else 0) +
           (if k = i1 ∧ i1 = i0 then 1 else 0)) = g.1 i0 i0 := by
        rw [Finset.sum_eq_single i0]
        · simp [h01.symm]
        · intro k _ hki; simp [hki, h01.symm]
        · intro hi; exact absurd (Finset.mem_univ i0) hi
      have hR : ∑ k : Fin n,
          ((if i0 = i0 ∧ k = i1 then (1 : ℂ) else 0) +
           (if i0 = i1 ∧ k = i0 then 1 else 0)) * g.1 k i1 = g.1 i1 i1 := by
        rw [Finset.sum_eq_single i1]
        · simp [h01]
        · intro k _ hkj; simp [hkj, h01]
        · intro hj; exact absurd (Finset.mem_univ i1) hj
      simp only [true_and, and_true] at h hL hR
      rw [hL, hR] at h; exact h
    -- Use E_I = I • E_{01} - I • E_{10} whose transpose is -E_I.
    let EI := eMat i0 i1 Complex.I +
      eMat i1 i0 (star Complex.I)
    have hcI := hcomm ((2 : ℂ) • 1 + EI) (hEij_pd i0 i1 h01 Complex.I (by simp))
    have htrEI : ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + EI)ᵀ = (2 : ℂ) • 1 + (-EI) := by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.neg_apply, EI, eMat, Complex.star_def,
        Complex.conj_I]
      by_cases hab : a = b
      · subst hab
        have h1 : ¬ (a = i0 ∧ a = i1) := fun ⟨h1, h2⟩ => h01 (h1.symm.trans h2)
        have h2 : ¬ (a = i1 ∧ a = i0) := fun ⟨h1, h2⟩ => h01 (h2.symm.trans h1)
        simp [h1, h2]
      · simp only [hab, Ne.symm hab, if_false, smul_zero, zero_add]
        by_cases h1 : b = i0 ∧ a = i1
        · rcases h1 with ⟨rfl, rfl⟩; simp [h01, h01.symm]
        · by_cases h2 : b = i1 ∧ a = i0
          · rcases h2 with ⟨rfl, rfl⟩; simp [h01, h01.symm]
          · have h1' : ¬ (a = i0 ∧ b = i1) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
            have h2' : ¬ (a = i1 ∧ b = i0) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
            simp [h1, h2, h1', h2']
    rw [htrEI] at hcI
    have hcEI : g.1 * EI = (-EI) * g.1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul] at hcI
      exact add_left_cancel hcI
    have h01_eq := congrFun (congrFun hcEI i0) i1
    simp only [Matrix.mul_apply, Matrix.neg_apply, EI, Matrix.add_apply, eMat,
      Matrix.of_apply, Complex.star_def, Complex.conj_I] at h01_eq
    have hL : ∑ k : Fin n, g.1 i0 k *
        ((if k = i0 ∧ i1 = i1 then Complex.I else 0) +
         (if k = i1 ∧ i1 = i0 then -Complex.I else 0)) = g.1 i0 i0 * Complex.I := by
      rw [Finset.sum_eq_single i0]
      · simp [h01.symm]
      · intro k _ hki; simp [hki, h01.symm]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hR : ∑ k : Fin n,
        -((if i0 = i0 ∧ k = i1 then Complex.I else 0) +
          (if i0 = i1 ∧ k = i0 then -Complex.I else 0)) * g.1 k i1 = -(Complex.I * g.1 i1 i1) := by
      rw [Finset.sum_eq_single i1]
      · simp [h01]
      · intro k _ hkj; simp [hkj, h01]
      · intro hj; exact absurd (Finset.mem_univ i1) hj
    simp only [true_and, and_true] at h01_eq hL hR
    rw [hL, hR, ← h00_11] at h01_eq
    have hg00 : g.1 i0 i0 = 0 := by
      have h2 : (2 : ℂ) * (g.1 i0 i0 * Complex.I) = 0 := by
        calc (2 : ℂ) * (g.1 i0 i0 * Complex.I)
            = g.1 i0 i0 * Complex.I + g.1 i0 i0 * Complex.I := by ring
          _ = g.1 i0 i0 * Complex.I + -(Complex.I * g.1 i0 i0) := by rw [← h01_eq]
          _ = 0 := by ring
      have h3 : g.1 i0 i0 * Complex.I = 0 :=
        (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact (mul_eq_zero.mp h3).resolve_right Complex.I_ne_zero
    have h00 := congrFun (congrFun hgg i0) i0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    rw [Finset.sum_eq_single i0] at h00
    · rw [hg00, zero_mul] at h00
      exact zero_ne_one h00
    · intro k _ hki; rw [hdiag i0 k (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i0) hi

/-! ### Part 4: Quaternionic Hermitian Positive Definite Matrices -/

private lemma q_add_re (a b : Quaternion ℝ) : (a + b).re = a.re + b.re := rfl
private lemma q_zero_re : (0 : Quaternion ℝ).re = 0 := rfl
private lemma q_star_re (a : Quaternion ℝ) : (star a).re = a.re := by
  have h := QuaternionAlgebra.re_star (c₁ := (-1 : ℝ)) (c₂ := (0 : ℝ)) (c₃ := (-1 : ℝ)) a
  exact h.trans (by ring)

private lemma q_star_imI (a : Quaternion ℝ) : (star a).imI = -a.imI := rfl
private lemma q_star_imJ (a : Quaternion ℝ) : (star a).imJ = -a.imJ := rfl
private lemma q_star_imK (a : Quaternion ℝ) : (star a).imK = -a.imK := rfl

private lemma q_star_add (a b : Quaternion ℝ) : star (a + b) = star a + star b := by
  ext
  · rw [q_star_re, q_add_re, q_add_re, q_star_re, q_star_re]
  · change -(a.imI + b.imI) = -a.imI + -b.imI; ring
  · change -(a.imJ + b.imJ) = -a.imJ + -b.imJ; ring
  · change -(a.imK + b.imK) = -a.imK + -b.imK; ring

private lemma q_star_neg (a : Quaternion ℝ) : star (-a) = -star a := by
  ext
  · rw [q_star_re]; change -a.re = -(star a).re; rw [q_star_re]
  · rfl
  · rfl
  · rfl

private lemma q_star_one : star (1 : Quaternion ℝ) = 1 := by
  ext
  · exact q_star_re 1
  · exact neg_zero
  · exact neg_zero
  · exact neg_zero

private lemma q_star_zero : star (0 : Quaternion ℝ) = 0 := by
  ext
  · exact q_star_re 0
  · exact neg_zero
  · exact neg_zero
  · exact neg_zero

private lemma q_star_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact q_star_zero
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, q_star_add, ih]

private lemma q_re_mul (a b : Quaternion ℝ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  have h := QuaternionAlgebra.re_mul (c₁ := (-1 : ℝ)) (c₂ := (0 : ℝ)) (c₃ := (-1 : ℝ)) a b
  exact h.trans (by ring)

private lemma q_imI_mul (a b : Quaternion ℝ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  have h := QuaternionAlgebra.imI_mul (c₁ := (-1 : ℝ)) (c₂ := (0 : ℝ)) (c₃ := (-1 : ℝ)) a b
  exact h.trans (by ring)

private lemma q_imJ_mul (a b : Quaternion ℝ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  have h := QuaternionAlgebra.imJ_mul (c₁ := (-1 : ℝ)) (c₂ := (0 : ℝ)) (c₃ := (-1 : ℝ)) a b
  exact h.trans (by ring)

private lemma q_imK_mul (a b : Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  have h := QuaternionAlgebra.imK_mul (c₁ := (-1 : ℝ)) (c₂ := (0 : ℝ)) (c₃ := (-1 : ℝ)) a b
  exact h.trans (by ring)

private lemma quat_star_mul_re (q : Quaternion ℝ) :
    (star q * q).re = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [q_re_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]
  ring

private lemma quat_star_mul_re_nonneg (q : Quaternion ℝ) : 0 ≤ (star q * q).re := by
  rw [quat_star_mul_re]; positivity

private lemma quat_star_mul_re_pos {q : Quaternion ℝ} (hq : q ≠ 0) : 0 < (star q * q).re := by
  rw [quat_star_mul_re]
  by_contra hle
  push_neg at hle
  have h1 : q.re = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h2 : q.imI = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h3 : q.imJ = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h4 : q.imK = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  apply hq
  ext <;> simp [h1, h2, h3, h4] <;> rfl

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => exact q_zero_re
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, q_add_re, ih]

private lemma part4 (n : Nat) :
    (∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
        (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)),
      IsHermPosDefH X ↔ IsHermPosDefH (g.1 * X * g.1ᴴ)) ∧
    (2 ≤ n → ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ),
      (∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ), IsHermPosDefH X → g.1 * X * g.1ᴴ = X) ↔
        g = 1 ∨ g = -1) := by
  have hconj : ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
      (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)),
      IsHermPosDefH X → IsHermPosDefH (g.1 * X * g.1ᴴ) := by
    intro g X ⟨hHerm, hpos⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHerm.eq, Matrix.mul_assoc]
    · have hgv : g.1ᴴ *ᵥ v ≠ 0 := by
        intro h0
        apply hv
        have hmul : (g⁻¹.1)ᴴ * g.1ᴴ = 1 := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          have h1 : ∑ k : Fin n, star (g⁻¹.1 k i) * star (g.1 j k) =
              star (∑ k : Fin n, g.1 j k * g⁻¹.1 k i) := by
            rw [q_star_sum]; refine Finset.sum_congr rfl fun k _ => (star_mul _ _).symm
          rw [h1]
          have h2 : ∑ k : Fin n, g.1 j k * g⁻¹.1 k i = (g.1 * g⁻¹.1) j i := rfl
          rw [h2, Units.mul_inv]
          by_cases hij : i = j
          · subst hij; rw [Matrix.one_apply_eq, q_star_one]
          · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij, q_star_zero]
        have h1 : (g⁻¹.1)ᴴ *ᵥ (g.1ᴴ *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
        exact h1
      have heq : star v ⬝ᵥ (g.1 * X * g.1ᴴ) *ᵥ v = star (g.1ᴴ *ᵥ v) ⬝ᵥ X *ᵥ (g.1ᴴ *ᵥ v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        congr 1
        funext j
        simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec,
          Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
      rw [heq]; exact hpos (g.1ᴴ *ᵥ v) hgv
  have h1_pd : IsHermPosDefH (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    have hq : (star v ⬝ᵥ (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) *ᵥ v).re =
        ∑ k : Fin n, (star (v k) * v k).re := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, quat_re_sum]
    rw [hq]
    rcases Function.ne_iff.mp hv with ⟨k, hk⟩
    exact Finset.sum_pos' (fun l _ => quat_star_mul_re_nonneg (v l))
      ⟨k, Finset.mem_univ k, quat_star_mul_re_pos hk⟩
  have hEii_pd : ∀ i : Fin n, IsHermPosDefH ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) +
      eMat i i 1) := by
    intro i
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply, q_star_add]
      congr 1
      · by_cases hab : a = b
        · subst hab; rw [Matrix.one_apply_eq, q_star_one]
        · rw [Matrix.one_apply_ne (Ne.symm hab), Matrix.one_apply_ne hab, q_star_zero]
      · simp only [eMat]
        by_cases h : a = i ∧ b = i
        · simp [h.1, h.2, q_star_one]
        · have h' : ¬ (b = i ∧ a = i) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
          simp [h, h', q_star_zero]
    · have hq : (star v ⬝ᵥ (1 + eMat i i (1 : Quaternion ℝ)) *ᵥ v).re =
          (∑ k : Fin n, (star (v k) * v k).re) + (star (v i) * v i).re := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, q_add_re]
        congr 1
        · simp only [dotProduct, Pi.star_apply, quat_re_sum]
        · simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat, quat_re_sum]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hki
            have : ∑ l : Fin n, (if k = i ∧ l = i then (1 : Quaternion ℝ) else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hki]
            rw [this, mul_zero]; exact q_zero_re
          · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hq]
      rcases Function.ne_iff.mp hv with ⟨k, hk⟩
      have hpos : 0 < ∑ l : Fin n, (star (v l) * v l).re :=
        Finset.sum_pos' (fun l _ => quat_star_mul_re_nonneg (v l))
          ⟨k, Finset.mem_univ k, quat_star_mul_re_pos hk⟩
      linarith [quat_star_mul_re_nonneg (v i)]
  have hEij_pd : ∀ (i j : Fin n) (hij : i ≠ j) (w : Quaternion ℝ), star w * w = 1 →
      IsHermPosDefH (((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) + 1) +
        (eMat i j w + eMat j i (star w))) := by
    intro i j hij w hw
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, q_star_add, q_star_add, q_star_add]
      congr 1
      · by_cases hab : a = b
        · subst hab; rw [Matrix.one_apply_eq, q_star_one]
        · rw [Matrix.one_apply_ne (Ne.symm hab), Matrix.one_apply_ne hab, q_star_zero]
      · simp only [eMat]
        by_cases h1 : b = i ∧ a = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij, q_star_zero]
        · by_cases h2 : b = j ∧ a = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij, q_star_zero]
          · have h1' : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
            have h2' : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
            simp [h1, h2, h1', h2', q_star_zero]
    · have hq : (star v ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) + 1) +
          (eMat i j w + eMat j i (star w))) *ᵥ v).re =
          2 * (∑ k : Fin n, (star (v k) * v k).re) + 2 * (star (v i) * w * v j).re := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_add, dotProduct_add, q_add_re, q_add_re, q_add_re]
        have h0 : (star v ⬝ᵥ v).re = ∑ k : Fin n, (star (v k) * v k).re := by
          simp only [dotProduct, Pi.star_apply, quat_re_sum]
        have h2 : (star v ⬝ᵥ (eMat i j w) *ᵥ v).re =
            (star (v i) * w * v j).re := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [mul_assoc]
            · intro l _ hlj; simp [hlj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hki
            have : ∑ l : Fin n, (if k = i ∧ l = j then w else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hki]
            rw [this, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have h3 : (star v ⬝ᵥ (eMat j i (star w)) *ᵥ v).re =
            (star (v i) * w * v j).re := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, eMat]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp only [and_self, if_true]
              have hstar : star (star (v i) * w * v j) = star (v j) * (star w * v i) := by
                simp only [star_mul, star_star, mul_assoc]
              rw [← hstar, q_star_re]
            · intro l _ hli; simp [hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hkj
            have : ∑ l : Fin n, (if k = j ∧ l = i then star w else 0) * v l = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [hkj]
            rw [this, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [h0, h2, h3]; ring
      rw [hq]
      rcases Function.ne_iff.mp hv with ⟨k, hk⟩
      have hsum_pos : 0 < ∑ l : Fin n, (star (v l) * v l).re :=
        Finset.sum_pos' (fun l _ => quat_star_mul_re_nonneg (v l))
          ⟨k, Finset.mem_univ k, quat_star_mul_re_pos hk⟩
      have hsum_ge : (star (v i) * v i).re + (star (v j) * v j).re ≤
          ∑ l : Fin n, (star (v l) * v l).re := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun l _ _ => quat_star_mul_re_nonneg (v l))
        rwa [Finset.sum_pair hij] at this
      have hsq : 0 ≤ (star (v i + w * v j) * (v i + w * v j)).re := quat_star_mul_re_nonneg _
      have hexp : (star (v i + w * v j) * (v i + w * v j)).re =
          (star (v i) * v i).re + (star (v j) * v j).re + 2 * (star (v i) * w * v j).re := by
        have h1 : star (v i + w * v j) * (v i + w * v j) =
            star (v i) * v i + star (v i) * w * v j +
            star (star (v i) * w * v j) + star (v j) * v j := by
          have hstar : star (star (v i) * w * v j) = star (v j) * star w * v i := by
            simp only [star_mul, star_star, mul_assoc]
          have hww : star (v j) * star w * (w * v j) = star (v j) * v j := by
            calc star (v j) * star w * (w * v j)
                = star (v j) * (star w * w) * v j := by simp only [mul_assoc]
              _ = star (v j) * 1 * v j := by rw [hw]
              _ = star (v j) * v j := by simp
          have hsa : star (v i + w * v j) = star (v i) + star (w * v j) := q_star_add _ _
          rw [hsa, star_mul, mul_add, add_mul, add_mul, hstar, hww]
          simp only [mul_assoc]
          abel
        rw [h1, q_add_re, q_add_re, q_add_re, q_star_re]
        ring
      linarith
  refine ⟨fun g X => ⟨hconj g X, fun h => ?_⟩, fun hn g => ?_⟩
  · have h1 := hconj g⁻¹ (g.1 * X * g.1ᴴ) h
    have heq : g⁻¹.1 * (g.1 * X * g.1ᴴ) * (g⁻¹.1)ᴴ = X := by
      calc g⁻¹.1 * (g.1 * X * g.1ᴴ) * (g⁻¹.1)ᴴ
          = (g⁻¹.1 * g.1) * X * (g.1ᴴ * (g⁻¹.1)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹.1 * g.1) * X * (g⁻¹.1 * g.1)ᴴ := by rw [Matrix.conjTranspose_mul]
        _ = 1 * X * 1ᴴ := by rw [Units.inv_mul]
        _ = X := by simp
    rwa [heq] at h1
  · constructor
    · intro hfix
      have hgg : g.1 * g.1ᴴ = 1 := by simpa using hfix 1 h1_pd
      have hcomm : ∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ),
          IsHermPosDefH X → g.1 * X = X * g.1 := by
        intro X hX
        have h1 := hfix X hX
        have hghg : g.1ᴴ * g.1 = 1 := by
          have : g.1ᴴ = g⁻¹.1 := by
            calc g.1ᴴ = (g⁻¹.1 * g.1) * g.1ᴴ := by rw [Units.inv_mul, Matrix.one_mul]
              _ = g⁻¹.1 * (g.1 * g.1ᴴ) := by rw [Matrix.mul_assoc]
              _ = g⁻¹.1 := by rw [hgg, Matrix.mul_one]
          rw [this, Units.inv_mul]
        calc g.1 * X = g.1 * X * (g.1ᴴ * g.1) := by rw [hghg, Matrix.mul_one]
          _ = (g.1 * X * g.1ᴴ) * g.1 := by simp only [Matrix.mul_assoc]
          _ = X * g.1 := by rw [h1]
      have hdiag : ∀ i j : Fin n, i ≠ j → g.1 i j = 0 := by
        intro i j hij
        have hc := hcomm (1 + eMat j j 1) (hEii_pd j)
        have hcE : g.1 * eMat j j 1 = eMat j j 1 * g.1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at hc
          exact add_left_cancel hc
        have hij_eq := congrFun (congrFun hcE i) j
        simp only [Matrix.mul_apply, eMat] at hij_eq
        rw [Finset.sum_eq_single j] at hij_eq
        · rw [Finset.sum_eq_single j] at hij_eq
          · simp [hij] at hij_eq; exact hij_eq
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hcomm_w : ∀ (i j : Fin n) (hij : i ≠ j) (w : Quaternion ℝ), star w * w = 1 →
          g.1 i i * w = w * g.1 j j := by
        intro i j hij w hw
        let E := eMat i j w + eMat j i (star w)
        have hc := hcomm (((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) + 1) + E)
          (hEij_pd i j hij w hw)
        have hcE : g.1 * E = E * g.1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul] at hc
          exact add_left_cancel hc
        have h := congrFun (congrFun hcE i) j
        simp only [Matrix.mul_apply, E, Matrix.add_apply, eMat] at h
        have hL : ∑ k : Fin n, g.1 i k *
            ((if k = i ∧ j = j then w else 0) +
             (if k = j ∧ j = i then star w else 0)) = g.1 i i * w := by
          rw [Finset.sum_eq_single i]
          · simp [Ne.symm hij]
          · intro k _ hki; simp [hki, Ne.symm hij]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hR : ∑ k : Fin n,
            ((if i = i ∧ k = j then w else 0) +
             (if i = j ∧ k = i then star w else 0)) * g.1 k j = w * g.1 j j := by
          rw [Finset.sum_eq_single j]
          · simp [hij]
          · intro k _ hkj; simp [hkj, hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp only [true_and, and_true] at h hL hR
        rw [hL, hR] at h; exact h
      have hscal : ∀ i j : Fin n, g.1 i i = g.1 j j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        · simpa using hcomm_w i j hij 1 (by simp)
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by
        intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
      let q : Quaternion ℝ := g.1 i0 i0
      let qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      let qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      have hqI : q * qI = qI * q := by
        have hqI_u : star qI * qI = 1 := by
          ext
          · rw [q_re_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qI]; rfl
          · rw [q_imI_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qI]; rfl
          · rw [q_imJ_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qI]; rfl
          · rw [q_imK_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qI]; rfl
        have := hcomm_w i0 i1 h01 qI hqI_u
        rwa [← hscal i0 i1] at this
      have hqJ : q * qJ = qJ * q := by
        have hqJ_u : star qJ * qJ = 1 := by
          ext
          · rw [q_re_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qJ]; rfl
          · rw [q_imI_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qJ]; rfl
          · rw [q_imJ_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qJ]; rfl
          · rw [q_imK_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK]; norm_num [qJ]; rfl
        have := hcomm_w i0 i1 h01 qJ hqJ_u
        rwa [← hscal i0 i1] at this
      have himJ : q.imJ = 0 := by
        have h := congrArg QuaternionAlgebra.imK hqI
        rw [q_imK_mul, q_imK_mul] at h
        simp [qI] at h; linarith
      have himK : q.imK = 0 := by
        have h := congrArg QuaternionAlgebra.imJ hqI
        rw [q_imJ_mul, q_imJ_mul] at h
        simp [qI] at h; linarith
      have himI : q.imI = 0 := by
        have h := congrArg QuaternionAlgebra.imK hqJ
        rw [q_imK_mul, q_imK_mul] at h
        simp [qJ] at h; linarith
      have hq_sq : q.re ^ 2 = 1 := by
        have h00 := congrFun (congrFun hgg i0) i0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
        rw [Finset.sum_eq_single i0] at h00
        · have hre := congrArg QuaternionAlgebra.re h00
          change (q * star q).re = 1 at hre
          rw [q_re_mul, q_star_re, q_star_imI, q_star_imJ, q_star_imK, himI, himJ, himK] at hre
          linarith [sq q.re]
        · intro k _ hki; rw [hdiag i0 k (Ne.symm hki), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i0) hi
      rcases sq_eq_one_iff.mp hq_sq with h1 | hm1
      · left
        apply Units.ext
        refine Matrix.ext fun i j => ?_
        by_cases hij : i = j
        · subst hij
          rw [Units.val_one, Matrix.one_apply_eq, hscal i i0]
          change q = 1
          ext <;> simp [h1, himI, himJ, himK] <;> rfl
        · simp [Units.val_one, Matrix.one_apply_ne hij, hdiag i j hij]
      · right
        apply Units.ext
        refine Matrix.ext fun i j => ?_
        by_cases hij : i = j
        · subst hij
          rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, hscal i i0]
          change q = -1
          ext <;> simp [hm1, himI, himJ, himK] <;> rfl
        · simp [Units.val_neg, Units.val_one, Matrix.one_apply_ne hij, hdiag i j hij]
    · rintro (rfl | rfl) X _
      · simp
      · have hneg : (-1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))ᴴ = -1 := by
          refine Matrix.ext fun i j => ?_
          change star (-((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) j i)) =
            -((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)
          rw [q_star_neg]
          by_cases hij : i = j
          · subst hij; rw [Matrix.one_apply_eq, q_star_one]
          · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij, q_star_zero]
        rw [Units.val_neg, Units.val_one, hneg]
        simp

end OMA.S_mo_216368.Proof

theorem OMA.solution : type_of% @OMA.S_mo_216368.main :=
  ⟨OMA.S_mo_216368.Proof.part1,
   OMA.S_mo_216368.Proof.part2,
   OMA.S_mo_216368.Proof.part3,
   OMA.S_mo_216368.Proof.part4⟩
