import OMAStatements.S_arxiv_2303_03823
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2303_03823 PowerSeries

lemma dual {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) (j : ℕ) (hj : j ≤ r) :
    (((detRoots u)⁻¹ : Rˣ) : R) * wedgePower u j = wedgePower (fun i => (u i)⁻¹) (r - j) := by
  classical
  unfold wedgePower
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
  · intro S _; exact compl_compl S
  · intro S _; exact compl_compl S
  · intro S _
    have h : detRoots u = (∏ i ∈ S, u i) * ∏ i ∈ Sᶜ, u i := (Finset.prod_mul_prod_compl S u).symm
    have h2 : (detRoots u)⁻¹ * (∏ i ∈ S, u i) = ∏ i ∈ Sᶜ, (u i)⁻¹ := by
      rw [h, Finset.prod_inv_distrib, mul_inv_rev, inv_mul_cancel_right]
    have h3 := congrArg (Units.val) h2
    simpa only [Units.val_mul, Units.coe_prod] using h3

lemma zk {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) :
    zhaoApproximationTerm u = koszulClass u := by
  unfold zhaoApproximationTerm koszulClass
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => ((-1 : R) ^ j) * wedgePower (fun i => (u i)⁻¹) j)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have : r + 1 - 1 - j = r - j := by omega
  rw [this, ← dual u j (by omega)]
  ring

lemma kp {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) :
    koszulClass u = ∏ i : Fin r, (1 - (((u i)⁻¹ : Rˣ) : R)) := by
  classical
  have : ∀ i : Fin r, (1 - (((u i)⁻¹ : Rˣ) : R)) = -(((u i)⁻¹ : Rˣ) : R) + 1 := fun i => by ring
  simp only [this]
  rw [Finset.prod_add, Finset.sum_powerset]
  unfold koszulClass wedgePower
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.prod_neg, hS.2, Finset.prod_const_one, mul_one]

lemma cf {R : Type} [CommRing R] {r : ℕ} (q : Fin r → Rˣ) (j : ℕ) :
    coeff j (∏ i : Fin r, (1 + C (q i : R) * X)) = wedgePower q j := by
  classical
  have : ∀ i : Fin r, (1 + C (q i : R) * X) = C (q i : R) * X + 1 := fun i => add_comm _ _
  simp only [this]
  rw [Finset.prod_add, map_sum]
  unfold wedgePower
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
    coeff_C_mul_X_pow]
  simp only [eq_comm]

lemma inv1 {R : Type} [CommRing R] (x : R) :
    (1 + C x * X) * PowerSeries.mk (fun m => (-x) ^ m) = 1 := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

lemma l0 {R : Type} [CommRing R] {r : ℕ} (q : Fin r → Rˣ) :
    lambdaSeries q Fin.elim0 = ∏ i : Fin r, (1 + C (q i : R) * X) := by
  unfold lambdaSeries
  rw [Fin.prod_univ_zero, mul_one]

lemma la {R : Type} [CommRing R] {r b : ℕ} (q : Fin r → Rˣ) (v : Fin b → Rˣ) :
    lambdaSeries (Fin.append q v) v = lambdaSeries q Fin.elim0 := by
  rw [l0]
  unfold lambdaSeries
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [inv1, Finset.prod_const_one, mul_one]

end OMA_H_S

open OMA_H_S OMA.S_arxiv_2303_03823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_03823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ r u
    exact ⟨dual u, zk u, kp u⟩
  · intro R _ r b q v
    have hw : ∀ j, derivedWedgePower (Fin.append q v) v j = wedgePower q j := by
      intro j
      unfold derivedWedgePower
      rw [la, l0, cf]
    have hd : derivedDet (Fin.append q v) v = detRoots q := by
      unfold derivedDet detRoots
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [mul_inv_cancel_right]
    refine ⟨?_, la q v, ?_, hd, ?_⟩
    · intro j
      unfold derivedWedgePower
      rw [l0, cf]
    · intro j hj
      rw [hw]
      unfold wedgePower
      rw [Finset.powersetCard_eq_empty.2 (by simpa using hj), Finset.sum_empty]
    · rw [← kp q, ← zk q]
      unfold zhaoComplexTerm zhaoApproximationTerm
      rw [hd, Nat.add_sub_cancel]
      simp only [hw]
  · intro n vdim G _ H _ pr p vir dimZ rk w hlast hrk hneg hpos S
    refine ⟨?_, ?_⟩
    · intro i hi
      have h0 : 0 ≤ rk i := (Finset.mem_filter.1 hi).2
      have := hrk i
      omega
    · let a : Fin (n+1) → G 0 := fun i => chainPushforward pr i (vir i)
      let c : Fin n → G 0 := fun i => (chainPushforward pr i.castSucc) (p i
          (∑ j ∈ Finset.range ((rk i).toNat + 1), ((-1 : ℤ) ^ ((rk i).toNat - j)) • w i j))
      have hstep : ∀ i : Fin n, a i.castSucc = a i.succ + (if 0 ≤ rk i then c i else 0) := by
        intro i
        have hs : a i.succ = chainPushforward pr i.castSucc (pr i (vir i.succ)) := rfl
        by_cases h : 0 ≤ rk i
        · rw [if_pos h, hs, hpos i h]
          have key : (∑ l ∈ Finset.Icc (-(rk i)) 0, zhaoSign (l - 1) • w i (l + rk i).toNat)
              = - ∑ j ∈ Finset.range ((rk i).toNat + 1), ((-1 : ℤ) ^ ((rk i).toNat - j)) • w i j := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij' (fun l _ => (l + rk i).toNat) (fun j _ => (j:ℤ) - rk i) ?_ ?_ ?_ ?_ ?_
            · intro l hl
              rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
            · intro j hj
              rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro l hl
              rw [Finset.mem_Icc] at hl; omega
            · intro j hj
              omega
            · intro l hl
              rw [Finset.mem_Icc] at hl
              rw [← neg_smul]
              congr 1
              have e : l - 1 = -((((rk i).toNat - (l + rk i).toNat : ℕ) : ℤ) + 1) := by omega
              unfold zhaoSign
              rw [e]
              simp only [even_neg, Int.even_add_one, Int.even_coe_nat]
              rcases Nat.even_or_odd ((rk i).toNat - (l + rk i).toNat) with he | ho
              · rw [if_neg (not_not_intro he), he.neg_one_pow]
              · rw [if_pos (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow, neg_neg]
          rw [key, map_add, map_neg, map_neg]
          exact (neg_add_cancel_right _ _).symm
        · rw [if_neg h, add_zero, hs, hneg i (by omega)]
      have hl : a (Fin.last n) = 0 := by
        simp only [a, hlast, map_zero]
      have h1 : ∑ i, a i = a 0 + ∑ i : Fin n, a i.succ := Fin.sum_univ_succ a
      have h2 : ∑ i, a i = (∑ i : Fin n, a i.castSucc) + a (Fin.last n) := Fin.sum_univ_castSucc a
      rw [hl, add_zero, Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib, h1,
        add_comm (a 0)] at h2
      have h3 := add_left_cancel h2
      show a 0 = ∑ i ∈ S, c i
      rw [h3, Finset.sum_filter]
