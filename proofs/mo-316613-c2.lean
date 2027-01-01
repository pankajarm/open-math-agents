import OMAStatements.S_mo_316613_c2
import Mathlib

namespace W4g316613
open OMA.S_mo_316613_c2

theorem z3 {u v w A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (e : u * A + v * B + w * C = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have a := mul_nonneg hu hA.le
  have b := mul_nonneg hv hB.le
  have c := mul_nonneg hw hC.le
  exact ⟨(mul_eq_zero.1 (by linarith)).resolve_right hA.ne',
    (mul_eq_zero.1 (by linarith)).resolve_right hB.ne', (mul_eq_zero.1 (by linarith)).resolve_right hC.ne'⟩

theorem degen (a b c d : ℝ) (hz : a * d - c * b = 0) (n1 : 0 < a * c + b * d)
    (m2 : a * c + b * d < a ^ 2 + b ^ 2) (m3 : a * c + b * d < c ^ 2 + d ^ 2) : False := by
  have hp := mul_lt_mul'' m2 m3 n1.le n1.le
  have hq : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) * (a * c + b * d) := by
    linear_combination (a * d - c * b) * hz
  linarith

set_option maxHeartbeats 1000000 in
/-- No four points of the plane have all twelve angles acute. -/
theorem four (x y : Fin 4 → ℝ) (H : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    0 < (x j - x i) * (x k - x i) + (y j - y i) * (y k - y i)) : False := by
  obtain ⟨w, hw2, hs, hx, hy⟩ : ∃ w : Fin 4 → ℝ,
      w 2 = (x 0 - x 3) * (y 1 - y 3) - (x 1 - x 3) * (y 0 - y 3) ∧
      w 0 + w 1 + w 2 + w 3 = 0 ∧ w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 = 0 ∧
      w 0 * y 0 + w 1 * y 1 + w 2 * y 2 + w 3 * y 3 = 0 := by
    let p := (x 1 - x 3) * (y 2 - y 3) - (x 2 - x 3) * (y 1 - y 3)
    let q := (x 2 - x 3) * (y 0 - y 3) - (x 0 - x 3) * (y 2 - y 3)
    let r := (x 0 - x 3) * (y 1 - y 3) - (x 1 - x 3) * (y 0 - y 3)
    refine ⟨![p, q, r, -(p + q + r)], rfl, ?_, ?_, ?_⟩
    · simp
    · simp [p, q, r]; ring
    · simp [p, q, r]; ring
  -- three weights of one sign
  have A : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      w i + w j + w k + w l = 0 → w i * x i + w j * x j + w k * x k + w l * x l = 0 →
      w i * y i + w j * y j + w k * y k + w l * y l = 0 →
      (0 ≤ w j ∧ 0 ≤ w k ∧ 0 ≤ w l) ∨ (w j ≤ 0 ∧ w k ≤ 0 ∧ w l ≤ 0) →
      w i = 0 ∧ w j = 0 ∧ w k = 0 ∧ w l = 0 := by
    intro i j k l hij hik hil hjk hjl hkl hs hx hy h
    have n0 : 0 < (x j - x i) * (x j - x i) + (y j - y i) * (y j - y i) := by
      have h1 := H i j k hij hik hjk
      by_contra hc
      have h2 : x j - x i = 0 := by nlinarith [mul_self_nonneg (x j - x i), mul_self_nonneg (y j - y i)]
      have h3 : y j - y i = 0 := by nlinarith [mul_self_nonneg (x j - x i), mul_self_nonneg (y j - y i)]
      rw [h2, h3] at h1; simp at h1
    have n1 := H i k j hik hij hjk.symm
    have n2 := H i l j hil hij hjl.symm
    have e : w j * ((x j - x i) * (x j - x i) + (y j - y i) * (y j - y i)) +
        w k * ((x k - x i) * (x j - x i) + (y k - y i) * (y j - y i)) +
        w l * ((x l - x i) * (x j - x i) + (y l - y i) * (y j - y i)) = 0 := by
      linear_combination (x j - x i) * hx + (y j - y i) * hy -
        (x i * (x j - x i) + y i * (y j - y i)) * hs
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · obtain ⟨a, b, c⟩ := z3 n0 n1 n2 a b c e
      exact ⟨by linarith, a, b, c⟩
    · obtain ⟨a, b, c⟩ := z3 n0 n1 n2 (neg_nonneg.2 a) (neg_nonneg.2 b) (neg_nonneg.2 c)
        (by linear_combination -e)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- two weights of each sign: convex quadrilateral with diagonals ik and jl
  have B : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      w i + w j + w k + w l = 0 → w i * x i + w j * x j + w k * x k + w l * x l = 0 →
      w i * y i + w j * y j + w k * y k + w l * y l = 0 →
      (0 ≤ w i ∧ 0 ≤ w k ∧ w j ≤ 0 ∧ w l ≤ 0) →
      w i = 0 ∧ w j = 0 ∧ w k = 0 ∧ w l = 0 := by
    intro i j k l hij hik hil hjk hjl hkl hs hx hy ⟨a, b, c, d⟩
    have n1 := H i j l hij hil hjl
    have n2 := H k j l hjk.symm hkl hjl
    have n3 := H j i k hij.symm hjk hik
    have n4 := H l i k hil.symm hkl.symm hik
    have e : w i * ((x j - x i) * (x l - x i) + (y j - y i) * (y l - y i)) +
        w k * ((x j - x k) * (x l - x k) + (y j - y k) * (y l - y k)) -
        w j * ((x i - x j) * (x k - x j) + (y i - y j) * (y k - y j)) -
        w l * ((x i - x l) * (x k - x l) + (y i - y l) * (y k - y l)) = 0 := by
      linear_combination (x i + x k - x j - x l) * hx + (y i + y k - y j - y l) * hy +
        (x j * x l - x i * x k + y j * y l - y i * y k) * hs
    have c' := neg_nonneg.2 c
    have d' := neg_nonneg.2 d
    have m1 := mul_nonneg a n1.le
    have m2 := mul_nonneg b n2.le
    have m3 := mul_nonneg c' n3.le
    have m4 := mul_nonneg d' n4.le
    have r1 := (mul_eq_zero.1 (le_antisymm (by linarith) m1)).resolve_right n1.ne'
    have r2 := (mul_eq_zero.1 (le_antisymm (by linarith) m2)).resolve_right n2.ne'
    have r3 := (mul_eq_zero.1 (le_antisymm (by linarith) m3)).resolve_right n3.ne'
    have r4 := (mul_eq_zero.1 (le_antisymm (by linarith) m4)).resolve_right n4.ne'
    exact ⟨r1, by linarith, r2, by linarith⟩
  have hz : w 2 = 0 := by
    have A0 := A 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have A1 := A 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have A2 := A 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have A3 := A 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B1 := B 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B2 := B 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B3 := B 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B4 := B 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B5 := B 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    have B6 := B 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (w 0) with h0 | h0 <;> rcases le_total 0 (w 1) with h1 | h1 <;>
      rcases le_total 0 (w 2) with h2 | h2 <;> rcases le_total 0 (w 3) with h3 | h3 <;>
      first
      | exact (A0 (Or.inl ⟨h1, h2, h3⟩)).2.2.1
      | exact (A0 (Or.inr ⟨h1, h2, h3⟩)).2.2.1
      | exact (A1 (Or.inl ⟨h0, h2, h3⟩)).2.2.1
      | exact (A1 (Or.inr ⟨h0, h2, h3⟩)).2.2.1
      | exact (A2 (Or.inl ⟨h0, h1, h3⟩)).1
      | exact (A2 (Or.inr ⟨h0, h1, h3⟩)).1
      | exact (A3 (Or.inl ⟨h0, h1, h2⟩)).2.2.2
      | exact (A3 (Or.inr ⟨h0, h1, h2⟩)).2.2.2
      | exact (B1 ⟨h0, h2, h1, h3⟩).2.2.1
      | exact (B2 ⟨h0, h1, h2, h3⟩).2.1
      | exact (B3 ⟨h0, h3, h1, h2⟩).2.2.2
      | exact (B4 ⟨h1, h3, h0, h2⟩).2.2.2
      | exact (B5 ⟨h1, h2, h0, h3⟩).2.2.1
      | exact (B6 ⟨h2, h3, h0, h1⟩).1
  rw [hw2] at hz
  have n1 := H 3 0 1 (by decide) (by decide) (by decide)
  have n2 := H 0 1 3 (by decide) (by decide) (by decide)
  have n3 := H 1 0 3 (by decide) (by decide) (by decide)
  exact degen _ _ _ _ hz n1 (by linarith only [n2]) (by linarith only [n3])

theorem count_le_choose (S : Finset Plane) : acuteCount S ≤ S.card.choose 3 := by
  classical
  unfold acuteCount
  rw [← Finset.card_powersetCard]
  exact Finset.card_filter_le _ _

theorem count_four (S : Finset Plane) (hS : S.card = 4) : acuteCount S ≤ 3 := by
  classical
  by_contra hc
  have h4 : acuteCount S = (S.powersetCard 3).card := by
    have := count_le_choose S
    rw [Finset.card_powersetCard]
    rw [hS] at this ⊢
    have e : Nat.choose 4 3 = 4 := rfl
    omega
  have hall := Finset.filter_eq_self.1 (Finset.eq_of_subset_of_card_le (Finset.filter_subset AcuteTriangle _)
    (le_of_eq h4.symm))
  let e := (S.equivFinOfCardEq hS).symm
  have hinj : ∀ i j, i ≠ j → (e i : Plane) ≠ e j := fun i j h h' => h (e.injective (Subtype.ext h'))
  apply four (fun i => (e i : Plane) 0) (fun i => (e i : Plane) 1)
  intro i j k hij hik hjk
  have hm : ({(e i : Plane), (e j : Plane), (e k : Plane)} : Finset Plane) ∈ S.powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_eq_three.2 ⟨_, _, _, hinj i j hij, hinj i k hik, hinj j k hjk, rfl⟩⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact Subtype.coe_prop _
  have := hall _ hm (e i) (by simp) (e j) (by simp) (e k) (by simp) (hinj i j hij) (hinj i k hik) (hinj j k hjk)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at this
  linarith

/-- Double counting of triangles over one-point deletions. -/
theorem delete (S : Finset Plane) : ∑ p ∈ S, acuteCount (S.erase p) = (S.card - 3) * acuteCount S := by
  classical
  have h1 : ∀ p ∈ S, acuteCount (S.erase p) =
      ∑ t ∈ (S.powersetCard 3).filter AcuteTriangle, if p ∉ t then 1 else 0 := by
    intro p _
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, acuteCount]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ t ∈ (S.powersetCard 3).filter AcuteTriangle,
      (∑ p ∈ S, if p ∉ t then 1 else 0) = S.card - 3 := by
    intro t ht
    obtain ⟨ht, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 ht
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_notMem_eq_sdiff,
      Finset.card_sdiff_of_subset hs, hc]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]; rfl

theorem count_five (S : Finset Plane) (hS : S.card = 5) : acuteCount S ≤ 7 := by
  have h := delete S
  have : ∑ p ∈ S, acuteCount (S.erase p) ≤ ∑ _p ∈ S, 3 :=
    Finset.sum_le_sum fun p hp => count_four _ (by rw [Finset.card_erase_of_mem hp, hS])
  rw [Finset.sum_const, hS, h, hS, smul_eq_mul] at this
  omega

theorem bdd (n : ℕ) : BddAbove {q : ℝ | ∃ S : Finset Plane, S.card = n ∧ GeneralPosition S ∧
    q = acuteCount S / n.choose 3} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨S, hS, -, rfl⟩
  apply div_le_one_of_le₀ _ (by positivity)
  have := count_le_choose S
  rw [hS] at this
  exact_mod_cast this

theorem P_nonneg (n : ℕ) : 0 ≤ P n := by
  apply Real.sSup_nonneg
  rintro _ ⟨S, -, -, rfl⟩
  positivity

theorem P_step (n : ℕ) (hn : 3 ≤ n) : P (n + 1) ≤ P n := by
  apply Real.sSup_le _ (P_nonneg n)
  rintro _ ⟨S, hS, hG, rfl⟩
  have hc : 0 < n.choose 3 := Nat.choose_pos hn
  have hc' : 0 < (n + 1).choose 3 := Nat.choose_pos (by omega)
  have h1 : ∀ p ∈ S, (acuteCount (S.erase p) : ℝ) ≤ P n * n.choose 3 := by
    intro p hp
    rw [← div_le_iff₀ (by exact_mod_cast hc)]
    refine le_csSup (bdd n) ⟨S.erase p, by rw [Finset.card_erase_of_mem hp, hS]; rfl, ?_, rfl⟩
    intro a ha b hb c hc
    exact hG a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc)
  have h2 := Finset.sum_le_sum h1
  have h3 : ((∑ p ∈ S, acuteCount (S.erase p) : ℕ) : ℝ) = ((n + 1 - 3 : ℕ) : ℝ) * acuteCount S := by
    rw [delete S, hS]; push_cast; rfl
  push_cast at h3
  rw [h3, Finset.sum_const, hS, nsmul_eq_mul] at h2
  have h4 : ((n + 1).choose 3 : ℝ) * ((n + 1 - 3 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * n.choose 3 := by
    have h6 := Nat.choose_mul_succ_eq n 3
    rw [mul_comm ((n + 1 : ℕ) : ℝ)]
    exact_mod_cast h6.symm
  rw [div_le_iff₀ (by exact_mod_cast hc')]
  have h7 : (0 : ℝ) < ((n + 1 - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 - 3)
  refine le_of_mul_le_mul_left ?_ h7
  calc _ ≤ _ := h2
    _ = _ := by linear_combination (-P n) * h4

theorem P_four : P 4 ≤ 3 / 4 := by
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨S, hS, -, rfl⟩
  have h : (acuteCount S : ℝ) ≤ 3 := by exact_mod_cast count_four S hS
  have e : Nat.choose 4 3 = 4 := rfl
  rw [e]; push_cast; linarith

theorem P_five : P 5 ≤ 7 / 10 := by
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨S, hS, -, rfl⟩
  have h : (acuteCount S : ℝ) ≤ 7 := by exact_mod_cast count_five S hS
  have e : Nat.choose 5 3 = 10 := rfl
  rw [e]; push_cast; linarith

theorem P_anti (m n : ℕ) (hm : 3 ≤ m) (h : m ≤ n) : P n ≤ P m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (P_step n (by omega)).trans ih

end W4g316613

open W4g316613 OMA.S_mo_316613_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_316613_c2.main := by
  have h5 : ∀ n, 5 ≤ n → P n ≤ 7 / 10 := fun n hn => (P_anti 5 n (by norm_num) hn).trans P_five
  refine ⟨P_step, fun n hn => (P_anti 4 n (by norm_num) hn).trans P_four, h5, ?_⟩
  have hA : Antitone fun n => P (n + 3) := antitone_nat_of_succ_le fun n => P_step (n + 3) (by omega)
  have hb : BddBelow (Set.range fun n => P (n + 3)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact P_nonneg _⟩
  have ht := (Filter.tendsto_add_atTop_iff_nat 3).1 (tendsto_atTop_ciInf hA hb)
  refine ⟨_, ht, ge_of_tendsto' ht P_nonneg, le_of_tendsto ht ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn using h5 n hn
