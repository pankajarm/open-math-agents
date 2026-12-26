import OMAStatements.S_mo_50467
import Mathlib

open Finset OMA.S_mo_50467

theorem OMA.solution : type_of% @OMA.S_mo_50467.main := by
  intro n H
  constructor
  · intro q B Z _ _ p w h s hp hp1 hw hw1 hs horth coll
    have key : ∀ b : B, (∑ z, w z * loss H (estimate H (h b) (s z))) =
        ∑ i, ∑ j ∈ univ.erase i, (1 + (if h b j = h b i then (1:ℝ) else 0)) * (H i j)^2 := by
      intro b
      unfold loss
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      set a : Fin n → ℝ := fun j => if h b j = h b i then H i j else 0 with ha
      have hdiag : ∀ z, OMA.S_mo_50467.residual H (estimate H (h b) (s z)) i i ^ 2 =
          (∑ j ∈ univ.erase i, a j * s z j)^2 := by
        intro z
        have e : estimate H (h b) (s z) i = s z i * ∑ j, a j * s z j := rfl
        unfold OMA.S_mo_50467.residual
        rw [if_pos rfl, e, ← Finset.add_sum_erase univ (fun j => a j * s z j) (mem_univ i)]
        have hai : a i = H i i := by simp [ha]
        rw [hai]
        have h1 := hs z i
        set S := ∑ j ∈ univ.erase i, a j * s z j
        have : H i i - s z i * (H i i * s z i + S) = - (s z i * S) := by
          linear_combination (-(H i i)) * h1
        rw [this, neg_sq, mul_pow, h1, one_mul]
      have hsplit : ∀ z, ∑ j, w z * OMA.S_mo_50467.residual H (estimate H (h b) (s z)) i j ^ 2 =
          w z * (∑ j ∈ univ.erase i, a j * s z j)^2 + w z * ∑ j ∈ univ.erase i, H i j ^ 2 := by
        intro z
        rw [← Finset.add_sum_erase univ _ (mem_univ i), hdiag, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        unfold OMA.S_mo_50467.residual
        rw [if_neg (Finset.ne_of_mem_erase hj), sub_zero]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      have hsq : ∑ z, w z * (∑ j ∈ univ.erase i, a j * s z j)^2 = ∑ j ∈ univ.erase i, a j ^2 := by
        have : ∀ z, w z * (∑ j ∈ univ.erase i, a j * s z j)^2 =
            ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, a j * a k * (w z * (s z j * s z k)) := by
          intro z
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [this]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum (s := (univ : Finset Z))]
        rw [Finset.sum_eq_single j]
        · have : ∑ z, w z * (s z j * s z j) = 1 := by
            rw [← hw1]
            exact Finset.sum_congr rfl fun z _ => by rw [← sq, hs, mul_one]
          rw [this]; ring
        · intro k _ hk
          rw [horth j k (Ne.symm hk), mul_zero]
        · exact fun h => absurd hj h
      rw [hsq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha]
      split <;> ring
    simp_rw [key, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ b, p b * ((1 + (if h b j = h b i then (1:ℝ) else 0)) * H i j ^ 2)
        = p b * H i j ^ 2 + (p b * (if h b j = h b i then (1:ℝ) else 0)) * H i j ^ 2 := by
      intro b; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp1]
    simp only [coll]
    ring
  · intro d σ u v ⟨hσ, hu, hv, hHv, hHu⟩
    have hres : ∀ (x y : Fin n → ℝ) (i : Fin n),
        ∑ j, OMA.S_mo_50467.residual H d i j * x j = (∑ j, H i j * x j) - d i * x i := by
      intro x y i
      unfold OMA.S_mo_50467.residual
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      simp
    have hres' : ∀ i : Fin n,
        ∑ j, OMA.S_mo_50467.residual H d j i * u j = (∑ j, H j i * u j) - d i * u i := by
      intro i
      unfold OMA.S_mo_50467.residual
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      simp
    have h1 : ∑ i, (σ * u i - d i * v i)^2 ≤ loss H d := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => OMA.S_mo_50467.residual H d i j) v
      rw [hres v v i, hHv, hv, mul_one] at this
      exact this
    have h2 : ∑ i, (σ * v i - d i * u i)^2 ≤ loss H d := by
      unfold loss
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => OMA.S_mo_50467.residual H d j i) u
      rw [hres' i, hHu, hu, mul_one] at this
      exact this
    have main : (∑ i, (σ - |d i|)^2 * (u i^2 + v i^2)) ≤ 2 * loss H d := by
      have : (∑ i, (σ - |d i|)^2 * (u i^2 + v i^2)) ≤
          ∑ i, ((σ * u i - d i * v i)^2 + (σ * v i - d i * u i)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a : d i * (2 * u i * v i) ≤ |d i| * (u i^2 + v i^2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (u i + v i), sq_nonneg (u i - v i)]
        have b := mul_le_mul_of_nonneg_left a hσ
        have c := sq_abs (d i)
        nlinarith
      rw [Finset.sum_add_distrib] at this
      linarith
    refine ⟨main, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      have hw : ∑ i, (u i^2 + v i^2) = 2 := by rw [Finset.sum_add_distrib, hu, hv]; norm_num
      obtain ⟨k, _, hk⟩ : ∃ k ∈ univ, 0 < u k^2 + v k^2 := by
        apply Finset.exists_lt_of_sum_lt
        rw [hw]; simp
      have : ∑ i, loss H d * (u i^2 + v i^2) < ∑ i, (σ - |d i|)^2 * (u i^2 + v i^2) :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).le (by positivity))
          ⟨k, mem_univ _, mul_lt_mul_of_pos_right (hc k) hk⟩
      rw [← Finset.mul_sum, hw] at this
      linarith
    · intro g hg
      refine le_trans ?_ main
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity)
      have := (Finset.mem_filter.1 hi).2
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs (σ - |d i|)]
      exact pow_le_pow_left₀ hg this 2
