import OMAStatements.S_mo_392364
import Mathlib
-- Credit: @pankajarm

namespace OMA.X392364

open OMA.S_mo_392364

variable {ι : Type} [Fintype ι]

noncomputable def mz (w x : ι → ℝ) : ℝ := ∑ i, if w i = 0 then x i else 0

noncomputable def rz (w x : ι → ℝ) : ι → ℝ := fun i => if w i = 0 then x i / mz w x else 0

noncomputable def Hh (w : ι → ℝ) (p : ℝ × (ι → ℝ)) : ι → ℝ :=
  fun i => (1 - p.1) * p.2 i + p.1 * rz w p.2 i

theorem exists_delta (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, w i = 0 ∨ δ ≤ w i := by
  classical
  let S : Finset ℝ := (Finset.univ.filter (fun i => 0 < w i)).image w
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, ?_⟩
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 (S.min'_mem hS)
      rw [← he]; exact (Finset.mem_filter.1 hi).2
    · intro i
      rcases (hw i).eq_or_lt with h | h
      · left; exact h.symm
      · right; apply Finset.min'_le
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  · refine ⟨1, one_pos, fun i => ?_⟩
    left
    rcases (hw i).eq_or_lt with h | h
    · exact h.symm
    · exact absurd ⟨w i, Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩⟩ hS

theorem mz_pos (K : Set (Set ι)) (w : ι → ℝ) (δ e : ℝ) (hδ : ∀ i, w i = 0 ∨ δ ≤ w i) (hδ0 : 0 < δ)
    (he : e ≤ δ) (x : ι → ℝ) (hx : low K w e x) : 0 < mz w x := by
  obtain ⟨⟨hnn, hs, -⟩, hh⟩ := hx
  have key : ∀ i, δ * x i ≤ w i * x i + δ * (if w i = 0 then x i else 0) := by
    intro i
    rcases hδ i with h | h
    · simp [h]
    · by_cases h0 : w i = 0
      · simp [h0]
      · simp only [h0, if_false, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right h (hnn i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs] at hsum
  have h1 : height w x = ∑ i, w i * x i := rfl
  have hδpos : δ * 1 ≤ height w x + δ * mz w x := by rw [h1]; exact hsum
  by_contra hm
  push Not at hm
  have : δ * mz w x ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hδ0.le hm
  linarith

theorem height_rz (w x : ι → ℝ) : height w (rz w x) = 0 := by
  unfold height rz
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : w i = 0 <;> simp [h]

theorem sum_rz (w x : ι → ℝ) (hm : 0 < mz w x) : ∑ i, rz w x i = 1 := by
  unfold rz
  have : (∑ i, if w i = 0 then x i / mz w x else 0) = mz w x / mz w x := by
    rw [mz, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i = 0 <;> simp [h]
  rw [this, div_self hm.ne']

theorem height_Hh (w : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    height w (Hh w (t, x)) = (1 - t) * height w x := by
  have h0 := height_rz w x
  unfold height at *
  unfold Hh
  simp only [mul_add, Finset.sum_add_distrib]
  have : ∑ i, w i * (t * rz w x i) = t * ∑ i, w i * rz w x i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [this, h0, Finset.mul_sum]
  simp only [mul_zero, add_zero]
  apply Finset.sum_congr rfl; intro i _; ring

end OMA.X392364

open OMA.S_mo_392364 OMA.X392364 in
theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  intro ι _ K w hK hw
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta w hw
  refine ⟨δ, hδ0, fun e he0 heδ => ⟨Hh w, ?_, ?_, ?_, ?_⟩⟩
  · have hc : ∀ j : ι, Continuous (fun p : ℝ × (ι → ℝ) => p.2 j) :=
      fun j => (continuous_apply j).comp continuous_snd
    apply continuousOn_pi.2
    intro i
    unfold Hh rz
    apply ContinuousOn.add
    · exact ((continuous_const.sub continuous_fst).mul
        (hc i)).continuousOn
    · apply ContinuousOn.mul continuous_fst.continuousOn
      by_cases h : w i = 0
      · simp only [h, if_true]
        apply ContinuousOn.div (hc i).continuousOn
        · unfold mz
          apply Continuous.continuousOn
          apply continuous_finsetSum
          intro j _
          by_cases hj : w j = 0
          · simp only [hj, if_true]; exact hc j
          · simp only [hj, if_false]; exact continuous_const
        · intro p hp
          exact (mz_pos K w δ e hδ hδ0 heδ p.2 hp).ne'
      · simp only [h, if_false]; exact continuousOn_const
  · intro x hx
    refine ⟨?_, ?_⟩
    · funext i; simp [Hh]
    · rw [height_Hh]; simp
  · intro x hx t ht
    have hm := mz_pos K w δ e hδ hδ0 heδ x hx
    obtain ⟨⟨hnn, hs, hsupp⟩, hh⟩ := hx
    have hr : ∀ i, 0 ≤ rz w x i := by
      intro i; unfold rz
      split_ifs
      · exact div_nonneg (hnn i) hm.le
      · exact le_refl _
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      unfold Hh
      have := hnn i; have := hr i
      have := ht.1; have := ht.2
      nlinarith
    · unfold Hh
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs, sum_rz w x hm]; ring
    · apply hK _ hsupp
      intro i hi
      simp only [Set.mem_setOf_eq] at hi ⊢
      by_contra hxi
      push Not at hxi
      have hx0 : x i = 0 := le_antisymm hxi (hnn i)
      unfold Hh at hi
      have : rz w x i = 0 := by
        unfold rz; split_ifs <;> simp [hx0]
      simp [hx0, this] at hi
    · rw [height_Hh]
      have h0 : 0 ≤ height w x := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hnn i))
      have := ht.1
      nlinarith
  · intro x hx hh0 t
    obtain ⟨hnn, hs, -⟩ := hx
    have hz : ∀ i, w i ≠ 0 → x i = 0 := by
      intro i hi
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (hnn j))).1 hh0 i (Finset.mem_univ _)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h hi
      · exact h
    have hm : mz w x = 1 := by
      rw [← hs]; unfold mz
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i = 0
      · simp [h]
      · simp [h, hz i h]
    funext i
    unfold Hh rz
    simp only [hm, div_one]
    by_cases h : w i = 0
    · simp [h]; ring
    · simp [h, hz i h]
