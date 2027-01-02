import OMAStatements.S_mo_75849_c2
import Mathlib

namespace W75849

/-- A sum of non-negative integers equal to `1` has exactly one term equal to `1`, the others `0`. -/
theorem sum_eq_one {m : ℕ} (f : Fin m → ℤ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) :
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
  have hpos : ∃ i, 0 < f i := by
    by_contra h
    push_neg at h
    have : ∑ i, f i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    omega
  obtain ⟨i, hi⟩ := hpos
  have hrest : f i + ∑ j ∈ Finset.univ.erase i, f j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hs
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, f j := Finset.sum_nonneg fun j _ => hf j
  have hfi : f i = 1 := by omega
  refine ⟨i, hfi, fun j hj => ?_⟩
  have h0 : ∑ j ∈ Finset.univ.erase i, f j = 0 := by omega
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).1 h0 j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  exact this

end W75849

theorem OMA.solution : type_of% @OMA.S_mo_75849_c2.main := by
  intro V _ I K m Γ a C p hsym ha hK hC hadj
  -- `-K · C = ∑ aᵢ (C · Γᵢ)`
  have hKC : -I K C = ∑ i, a i * I C (Γ i) := by
    have h1 : I (-K) C = ∑ i, a i * I (Γ i) C := by
      rw [hK, map_sum, AddMonoidHom.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
    rw [map_neg, AddMonoidHom.neg_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym]
  have hterm : ∀ i, 0 ≤ a i * I C (Γ i) := fun i => mul_nonneg (ha i) (hC i)
  have hsum : 0 ≤ ∑ i, a i * I C (Γ i) := Finset.sum_nonneg fun i _ => hterm i
  have hKle : I K C ≤ 0 := by linarith
  refine ⟨hKle, fun hneg => ?_⟩
  have hp : p = 0 := by
    by_contra hp
    have : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp
    linarith
  subst hp
  refine ⟨rfl, ?_⟩
  simp only [Nat.cast_zero, mul_zero, zero_sub] at hadj
  have hcases : I C C = -1 ∨ I C C = -2 := by omega
  rcases hcases with h1 | h2
  · left
    have hk : I K C = -1 := by omega
    refine ⟨h1, hk, W75849.sum_eq_one _ hterm ?_⟩
    rw [← hKC, hk]; norm_num
  · right
    have hk : I K C = 0 := by omega
    refine ⟨h2, hk, fun i hai => ?_⟩
    have h0 : ∑ i, a i * I C (Γ i) = 0 := by rw [← hKC, hk]; norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).1 h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hai
    · exact h
