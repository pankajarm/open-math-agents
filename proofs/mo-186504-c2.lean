import OMAStatements.S_mo_186504_c2
import Mathlib

namespace P4W
open OMA.S_mo_186504_c2

theorem simpleRefl_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (v : Fin n → ℂ) :
    simpleRefl A i v = v - (∑ j, (A j i : ℂ) * v j) • Pi.single i 1 := by
  simp [simpleRefl, LinearMap.sum_apply]

theorem irr (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (hd : A.det ≠ 0) (hc : DiagramConnected A) :
    ActsIrreducibly A := by
  classical
  refine ⟨hn, fun U hU => ?_⟩
  have hs : ∀ i, ∀ u ∈ U, simpleRefl A i u ∈ U := fun i u hu =>
    hU _ (Submonoid.subset_closure ⟨i, rfl⟩) u hu
  have key : ∀ i, ∀ u ∈ U, (∑ j, (A j i : ℂ) * u j) ≠ 0 → (Pi.single i 1 : Fin n → ℂ) ∈ U := by
    intro i u hu hne
    have h := U.sub_mem hu (hs i u hu)
    rw [simpleRefl_apply, sub_sub_cancel] at h
    exact (U.smul_mem_iff hne).1 h
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.1 hb
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (Pi.single i 1 : Fin n → ℂ) ∈ U)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hz : ∀ i, (∑ j, (A j i : ℂ) * v j) = 0 := by
      intro i
      by_contra h
      have : i ∈ S := by simp [S, key i v hv h]
      simp [hS] at this
    apply hv0
    refine Matrix.eq_zero_of_vecMul_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) ?_ ?_
    · have : (A.map (Int.cast : ℤ → ℂ)).det = (A.det : ℂ) := by
        rw [Int.cast_det]
      rw [this]; exact_mod_cast hd
    · funext i
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← hz i]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hSu : S = Finset.univ := by
    by_contra hne
    obtain ⟨i, hi, j, hj, hij⟩ := hc S hSne hne
    have hi' : (Pi.single i 1 : Fin n → ℂ) ∈ U := by simpa [S] using hi
    apply hj
    have := key j _ hi' (by simpa [Pi.single_apply] using hij)
    simpa [S] using this
  rw [eq_top_iff]
  intro w _
  rw [pi_eq_sum_univ' w]
  refine U.sum_mem fun i _ => U.smul_mem _ ?_
  have : i ∈ S := by rw [hSu]; exact Finset.mem_univ i
  have h2 : (Pi.single i 1 : Fin n → ℂ) ∈ U := by simpa [S] using this
  convert h2 using 1

end P4W

theorem OMA.solution : type_of% @OMA.S_mo_186504_c2.main := by
  refine ⟨P4W.irr, P4W.irr _ _ (by norm_num) (by decide +kernel) fun S h1 h2 => ?_,
    P4W.irr _ _ (by norm_num) (by decide +kernel) fun S h1 h2 => ?_⟩
  · have h : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ → ∃ i, i ∈ S ∧ ∃ j, j ∉ S ∧
        @decide (CartanMatrix.F₄ i j = 0) (Int.instDecidableEq _ _) = false := by decide +kernel
    obtain ⟨i, hi, j, hj, hij⟩ := h S h1 h2
    exact ⟨i, hi, j, hj, of_decide_eq_false hij⟩
  · have h : ∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ → ∃ i, i ∈ S ∧ ∃ j, j ∉ S ∧
        @decide (CartanMatrix.G₂ i j = 0) (Int.instDecidableEq _ _) = false := by decide +kernel
    obtain ⟨i, hi, j, hj, hij⟩ := h S h1 h2
    exact ⟨i, hi, j, hj, of_decide_eq_false hij⟩
