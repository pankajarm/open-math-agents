import OMAStatements.S_mo_229719
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_229719

theorem x207_DD {n : ℕ} {A V : Type*} [Ring A] [Module ℝ A] [AddCommGroup V] [Module ℝ V]
    [Module A V] [IsScalarTower ℝ A V]
    (e : Fin n → A) (ε : Fin n → ℝ) (d : Fin n → V →ₗ[ℝ] V)
    (he : ∀ k, e k * e k = (ε k) • (1 : A))
    (hanti : ∀ j k, j ≠ k → e j * e k + e k * e j = 0)
    (hd : ∀ k (a : A) (v : V), d k (a • v) = a • d k v)
    (hcomm : ∀ j k v, d j (d k v) = d k (d j v)) (v : V) :
    cliffordDirac e d (cliffordDirac e d v) = ∑ k : Fin n, (ε k) • d k (d k v) := by
  have hS : cliffordDirac e d (cliffordDirac e d v) =
      ∑ j : Fin n, ∑ k : Fin n, (e j * e k) • d j (d k v) := by
    unfold cliffordDirac
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hd, mul_smul]
  have hswap : ∑ j : Fin n, ∑ k : Fin n, (e j * e k) • d j (d k v) =
      ∑ j : Fin n, ∑ k : Fin n, (e k * e j) • d j (d k v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [hcomm]
  have h2 : (2 : ℝ) • (∑ j : Fin n, ∑ k : Fin n, (e j * e k) • d j (d k v)) =
      (2 : ℝ) • ∑ k : Fin n, (ε k) • d k (d k v) := by
    rw [two_smul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← add_smul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · rw [he, add_smul, smul_assoc, one_smul, two_smul]
    · intro k _ hk
      rw [hanti j k (Ne.symm hk), zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hS]
  exact smul_right_injective V (two_ne_zero) h2

theorem x207_sol : type_of% @OMA.S_mo_229719.main := by
  intro n A V _ _ _ _ _ _ e ε d he hanti hd hcomm
  refine ⟨x207_DD e ε d he hanti hd hcomm, ?_⟩
  intro hε d₀ hd₀ hc₀ v
  have DD := x207_DD e ε d he hanti hd hcomm v
  simp only [hε, neg_one_smul, Finset.sum_neg_distrib] at DD
  have Dsub : ∀ u w, cliffordDirac e d (u - w) = cliffordDirac e d u - cliffordDirac e d w := by
    intro u w; unfold cliffordDirac
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_sub, smul_sub]
  have Dadd : ∀ u w, cliffordDirac e d (u + w) = cliffordDirac e d u + cliffordDirac e d w := by
    intro u w; unfold cliffordDirac
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_add, smul_add]
  have h0D : d₀ (cliffordDirac e d v) = cliffordDirac e d (d₀ v) := by
    unfold cliffordDirac
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hd₀, hc₀]
  refine ⟨?_, ?_⟩
  · rw [map_sub, Dsub, DD, h0D]; abel
  · rw [map_add, Dadd, DD, h0D]; abel

end OMA.S_mo_229719

theorem OMA.solution : type_of% @OMA.S_mo_229719.main := OMA.S_mo_229719.x207_sol
