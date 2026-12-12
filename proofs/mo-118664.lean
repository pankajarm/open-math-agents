import OMAStatements.S_mo_118664
import Mathlib
-- Credit: @pankajarm

namespace OMA.X170w5B
open OMA.S_mo_118664 Finset

lemma pow_fix {r : ℕ} (σ : Equiv.Perm (Fin r)) (w : Fin r → Fin r) (h : ∀ i, w (σ i) = w i)
    (k : ℤ) (i : Fin r) : w ((σ ^ k) i) = w i := by
  revert i
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => intro i; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
  | pred n ih =>
    intro i
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← h (σ⁻¹ i)]
    simp

lemma cyc_eq {r : ℕ} (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) :
    cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h1 i (σ i) ⟨1, by simp⟩).symm, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro i j ⟨k, rfl⟩
    exact (pow_fix σ w h1 k i).symm

lemma mobius {α : Type} [DecidableEq α] (T : Finset α) :
    ∀ g : Finset α → ℂ,
      ∑ D ∈ T.powerset, ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * g U = g T := by
  induction T using Finset.induction_on with
  | empty => intro g; simp
  | insert a T ha ih =>
    intro g
    rw [sum_powerset_insert ha]
    have key : ∀ D ∈ T.powerset,
        ∑ U ∈ (insert a D).powerset, (-1 : ℂ) ^ (insert a D \ U).card * g U =
          -(∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * g U) +
          ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * g (insert a U) := by
      intro D hD
      have haD : a ∉ D := fun h => ha (mem_powerset.1 hD h)
      rw [sum_powerset_insert haD, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => haD (mem_powerset.1 hU h)
        have : insert a D \ U = insert a (D \ U) := by
          rw [insert_sdiff_of_notMem _ haU]
        rw [this, card_insert_of_notMem (by simp [haD]), pow_succ]; ring
      · refine sum_congr rfl fun U hU => ?_
        have : insert a D \ insert a U = D \ U := by
          rw [insert_sdiff_insert, sdiff_insert_of_notMem haD]
        rw [this]
    rw [sum_congr rfl key, sum_add_distrib, sum_neg_distrib, ih g, ih (fun U => g (insert a U))]
    ring

lemma zeta_inj {α : Type} [DecidableEq α] (c e : Finset α → ℂ)
    (h : ∀ T : Finset α, ∑ D ∈ T.powerset, c D = ∑ D ∈ T.powerset, e D) : c = e := by
  funext T
  induction T using Finset.strongInduction with
  | H T ih =>
    have hT := h T
    rw [← add_sum_erase _ _ (mem_powerset_self T), ← add_sum_erase _ _ (mem_powerset_self T)]
      at hT
    have : ∑ D ∈ T.powerset.erase T, c D = ∑ D ∈ T.powerset.erase T, e D := by
      refine sum_congr rfl fun D hD => ?_
      have h1 := mem_erase.1 hD
      exact ih D (ssubset_of_subset_of_ne (mem_powerset.1 h1.2) h1.1)
    rw [this] at hT
    exact add_right_cancel hT

lemma sum_fund {α : Type} [DecidableEq α] [Fintype α] (c : Finset α → ℂ) (T : Finset α) :
    ∑ D : Finset α, c D * fundamental D T = ∑ D ∈ T.powerset, c D := by
  simp only [fundamental, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext D; simp

lemma exist_part {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ) (T : Finset (Fin (r - 1))) :
    characteristic (χ * ψ) T =
      ∑ D : Finset (Fin (r - 1)), coefficient χ ψ D * fundamental D T := by
  rw [sum_fund]
  unfold characteristic coefficient
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum, mobius T (fun U => (fixedWords σ U : ℂ)), cyc_eq]
  simp [Pi.mul_apply]

theorem final : type_of% @OMA.S_mo_118664.main := by
  refine ⟨fun r χ ψ => ⟨exist_part χ ψ, fun c hc => ?_⟩, ?_, ?_⟩
  · refine zeta_inj c (coefficient χ ψ) fun T => ?_
    rw [← sum_fund, ← sum_fund, ← hc T, exist_part]
  · simp [characteristic, cyclePowerSumCoord]
    rw [Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _)]
    simp
  · simp [coefficient, fixedWords]
    rw [Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _)]
    simp

end OMA.X170w5B

theorem OMA.solution : type_of% @OMA.S_mo_118664.main := OMA.X170w5B.final
