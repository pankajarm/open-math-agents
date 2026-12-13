import OMAStatements.S_mo_74049
import Mathlib
-- Credit: @pankajarm

namespace OMA.X74049

open OMA.S_mo_74049

theorem avg_apply (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
    [Module k V] [DistribMulAction H V] [SMulCommClass k H V] (v : V) :
    avgMap H k V v = (Fintype.card H : k)⁻¹ • ∑ h : H, h • v := rfl

theorem avg_left (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
    [Module k V] [DistribMulAction H V] [SMulCommClass k H V] (h : H) (v : V) :
    h • avgMap H k V v = avgMap H k V v := by
  rw [avg_apply, ← smul_comm (Fintype.card H : k)⁻¹ h, Finset.smul_sum]
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_bijective (fun g => h * g) (Group.mulLeft_bijective h) _ _ (fun _ => rfl)

theorem avg_right (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
    [Module k V] [DistribMulAction H V] [SMulCommClass k H V] (h : H) (v : V) :
    avgMap H k V (h • v) = avgMap H k V v := by
  rw [avg_apply, avg_apply]
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_bijective (fun g => g * h) (Group.mulRight_bijective h) _ _ (fun _ => rfl)

theorem avg_inv (H k V : Type*) [Group H] [Fintype H] [Field k] [AddCommGroup V]
    [Module k V] [DistribMulAction H V] [SMulCommClass k H V]
    (hc : (Fintype.card H : k) ≠ 0) (v : V) (hv : ∀ h : H, h • v = v) :
    avgMap H k V v = v := by
  rw [avg_apply]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem sol : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hc
  refine ⟨fun v => avg_inv H k V hc _ (fun h => avg_left H k V h v), fun v => ⟨?_, ?_⟩,
    fun h v => ⟨avg_left H k V h v, avg_right H k V h v⟩⟩
  · rintro ⟨w, rfl⟩ h
    exact avg_left H k V h w
  · intro hv
    exact ⟨v, avg_inv H k V hc v hv⟩

end OMA.X74049

theorem OMA.solution : type_of% @OMA.S_mo_74049.main := OMA.X74049.sol
