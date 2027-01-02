import OMAStatements.S_mo_269406_c2
import Mathlib.Tactic.Linarith
open OMA.S_mo_269406_c2 Filter Finset

theorem OMA.solution : type_of% @OMA.S_mo_269406_c2.main := by
  intro L hL len traverse smooth
  have exactLen (t : ℝ) (n : ℕ) (hn : 0 < n) : len t n = n * L := by
    refine le_antisymm (traverse t n hn) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨k,a,b,c,ha,hb,inter,prim,pos,price,cap⟩ := smooth t n hn ε hε
    have vanish (j : Fin k) : b j = 0 := by
      have e : (∑ i, a i * b j) = ∑ i, b i * a j := sum_congr rfl fun i _ => inter i j
      rw [← sum_mul,← sum_mul,ha,hb,zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (Int.ofNat_ne_zero.mpr hn.ne')
    have estimate (i : Fin k) : (a i:ℝ) * L ≤ c i := by
      rcases prim i with h | h
      · simpa [h.1] using pos i
      rw [vanish i, isCoprime_zero_right, Int.isUnit_iff] at h
      have hp := price i h (vanish i)
      rcases h with h|h <;> rw [h] <;> push_cast <;> linarith
    have total := sum_le_sum (s := univ) (fun i _ => estimate i)
    rw [← sum_mul, ← Int.cast_sum, ha, Int.cast_natCast] at total
    exact total.trans cap
  refine ⟨exactLen, fun t => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [exactLen t n hn, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
