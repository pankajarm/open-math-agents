import OMAStatements.S_mo_461506_c2
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

open OMA.S_mo_461506_c2

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_461506_c2.main := by
  intro I K fi kf z α k m m' inj nz he
  classical
  have vanish (s : Finset I) : ∀ d : I → K,
      (∀ n, n < s.card → ∑ i ∈ s, d i * α i ^ n = 0) →
      ∀ i ∈ s, d i = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro d h
      rw [Finset.card_insert_of_notMem ha] at h
      have reduced : ∀ n, n < s.card →
          ∑ i ∈ s, d i * (α i - α a) * α i ^ n = 0 := by
        intro n hn
        calc
          _ = ∑ i ∈ insert a s, d i * (α i - α a) * α i ^ n := by
            rw [Finset.sum_insert ha]
            simp
          _ = (∑ i ∈ insert a s, d i * α i ^ (n+1)) -
              (∑ i ∈ insert a s, d i * α i ^ n) * α a := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
          _ = 0 := by rw [h _ (by omega), h _ (by omega), zero_mul, sub_zero]
      have hs (i) (hi : i ∈ s) : d i = 0 := by
        have hn : α i ≠ α a := fun he => ha ((inj he) ▸ hi)
        exact (mul_eq_zero.mp (ih _ reduced i hi)).resolve_right (sub_ne_zero.mpr hn)
      have hd := h 0 (by omega)
      rw [Finset.sum_insert ha] at hd
      simp only [pow_zero, mul_one, Finset.sum_eq_zero hs, add_zero] at hd
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hd
      · exact hs i hi
  let d := fun i => (-1 : K) ^ k i * ((m i : K) - m' i) * α i
  have hd : ∀ n, n < (Finset.univ : Finset I).card → ∑ i, d i * α i ^ n = 0 := by
    intro n hn
    rw [Finset.card_univ] at hn
    calc
      _ = alt α k m n - alt α k m' n := by
        unfold alt d
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := sub_eq_zero.mpr (he n hn)
  have eq : m = m' := by
    funext i
    have hi := vanish Finset.univ d hd i (Finset.mem_univ i)
    have h := (mul_eq_zero.mp hi).resolve_right (nz i)
    exact Nat.cast_injective (R := K) (sub_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))
  exact ⟨eq, by rw [eq]; exact fun _ _ => rfl⟩
