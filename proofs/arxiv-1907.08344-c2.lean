import OMAStatements.S_arxiv_1907_08344_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

open OMA.S_arxiv_1907_08344_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344_c2.main := by
  intro I S T e _ hs ht he
  have repeatPower (x y : Nat) (h : I x y) (k a b : Nat)
      (ha : k*x ≤ a) (hb : k*y ≤ b) : power I k a b := by
    induction k generalizing a b with
    | zero => exact True.intro
    | succ k ih =>
      rw [Nat.succ_mul] at ha hb
      refine ⟨x, y, k*x, k*y, h, ih _ _ le_rfl le_rfl, ?_, ?_⟩ <;> omega
  have bound (k) (hk : 0 < k) : (T k).card ≤ S.card * k^2 := by
    let r := Finset.range k
    let enc := fun p : Nat × Nat =>
      ((p.1 / k, p.2 / k), (p.1 % k, p.2 % k))
    have hc : (T k).card ≤ (S ×ˢ (r ×ˢ r)).card := by
      apply Finset.card_le_card_of_injOn enc
      · intro p hp
        apply Finset.mem_product.mpr
        constructor
        · apply (hs _).mpr
          intro h
          apply (ht _ _).mp hp
          exact repeatPower _ _ h k _ _ (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk), Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩
      · intro p _ q _ heq
        let dec := fun t : (Nat × Nat) × (Nat × Nat) =>
          (t.2.1 + k*t.1.1, t.2.2 + k*t.1.2)
        simpa [enc, dec, Nat.mod_add_div] using congrArg dec heq
    simpa only [r, Finset.card_product, Finset.card_range, pow_two] using hc
  refine ⟨bound, ?_⟩
  obtain ⟨K, hk⟩ := he 2 (by decide)
  let k := K + 1
  have hlim := hk k (Nat.le_succ _)
  have hb := bound k (Nat.succ_pos K)
  apply Nat.le_of_not_gt
  intro h
  have le := Nat.mul_le_mul_right (k^2) (show 2*S.card + 1 ≤ e from h)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at le
  have : 0 < k^2 := Nat.pow_pos (Nat.succ_pos K)
  omega
