import OMAStatements.S_mo_212505_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open OMA.S_mo_212505_c2

private lemma shift {g : ℕ} (w : Half g) (i : Fin g) :
    q (w + (0, axis i)) = q w + w.1 i ∧
    q (w + (axis i, 0)) = q w + w.2 i := by
  constructor
  · simp [q, axis, mul_add, Finset.sum_add_distrib]
  · simp [q, axis, add_mul, Finset.sum_add_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_212505_c2.main := by
  intro g J _ e _ he a m h hp hex K₀
  have uniqueK (K : J) (hd : K + K = -(a+a))
      (ht : ∀ t, queries t → (m (a + e t + K) : ZMod 2) = h t) :
      K = K₀ := by
    have hz : (a+K)+(a+K) = 0 := by
      rw [show (a+K)+(a+K) = (a+a)+(K+K) by abel, hd, add_neg_cancel]
    obtain ⟨w, hw⟩ := (he _).mp hz
    have vals (t : Half g) (hquery : queries t) : q (w+t) = (h t : ZMod 2) := by
      rw [← hp, map_add, hw, show a + K + e t = a + e t + K by abel]
      exact ht _ hquery
    have h0 : q w = h 0 := by simpa using vals 0 (.inl rfl)
    have hw' : recover h = w := by
      apply Prod.ext
      · funext i
        change (h (0, axis i) : ZMod 2) - h 0 = w.1 i
        rw [← vals _ (.inr ⟨i, .inr rfl⟩), (shift w i).1, h0, add_sub_cancel_left]
      · funext i
        change (h (axis i, 0) : ZMod 2) - h 0 = w.2 i
        rw [← vals _ (.inr ⟨i, .inl rfl⟩), (shift w i).2, h0, add_sub_cancel_left]
    dsimp only [K₀]
    rw [hw', hw, add_sub_cancel_left]
  obtain ⟨K, hd, ht⟩ := hex
  have eq := uniqueK K hd (fun t _ => congrArg (fun n : ℕ => (n : ZMod 2)) (ht t))
  rw [eq] at hd ht
  refine ⟨⟨hd, ht⟩, fun K' h' => ⟨uniqueK K' h', ?_⟩⟩
  rintro rfl t _
  rw [ht]
