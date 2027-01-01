import OMAStatements.S_mo_421544_c2
import Mathlib.Data.Fin.Basic

open OMA.S_mo_421544_c2

theorem OMA.solution : type_of% @OMA.S_mo_421544_c2.main := by
  intro E v he hz hs
  have hc : ∀ n a, cert E n a ↔ a = v n := by
    intro n a
    constructor
    · rintro ⟨s, rfl, h0, h1⟩
      have aux : ∀ j : ℕ, ∀ hj : j < n+1, s ⟨j,hj⟩ = v j := by
        intro j
        induction j with
        | zero =>
          intro hj
          exact he _ _ fun x => iff_of_false (h0 x) (hz x)
        | succ k ih =>
          intro hj
          have hk : k < n := Nat.lt_of_succ_lt_succ hj
          apply he
          intro x
          refine (h1 ⟨k,hk⟩ x).trans (Iff.trans ?_ (hs k x).symm)
          have eh : s (Fin.castSucc (⟨k,hk⟩ : Fin n)) = v k := ih _
          rw [eh]
      exact aux n (Nat.lt_succ_self _)
    · rintro rfl
      exact ⟨fun j => v j.val, rfl, hz, fun j x => hs j.val x⟩
  have hd : ∀ n, diag E n ↔ ¬ E (v n) n := by
    intro n
    constructor
    · rintro ⟨a,ha,h⟩
      rwa [← (hc n a).mp ha]
    · intro h
      exact ⟨v n,(hc n _).mpr rfl,h⟩
  refine ⟨hc,hd,?_⟩
  rintro ⟨a,ha⟩
  exact iff_not_self ((ha a).symm.trans (hd a))
