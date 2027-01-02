import OMAStatements.S_mo_290035_c2
import Mathlib.Init

open OMA.S_mo_290035_c2

theorem OMA.solution : type_of% @OMA.S_mo_290035_c2.main := by
  have mono : ∀ a b : Fin 3, a.val ≤ b.val → (collapse a).val ≤ (collapse b).val := by
    decide
  have mono' : ∀ a b : Fin 2, a.val ≤ b.val → (includeEnds a).val ≤ (includeEnds b).val := by
    decide
  have sec : ∀ x, collapse (includeEnds x) = x := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · intro n s hs i j hij
      exact mono _ _ (hs i j hij)
    · intro n m s p hs hp
      rfl
  · intro n s hs
    constructor
    · intro i j hij
      exact mono' _ _ (hs i j hij)
    · funext i
      exact sec (s i)
  · intro F hF he n s hs
    have e := hF.2 2 n id s (fun _ _ h => h) hs
    rw [he] at e
    exact e
  · intro n
    constructor
    · intro i j h
      unfold bar
      by_cases hi : i.val = 0
      · rw [if_pos hi]
        exact Nat.zero_le _
      by_cases hj : j.val = 0
      · omega
      rw [if_neg hi,if_neg hj]
      split <;> split <;> first | decide | omega
    · constructor
      · intro i hi
        change collapse (bar n i) = 0
        unfold bar
        split
        · rfl
        · rfl
      · change collapse (bar n ⟨n+2,by omega⟩) = 1
        unfold bar
        rw [if_neg (by simp), if_neg (by simp)]
        rfl
  · rintro ⟨s,h,g⟩
    have h1 : s 1 = 1 := congrArg Prod.snd h
    have h2 : s 1 = 0 := congrArg Prod.fst g
    omega
