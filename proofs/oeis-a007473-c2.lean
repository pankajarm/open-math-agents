import OMAStatements.S_oeis_a007473_c2
import Mathlib.Init

open OMA.S_oeis_a007473_c2

private theorem stable (L : List Nat) (f : Nat → Nat)
    (h : ∀ m ∈ L, 12 < m) (n : Nat) (hn : n ≤ 12) : expand L f n = f n := by
  induction L generalizing f with
  | nil => rfl
  | cons m L ih =>
    have hm := h m (by simp)
    change expand L (divide (m-1) f) n = f n
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),divide,if_neg (by omega)]

private theorem coeffs :
    (List.range 13).map (series degrees) =
      [1,1,2,3,6,10,19,33,60,104,184,316,548] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a007473_c2.main := by
  constructor
  · intro d f g
    constructor
    · intro h
      funext n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rw [h,divide]
        split
        · rw [ih _ (by omega : n-(d+1) < n)]
        · simp
    · rintro rfl n
      rw [divide]
      split <;> simp
  · intro L h
    rw [← coeffs]
    apply List.map_congr_left
    intro n hn
    have hl := List.mem_range.mp hn
    unfold series expand
    rw [List.foldl_append]
    exact stable L _ h n (by omega)
