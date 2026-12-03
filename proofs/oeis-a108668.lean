import OMAStatements.S_oeis_a108668
import Mathlib

namespace OMA.W222

open OMA.S_oeis_a108668

theorem eraseAt_eq (deleted : Finset ℕ) (i : ℕ)
    (h : ∀ j, i + 1 ≤ j → j ≤ i + digit i + 1 → j ∉ deleted) :
    eraseAt deleted i = i + digit i + 1 := by
  unfold eraseAt
  simp only
  rw [List.filter_append]
  have hf : (List.range' (i + 1) (digit i + 1)).filter (fun j => decide (j ∉ deleted)) =
      List.range' (i + 1) (digit i + 1) := by
    rw [List.filter_eq_self]
    intro a ha
    rw [List.mem_range'_1] at ha
    simpa using h a (by omega) (by omega)
  rw [hf, List.getElem?_append_left (by simp)]
  rw [List.getElem?_range' (by omega)]
  simp
  omega

theorem len_le (n : ℕ) (hs : survivor n) : (decimal n).length ≤ 10 := by
  by_contra hlen
  push Not at hlen
  obtain ⟨hblock, -, -⟩ := hs
  have hd : digit (begins n) < 10 := Nat.mod_lt _ (by norm_num)
  have hnot : ∀ j, begins n + 1 ≤ j → j ≤ begins n + digit (begins n) + 1 →
      j ∉ erasures (begins n) := by
    intro j h1 h2 hj
    exact hblock j (by omega) (by omega) ⟨_, hj⟩
  have hb : begins n ∉ erasures (begins n) := fun hj =>
    hblock (begins n) le_rfl (by omega) ⟨_, hj⟩
  have hmem : begins n + digit (begins n) + 1 ∈ erasures (begins n + 1) := by
    show begins n + digit (begins n) + 1 ∈
      (if begins n ∈ erasures (begins n) then erasures (begins n)
        else insert (eraseAt (erasures (begins n)) (begins n)) (erasures (begins n)))
    rw [if_neg hb, eraseAt_eq _ _ hnot]
    exact Finset.mem_insert_self _ _
  exact hblock _ (by omega) (by omega) ⟨_, hmem⟩

theorem lt_pow (n : ℕ) (hs : survivor n) : n < 10 ^ 10 := by
  have h := len_le n hs
  by_cases h0 : n = 0
  · subst h0; norm_num
  · simp only [decimal, if_neg h0, List.length_reverse] at h
    exact lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) h)

end OMA.W222

theorem OMA.solution : type_of% @OMA.S_oeis_a108668.main :=
  (Set.finite_Iio (10 ^ 10)).subset fun n hn => OMA.W222.lt_pow n hn
