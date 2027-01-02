import OMAStatements.S_oeis_a288523_c2
import Mathlib

namespace OMA.P_oeis_a288523_c2

open OMA.S_oeis_a288523_c2

/-- Encoding of a token `1 0^j` (with `j` in `1..3`). -/
def tk (j : ℕ) : List Bool :=
  if j = 1 then [true, false] else if j = 2 then [true, false, false]
  else [true, false, false, false]

/-- Image of a token under one replacement pass. -/
def im (j : ℕ) : List Bool :=
  if j = 1 then [false, true, false] else if j = 2 then [false, true, false, false]
  else [false, true, false, false, true, false, true]

/-- Token substitution. -/
def sg (j : ℕ) : List ℕ := if j = 1 then [2] else if j = 2 then [3] else [2, 1, 1]

/-- Token list of `word (m + 1)`. -/
def Ls : ℕ → List ℕ
  | 0 => []
  | m + 1 => (if m % 2 = 0 then [] else [1, 1]) ++ (Ls m).flatMap sg

theorem rw_tk (j : ℕ) (w : List Bool) :
    OMA.S_oeis_a288523_c2.rewrite (tk j ++ true :: w) = im j ++ OMA.S_oeis_a288523_c2.rewrite (true :: w) := by
  unfold tk im
  split_ifs <;> simp [OMA.S_oeis_a288523_c2.rewrite]

theorem head_true (L : List ℕ) (w : List Bool) : ∃ v, L.flatMap tk ++ true :: w = true :: v := by
  cases L with
  | nil => exact ⟨w, rfl⟩
  | cons j L =>
    have hu : ∃ u, tk j = true :: u := by
      unfold tk
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := hu
    exact ⟨u ++ L.flatMap tk ++ true :: w, by rw [List.flatMap_cons, hu]; simp⟩

theorem rw_flat (L : List ℕ) (w : List Bool) :
    OMA.S_oeis_a288523_c2.rewrite (L.flatMap tk ++ true :: w) =
      L.flatMap im ++ OMA.S_oeis_a288523_c2.rewrite (true :: w) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨v, hv⟩ := head_true L w
    rw [List.flatMap_cons, List.append_assoc, hv, rw_tk, ← hv, ih, List.flatMap_cons,
      List.append_assoc]

theorem shift (L : List ℕ) (X : List Bool) :
    L.flatMap im ++ false :: X = false :: ((L.flatMap sg).flatMap tk ++ X) := by
  induction L generalizing X with
  | nil => simp
  | cons j L ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, List.flatMap_cons, List.flatMap_append,
      List.append_assoc]
    unfold im sg
    split_ifs <;> simp [tk]

theorem word_eq (m : ℕ) : word (m + 1) =
    List.replicate (if m % 2 = 0 then 1 else 2) false ++ (Ls m).flatMap tk ++ [true, false, true] := by
  induction m with
  | zero => simp [word, Ls, OMA.S_oeis_a288523_c2.rewrite]
  | succ m ih =>
    have h101 : OMA.S_oeis_a288523_c2.rewrite [true, false, true] = [false, true, false, true] := by
      simp [OMA.S_oeis_a288523_c2.rewrite]
    obtain ⟨v, hv⟩ := head_true (Ls m) [false, true]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h1 : (m + 1) % 2 = 1 := by omega
      rw [word, ih]
      simp only [h, h1, if_true, List.replicate_one, Ls, List.nil_append, List.singleton_append,
        List.append_assoc]
      simp only [one_ne_zero, if_false, List.replicate_succ, List.replicate_zero]
      rw [List.cons_append, hv]
      simp only [OMA.S_oeis_a288523_c2.rewrite]
      rw [← hv, rw_flat, h101, shift]
      simp
    · have h1 : (m + 1) % 2 = 0 := by omega
      rw [word, ih]
      simp only [h, h1, if_true, one_ne_zero, if_false, Ls, List.replicate_succ,
        List.replicate_zero, List.append_assoc]
      simp only [List.cons_append, List.nil_append, OMA.S_oeis_a288523_c2.rewrite]
      rw [rw_flat, h101, shift]
      simp [tk]

/-- Weighted sum over a token list. -/
def W (g : ℕ → ℤ) (L : List ℕ) : ℤ := (L.map g).sum

/-- Token counts of `Ls m`. -/
def cc : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | m + 1 => ((if m % 2 = 0 then 0 else 2) + 2 * (cc m).2.2, (cc m).1 + (cc m).2.2, (cc m).2.1)

theorem W_flat (g : ℕ → ℤ) (L : List ℕ) : W g (L.flatMap sg) = W (fun j => W g (sg j)) L := by
  induction L with
  | nil => simp [W]
  | cons j L ih =>
    simp only [W] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem W_Ls (m : ℕ) : ∀ g : ℕ → ℤ, W g (Ls m) = g 1 * (cc m).1 + g 2 * (cc m).2.1 + g 3 * (cc m).2.2 := by
  induction m with
  | zero => intro g; simp [W, Ls, cc]
  | succ m ih =>
    intro g
    have e : W g (Ls (m + 1)) = W g (if m % 2 = 0 then [] else [1, 1]) + W g ((Ls m).flatMap sg) := by
      simp only [Ls, W, List.map_append, List.sum_append]
    rw [e, W_flat, ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp [h, W, sg, cc]; ring
    · simp [h, W, sg, cc]; ring

/-- Length of `word (m + 1)`. -/
def ell (m : ℕ) : ℤ := (if m % 2 = 0 then 1 else 2) + 2 * (cc m).1 + 3 * (cc m).2.1 + 4 * (cc m).2.2 + 3

theorem len_word (m : ℕ) : ((word (m + 1)).length : ℤ) = ell m := by
  have : (((Ls m).map (fun j => (tk j).length)).sum : ℤ) = W (fun j => ((tk j).length : ℤ)) (Ls m) := by
    simp only [W]
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [word_eq, List.length_append, List.length_append, List.length_replicate, List.length_flatMap,
    Nat.cast_add, Nat.cast_add, this, W_Ls]
  unfold ell
  split_ifs <;> simp [tk] <;> ring

theorem ell_rec (m : ℕ) : ell (m + 4) = ell (m + 3) + ell (m + 2) + ell (m + 1) - 2 * ell m := by
  simp only [ell, cc]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 : (m + 1) % 2 = 1 := by omega
    have h2 : (m + 2) % 2 = 0 := by omega
    have h3 : (m + 3) % 2 = 1 := by omega
    have h4 : (m + 4) % 2 = 0 := by omega
    simp only [h, h1, h2, h3, h4]
    simp
    ring
  · have h1 : (m + 1) % 2 = 0 := by omega
    have h2 : (m + 2) % 2 = 1 := by omega
    have h3 : (m + 3) % 2 = 0 := by omega
    have h4 : (m + 4) % 2 = 1 := by omega
    simp only [h, h1, h2, h3, h4]
    simp
    ring

theorem ell_ref (m : ℕ) : ell m = reference (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | k + 4, ih =>
      rw [ell_rec, ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega),
        ih (k + 3) (by omega)]
      rw [show k + 4 + 1 = k + 5 from rfl, reference]

/-! ## The generating function of the entry formula field -/

theorem parent_main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  intro n
  cases n with
  | zero => rfl
  | succ m => rw [len_word, ell_ref]

theorem len_rec (n : ℕ) : ((word (n + 5)).length : ℚ) =
    ((word (n + 4)).length : ℚ) + ((word (n + 3)).length : ℚ)
      + ((word (n + 2)).length : ℚ) - 2 * ((word (n + 1)).length : ℚ) := by
  have h4 := parent_main (n + 4)
  have h3 := parent_main (n + 3)
  have h2 := parent_main (n + 2)
  have h1 := parent_main (n + 1)
  have h5 := parent_main (n + 5)
  rw [show reference (n + 5) = reference (n + 4) + reference (n + 3) + reference (n + 2)
      - 2 * reference (n + 1) from rfl] at h5
  have e : ((word (n + 5)).length : ℤ) = ((word (n + 4)).length : ℤ)
      + ((word (n + 3)).length : ℤ) + ((word (n + 2)).length : ℤ)
      - 2 * ((word (n + 1)).length : ℤ) := by rw [h5, h4, h3, h2, h1]
  have := congrArg (fun z : ℤ => (z : ℚ)) e
  push_cast at this
  linarith [this]

theorem len_vals : ((word 0).length : ℚ) = 2 ∧ ((word 1).length : ℚ) = 4 ∧
    ((word 2).length : ℚ) = 5 ∧ ((word 3).length : ℚ) = 8 ∧ ((word 4).length : ℚ) = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · first
    | (have h := parent_main 0; rw [show reference 0 = 2 from rfl] at h; exact_mod_cast h)
    | (have h := parent_main 1; rw [show reference 1 = 4 from rfl] at h; exact_mod_cast h)
    | (have h := parent_main 2; rw [show reference 2 = 5 from rfl] at h; exact_mod_cast h)
    | (have h := parent_main 3; rw [show reference 3 = 8 from rfl] at h; exact_mod_cast h)
    | (have h := parent_main 4; rw [show reference 4 = 11 from rfl] at h; exact_mod_cast h)

open PowerSeries in
theorem gf_expand (F : PowerSeries ℚ) :
    F * (1 - X - X ^ 2 - X ^ 3 + 2 * X ^ 4) =
      C (1 : ℚ) * F - C (1 : ℚ) * (F * X ^ 1) - C (1 : ℚ) * (F * X ^ 2)
        - C (1 : ℚ) * (F * X ^ 3) + C (2 : ℚ) * (F * X ^ 4) := by
  simp only [map_one, map_ofNat]
  ring

open PowerSeries in
theorem gf_num :
    (2 + 2 * X - X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℚ) =
      C (2 : ℚ) * X ^ 0 + C (2 : ℚ) * X ^ 1 - C (1 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 3
        - C (2 : ℚ) * X ^ 4 := by
  simp only [map_one, map_ofNat]
  ring

open PowerSeries in
theorem gf_id : A * (1 - X - X ^ 2 - X ^ 3 + 2 * X ^ 4) =
    2 + 2 * X - X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := len_vals
  rw [gf_expand, gf_num]
  ext k
  simp only [A, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 5
  · interval_cases k <;> simp [v0, v1, v2, v3, v4] <;> norm_num
  · push_neg at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    have h := len_rec m
    simp only [show m + 5 - 1 = m + 4 from by omega, show m + 5 - 2 = m + 3 from by omega,
      show m + 5 - 3 = m + 2 from by omega, show m + 5 - 4 = m + 1 from by omega,
      show (1 : ℕ) ≤ m + 5 from by omega, show (2 : ℕ) ≤ m + 5 from by omega,
      show (3 : ℕ) ≤ m + 5 from by omega, show (4 : ℕ) ≤ m + 5 from by omega, if_true,
      Nat.sub_zero, coeff_C, show ¬ (m + 5 = 0) from by omega, show ¬ (m + 4 = 0) from by omega,
      show ¬ (m + 3 = 0) from by omega, show ¬ (m + 2 = 0) from by omega,
      show ¬ (m + 1 = 0) from by omega, if_false]
    split_ifs <;> first | omega | linarith

end OMA.P_oeis_a288523_c2

open OMA.S_oeis_a288523_c2 OMA.P_oeis_a288523_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288523_c2.main := ⟨parent_main, gf_id⟩
