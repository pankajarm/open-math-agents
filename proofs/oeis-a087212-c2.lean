import OMAStatements.S_oeis_a087212_c2
import Mathlib

namespace OMA.P087212c2

open OMA.S_oeis_a087212_c2

/-- Reading a little-endian-free digit list left to right. -/
private def val (l : List ℕ) : ℕ := l.foldl (fun acc d => acc * 10 + d) 0

private lemma val_concat (l : List ℕ) (x : ℕ) : val (l ++ [x]) = val l * 10 + x := by
  simp [val, List.foldl_append]

private lemma val_ofFn_succ (n : ℕ) (f : Fin (n + 1) → ℕ) :
    val (List.ofFn f) = val (List.ofFn fun i : Fin n => f i.castSucc) * 10 + f (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, val_concat]

private lemma digit_lt (d : Fin 9) : digit d < 10 := by
  have := d.isLt
  simp [digit]
  omega

private lemma digit_pos (d : Fin 9) : 1 ≤ digit d := by simp [digit]

private lemma row_last (n : ℕ) (row : Fin (n + 1) → Fin 9) :
    rowNumber (n + 1) row % 10 = digit (row (Fin.last n)) := by
  have h : rowNumber (n + 1) row
      = val (List.ofFn fun i : Fin n => digit (row i.castSucc)) * 10
        + digit (row (Fin.last n)) := val_ofFn_succ n (fun i => digit (row i))
  have hd := digit_lt (row (Fin.last n))
  omega

private lemma row_last2 (n : ℕ) (row : Fin (n + 2) → Fin 9) :
    rowNumber (n + 2) row % 100
      = 10 * digit (row (Fin.castSucc (Fin.last n))) + digit (row (Fin.last (n + 1))) := by
  have h1 : rowNumber (n + 2) row
      = val (List.ofFn fun i : Fin (n + 1) => digit (row i.castSucc)) * 10
        + digit (row (Fin.last (n + 1))) := val_ofFn_succ (n + 1) (fun i => digit (row i))
  have h2 : val (List.ofFn fun i : Fin (n + 1) => digit (row i.castSucc))
      = val (List.ofFn fun i : Fin n => digit (row i.castSucc.castSucc)) * 10
        + digit (row (Fin.castSucc (Fin.last n))) :=
    val_ofFn_succ n (fun i => digit (row i.castSucc))
  have hd0 := digit_lt (row (Fin.last (n + 1)))
  have hd1 := digit_lt (row (Fin.castSucc (Fin.last n)))
  rw [h1, h2]
  omega

private lemma sq_mod_ten (m : ℕ) (h : IsSquare m) :
    m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 4 ∨ m % 10 = 5 ∨ m % 10 = 6 ∨ m % 10 = 9 := by
  obtain ⟨k, hk⟩ := h
  have hmod : m % 10 = (k % 10) * (k % 10) % 10 := by rw [hk, Nat.mul_mod]
  obtain ⟨r, hrlt, hr⟩ : ∃ r, r < 10 ∧ k % 10 = r := ⟨k % 10, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [hr] at hmod
  interval_cases r <;> omega

private lemma sq_mod_hundred (m : ℕ) (h : IsSquare m) (h5 : m % 10 = 5) : m % 100 = 25 := by
  obtain ⟨k, hk⟩ := h
  have hmod : m % 10 = (k % 10) * (k % 10) % 10 := by rw [hk, Nat.mul_mod]
  have hk5 : k % 10 = 5 := by
    obtain ⟨r, hrlt, hr⟩ : ∃ r, r < 10 ∧ k % 10 = r := ⟨k % 10, Nat.mod_lt _ (by norm_num), rfl⟩
    rw [hr] at hmod
    interval_cases r <;> omega
  obtain ⟨t, ht⟩ : ∃ t, k = 10 * t + 5 := ⟨k / 10, by omega⟩
  subst ht
  have hexp : (10 * t + 5) * (10 * t + 5) = 100 * (t * t + t) + 25 := by ring
  rw [hexp] at hk
  obtain ⟨y, hy⟩ : ∃ y, t * t + t = y := ⟨_, rfl⟩
  rw [hy] at hk
  omega

private lemma col_digits (n : ℕ) (g : Fin (n + 1) → Fin (n + 1) → Fin 9)
    (hv : IsValid (n + 1) g) (i : Fin (n + 1)) :
    digit (g i (Fin.last n)) = 1 ∨ digit (g i (Fin.last n)) = 4 ∨
      digit (g i (Fin.last n)) = 5 ∨ digit (g i (Fin.last n)) = 6 ∨
      digit (g i (Fin.last n)) = 9 := by
  have hs := sq_mod_ten _ (hv.1 i)
  have he := row_last n (g i)
  have hp := digit_pos (g i (Fin.last n))
  omega

private lemma row_digits (n : ℕ) (g : Fin (n + 1) → Fin (n + 1) → Fin 9)
    (hv : IsValid (n + 1) g) (j : Fin (n + 1)) :
    digit (g (Fin.last n) j) = 1 ∨ digit (g (Fin.last n) j) = 4 ∨
      digit (g (Fin.last n) j) = 5 ∨ digit (g (Fin.last n) j) = 6 ∨
      digit (g (Fin.last n) j) = 9 := by
  have hs := sq_mod_ten _ (hv.2 j)
  have he := row_last n (fun i => g i j)
  have hp := digit_pos (g (Fin.last n) j)
  omega

private lemma corner (n : ℕ) (g : Fin (n + 2) → Fin (n + 2) → Fin 9) (hv : IsValid (n + 2) g) :
    digit (g (Fin.last (n + 1)) (Fin.last (n + 1))) ≠ 5 := by
  intro h5
  have hrow : IsSquare (rowNumber (n + 2) (g (Fin.last (n + 1)))) := hv.1 (Fin.last (n + 1))
  have hten : rowNumber (n + 2) (g (Fin.last (n + 1))) % 10 = 5 := by
    rw [row_last (n + 1) (g (Fin.last (n + 1)))]
    exact h5
  have hhun := sq_mod_hundred _ hrow hten
  have htwo := row_last2 n (g (Fin.last (n + 1)))
  have hd : digit (g (Fin.last (n + 1)) (Fin.castSucc (Fin.last n))) = 2 := by omega
  have hbad := row_digits (n + 1) g hv (Fin.castSucc (Fin.last n))
  omega

private lemma one_by_one (g : Fin 1 → Fin 1 → Fin 9) :
    IsValid 1 g ↔ (digit (g 0 0) = 1 ∨ digit (g 0 0) = 4 ∨ digit (g 0 0) = 9) := by
  have hrow : rowNumber 1 (g 0) = digit (g 0 0) := by simp [rowNumber]
  have hcol : rowNumber 1 (fun i => g i 0) = digit (g 0 0) := by simp [rowNumber]
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := hv.1 0
    rw [hrow] at hk
    have hub : digit (g 0 0) < 10 := digit_lt _
    have hlb : 1 ≤ digit (g 0 0) := digit_pos _
    have hk3 : k ≤ 3 := by
      by_contra hcon
      simp only [Nat.not_le] at hcon
      have : 4 * 4 ≤ k * k := Nat.mul_le_mul hcon hcon
      omega
    interval_cases k <;> omega
  · intro h
    have hsq : IsSquare (digit (g 0 0)) := by
      rcases h with h | h | h
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
      · exact ⟨3, by omega⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have : i = 0 := Subsingleton.elim _ _
      subst this
      rw [hrow]
      exact hsq
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      rw [hcol]
      exact hsq

private lemma isValid2_of (g : Fin 2 → Fin 2 → Fin 9)
    (h0 : ∃ k, rowNumber 2 (g 0) = k * k) (h1 : ∃ k, rowNumber 2 (g 1) = k * k)
    (h2 : ∃ k, rowNumber 2 (fun i => g i 0) = k * k)
    (h3 : ∃ k, rowNumber 2 (fun i => g i 1) = k * k) : IsValid 2 g := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
  · fin_cases j
    · exact h2
    · exact h3

private lemma ex1 : IsValid 2 ![![0, 5], ![5, 3]] :=
  isValid2_of _ ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩

private lemma ex2 : IsValid 2 ![![2, 5], ![5, 3]] :=
  isValid2_of _ ⟨6, by decide⟩ ⟨8, by decide⟩ ⟨6, by decide⟩ ⟨8, by decide⟩

private lemma ex3 : IsValid 2 ![![7, 0], ![0, 5]] :=
  isValid2_of _ ⟨9, by decide⟩ ⟨4, by decide⟩ ⟨9, by decide⟩ ⟨4, by decide⟩

private lemma ex4 : IsValid 2 ![![5, 3], ![3, 8]] :=
  isValid2_of _ ⟨8, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨7, by decide⟩

end OMA.P087212c2

open OMA.P087212c2 OMA.S_oeis_a087212_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087212_c2.main :=
  ⟨fun n g hv i => ⟨col_digits n g hv i, row_digits n g hv i⟩, corner, one_by_one,
    ⟨ex1, ex2, ex3, ex4⟩⟩
