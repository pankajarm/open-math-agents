import OMAStatements.S_mo_120436_c2
import Mathlib

namespace P120436

open OMA.S_mo_120436_c2

lemma key (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    2 * (l.map (fun x => x.choose 2)).sum < l.prod ^ 2 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx : 2 ≤ x := hl x (by simp)
    have ht := ih (fun y hy => hl y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hc : 2 * x.choose 2 = x * (x - 1) := by
      rw [Nat.choose_two_right]
      have : 2 ∣ x * (x - 1) := by
        rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (x - 1), by rw [hr]; ring⟩
        · refine ⟨x * r, ?_⟩
          rw [hr]; simp; ring
      exact Nat.mul_div_cancel' this
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hc
    set P := t.prod
    set S := (t.map (fun x => x.choose 2)).sum
    have hP : 1 ≤ P ^ 2 := by omega
    nlinarith

lemma nonempty (n : ℕ) : {p | ∃ l, Rep n l ∧ l.prod = p}.Nonempty :=
  ⟨_, List.replicate n 2, ⟨fun x hx => by rw [List.eq_of_mem_replicate hx], by simp⟩, rfl⟩

lemma lower (n : ℕ) : 2 * n < minProd n ^ 2 := by
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := Nat.sInf_mem (nonempty n)
  have := key l h1
  rw [h2, h3] at this
  exact this

lemma exact_val (k : ℕ) (hk : 2 ≤ k) : minProd (k.choose 2) = k := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨[k], ⟨by simpa using hk, by simp⟩, by simp⟩
  · have h := lower (k.choose 2)
    have hc : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      have : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (k - 1), by rw [hr]; ring⟩
        · refine ⟨k * r, ?_⟩
          rw [hr]; simp; ring
      exact Nat.mul_div_cancel' this
    rw [hc] at h
    by_contra hcon
    push Not at hcon
    obtain ⟨y, rfl⟩ : ∃ y, k = y + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    have : minProd ((y + 1).choose 2) ≤ y := by omega
    have := Nat.pow_le_pow_left this 2
    nlinarith

end P120436

theorem OMA.solution : type_of% @OMA.S_mo_120436_c2.main :=
  ⟨P120436.lower, P120436.exact_val⟩
