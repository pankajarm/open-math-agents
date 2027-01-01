import OMAStatements.S_oeis_a063520_c2
import Mathlib

namespace SumDiv
open OMA.S_oeis_a063520_c2

/-- the pairs `(s, t)` that extend to a solution -/
def T (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (3 * n) ×ˢ Finset.Icc 1 (3 * n)).filter fun q =>
    q.2 ≤ q.1 ∧ n < q.1 * q.2 ∧ n * (q.1 + q.2) % (q.1 * q.2 - n) = 0 ∧ q.1 * (q.1 * q.2 - n) ≤ n * (q.1 + q.2)

def g (n : ℕ) (q : ℕ × ℕ) : ℕ × ℕ × ℕ := (n * (q.1 + q.2) / (q.1 * q.2 - n), q.1, q.2)

lemma sol_eq (n : ℕ) (hn : 1 ≤ n) : solutions n = g n '' (T n : Set (ℕ × ℕ)) := by
  ext ⟨r, s, t⟩
  simp only [solutions, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, g, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hs : 0 < s := by omega
    have hr : 0 < r := by omega
    have hst : n < s * t := by
      by_contra hc
      have : r * (s * t) ≤ r * n := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt hst
    have e : s * t - n = D + 1 := by omega
    have hr2 : n * (s + t) = r * (D + 1) := by nlinarith
    have hst3 : s * t ≤ 3 * n := by
      refine le_of_mul_le_mul_left (a := r) ?_ hr
      nlinarith
    refine ⟨s, t, ⟨⟨⟨hs, by nlinarith⟩, ⟨h1, by nlinarith⟩⟩, h2, hst, ?_, ?_⟩, ?_, rfl, rfl⟩
    · rw [e, hr2]; simp
    · rw [e, hr2]; exact Nat.mul_le_mul_right _ h3
    · rw [e, hr2]; exact Nat.mul_div_cancel _ (by omega)
  · rintro ⟨s', t', ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, h3, h4, h5, h6⟩, h7, rfl, rfl⟩
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt h4
    have e : s' * t' - n = D + 1 := by omega
    rw [e] at h5 h6 h7
    have h8 := Nat.div_add_mod (n * (s' + t')) (D + 1)
    rw [h5, h7] at h8
    refine ⟨h2, h3, ?_, ?_⟩
    · refine le_of_mul_le_mul_right (a := D + 1) ?_ (by omega)
      nlinarith
    · rw [mul_assoc, hD]; nlinarith

lemma g_inj (n : ℕ) : Function.Injective (g n) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  simp only [g, Prod.mk.injEq] at h
  rw [h.2.1, h.2.2]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (T n).card := by
  rw [a, sol_eq n hn, Set.ncard_image_of_injective _ (g_inj n), Set.ncard_coe_finset]

lemma fin (n : ℕ) (hn : 1 ≤ n) : (solutions n).Finite := by
  rw [sol_eq n hn]; exact (Finset.finite_toSet _).image _

/-- a list of solutions with different `(s, t)` bounds `a n` from below -/
lemma lower (n : ℕ) (hn : 1 ≤ n) (L : List (ℕ × ℕ × ℕ)) (hL : ∀ p ∈ L, p ∈ solutions n)
    (hd : (L.map Prod.snd).Nodup) : L.length ≤ a n := by
  classical
  have h1 : L.Nodup := List.Nodup.of_map _ hd
  rw [← List.toFinset_card_of_nodup h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (fin n hn)
  intro p hp
  exact hL p (by simpa using hp)

lemma mem (n r s t : ℕ) (h1 : 0 < t) (h2 : t ≤ s) (h3 : s ≤ r) (h4 : r * s * t = n * (r + s + t)) :
    (r, s, t) ∈ solutions n := ⟨h1, h2, h3, h4⟩

lemma caseA (k : ℕ) (hk : 5 ≤ k) : 8 ≤ a (4 * k) := by
  refine lower (4 * k) (by omega) [(4*k+4*k*(4*k+1), 4*k+1, 1), (4*k+2*k*(4*k+1), 4*k+2, 1), (4*k+k*(4*k+1), 4*k+4, 1),
    (4*k+4*(4*k+1), 5*k, 1), (4*k+2*(4*k+1), 6*k, 1), (8*k+1, 8*k, 1), (2*k+2*k*(2*k+2), 2*k+1, 2), (4*k+2, 4*k, 2)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

lemma caseB (j : ℕ) (hj : 3 ≤ j) : 8 ≤ a (4 * j + 2) := by
  refine lower (4 * j + 2) (by omega) [(4*j+2+(4*j+2)*(4*j+3), 4*j+3, 1), (4*j+2+(2*j+1)*(4*j+3), 4*j+4, 1),
    (4*j+2+2*(4*j+3), 6*j+3, 1), (8*j+5, 8*j+4, 1), (2*j+1+(2*j+1)*(2*j+3), 2*j+2, 2), (4*j+4, 4*j+2, 2),
    ((2*j+1)*(j+5), j+1, 4), (2*j+5, 2*j+1, 4)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

/-- `n = 6 i + 3` -/
lemma caseC0 (i : ℕ) (hi : 1 ≤ i) : 8 ≤ a (6 * i + 3) := by
  refine lower (6 * i + 3) (by omega) [(6*i+3+(6*i+3)*(6*i+4), 6*i+4, 1), (6*i+3+(6*i+3)*(3*i+2), 6*i+5, 1),
    (3*(6*i+3), 9*i+5, 1), (12*i+7, 12*i+6, 1), ((6*i+3)*(3*i+4), 3*i+2, 2), (6*i+5, 6*i+3, 2),
    (6*i+3+(2*i+1)*(6*i+4), 6*i+6, 1), (6*i+3+(2*i+1)*(3*i+2), 6*i+9, 1)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

/-- `n = 4 j + 3` -/
lemma caseC1 (j : ℕ) (hj : 4 ≤ j) : 8 ≤ a (4 * j + 3) := by
  refine lower (4 * j + 3) (by omega) [(4*j+3+(4*j+3)*(4*j+4), 4*j+4, 1), (4*j+3+(4*j+3)*(2*j+2), 4*j+5, 1),
    (3*(4*j+3), 6*j+5, 1), (8*j+7, 8*j+6, 1), ((4*j+3)*(2*j+4), 2*j+2, 2), (4*j+5, 4*j+3, 2),
    (4*j+3+(4*j+3)*(j+1), 4*j+7, 1), (5*(4*j+3), 5*j+4, 1)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

/-- `n = 6 i + 5` -/
lemma caseC2 (i : ℕ) (hi : 1 ≤ i) : 8 ≤ a (6 * i + 5) := by
  refine lower (6 * i + 5) (by omega) [(6*i+5+(6*i+5)*(6*i+6), 6*i+6, 1), (6*i+5+(6*i+5)*(3*i+3), 6*i+7, 1),
    (3*(6*i+5), 9*i+8, 1), (12*i+11, 12*i+10, 1), ((6*i+5)*(3*i+5), 3*i+3, 2), (6*i+7, 6*i+5, 2),
    (6*i+5+(6*i+5)*(2*i+2), 6*i+8, 1), (4*(6*i+5), 8*i+7, 1)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

/-- `n = 12 u + 1` -/
lemma caseC3 (u : ℕ) (hu : 1 ≤ u) : 8 ≤ a (12 * u + 1) := by
  refine lower (12 * u + 1) (by omega) [(12*u+1+(12*u+1)*(12*u+2), 12*u+2, 1), (12*u+1+(12*u+1)*(6*u+1), 12*u+3, 1),
    (3*(12*u+1), 18*u+2, 1), (24*u+3, 24*u+2, 1), ((12*u+1)*(6*u+3), 6*u+1, 2), (12*u+3, 12*u+1, 2),
    ((12*u+1)*(2*u+2), 4*u+1, 3), (12*u+1, 6*u+2, 3)] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine mem _ _ _ _ (by omega) (by omega) (by nlinarith) (by ring)
  · simp; omega

lemma small : ∀ n ∈ Finset.Icc 5 20, 8 ≤ (T n).card := by decide +kernel

lemma ge8 (n : ℕ) (hn : 5 ≤ n) : 8 ≤ a n := by
  by_cases h : n ≤ 20
  · rw [a_eq n (by omega)]; exact small n (Finset.mem_Icc.2 ⟨hn, h⟩)
  · have : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3 ∨ n % 6 = 3 ∨ n % 6 = 5 ∨ n % 12 = 1 := by omega
    rcases this with h1 | h1 | h1 | h1 | h1 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      exact caseA k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      exact caseB k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      exact caseC1 k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
      exact caseC0 k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 5 := ⟨n / 6, by omega⟩
      exact caseC2 k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 12 * k + 1 := ⟨n / 12, by omega⟩
      exact caseC3 k (by omega)

lemma vals : (List.range 12).map (fun i => a (i + 1)) = [1, 3, 6, 5, 8, 8, 8, 14, 13, 9, 14, 17] := by
  rw [List.map_congr_left (fun i _ => a_eq (i + 1) (by omega))]
  decide +kernel

lemma avoid (n : ℕ) (hn : 1 ≤ n) : a n ≠ 2 ∧ a n ≠ 4 ∧ a n ≠ 7 := by
  by_cases h : 5 ≤ n
  · have := ge8 n h; omega
  · have h4 : ∀ m ∈ Finset.Icc 1 4, (T m).card ≠ 2 ∧ (T m).card ≠ 4 ∧ (T m).card ≠ 7 := by decide +kernel
    rw [a_eq n hn]
    exact h4 n (Finset.mem_Icc.2 ⟨hn, by omega⟩)

end SumDiv

theorem OMA.solution : type_of% @OMA.S_oeis_a063520_c2.main :=
  ⟨SumDiv.vals, SumDiv.ge8, SumDiv.avoid⟩
