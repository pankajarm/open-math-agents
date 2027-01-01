import OMAStatements.S_oeis_a328279_c2

open OMA.S_oeis_a328279_c2

namespace OMA.P_oeis_a328279_c2

lemma rep_succ (u : ℕ) : rep (u + 1) = 100 * rep u + 1 := by simp [rep]

/-- Hasler formula at 8 * u + 10. -/
lemma v2 (u : ℕ) : hasler (8 * u + 10) = 17000 * rep u + 182 := by
  unfold hasler
  have e1 : (8 * u + 10 - 10) / 4 = 2 * u := by omega
  have e2 : (8 * u + 10 - 10) % 4 = 0 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1, e2, show (2 * u) / 2 = u from by omega]
  · rw [e1] at hd
    omega

/-- Hasler formula at 8 * u + 11. -/
lemma v3 (u : ℕ) : hasler (8 * u + 11) = 26000 * rep u + 273 := by
  unfold hasler
  have e1 : (8 * u + 11 - 10) / 4 = 2 * u := by omega
  have e2 : (8 * u + 11 - 10) % 4 = 1 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1, e2, show (2 * u) / 2 = u from by omega]
  · rw [e1] at hd
    omega

/-- Hasler formula at 8 * u + 12. -/
lemma v4 (u : ℕ) : hasler (8 * u + 12) = 35000 * rep u + 364 := by
  unfold hasler
  have e1 : (8 * u + 12 - 10) / 4 = 2 * u := by omega
  have e2 : (8 * u + 12 - 10) % 4 = 2 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1, e2, show (2 * u) / 2 = u from by omega]
  · rw [e1] at hd
    omega

/-- Hasler formula at 8 * u + 13. -/
lemma v5 (u : ℕ) : hasler (8 * u + 13) = 44000 * rep u + 455 := by
  unfold hasler
  have e1 : (8 * u + 13 - 10) / 4 = 2 * u := by omega
  have e2 : (8 * u + 13 - 10) % 4 = 3 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1, e2, show (2 * u) / 2 = u from by omega]
  · rw [e1] at hd
    omega

/-- Hasler formula at 8 * u + 14. -/
lemma v6 (u : ℕ) : hasler (8 * u + 14) = 170000 * rep u + 1728 := by
  unfold hasler
  have e1 : (8 * u + 14 - 10) / 4 = 2 * u + 1 := by omega
  have e2 : (8 * u + 14 - 10) % 4 = 0 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1] at hd
    omega
  · rw [e1, e2, show (2 * u + 1 + 1) / 2 = u + 1 from by omega, rep_succ]
    norm_num
    ring

/-- Hasler formula at 8 * u + 15. -/
lemma v7 (u : ℕ) : hasler (8 * u + 15) = 260000 * rep u + 2637 := by
  unfold hasler
  have e1 : (8 * u + 15 - 10) / 4 = 2 * u + 1 := by omega
  have e2 : (8 * u + 15 - 10) % 4 = 1 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1] at hd
    omega
  · rw [e1, e2, show (2 * u + 1 + 1) / 2 = u + 1 from by omega, rep_succ]
    norm_num
    ring

/-- Hasler formula at 8 * u + 16. -/
lemma v8 (u : ℕ) : hasler (8 * u + 16) = 350000 * rep u + 3546 := by
  unfold hasler
  have e1 : (8 * u + 16 - 10) / 4 = 2 * u + 1 := by omega
  have e2 : (8 * u + 16 - 10) % 4 = 2 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1] at hd
    omega
  · rw [e1, e2, show (2 * u + 1 + 1) / 2 = u + 1 from by omega, rep_succ]
    norm_num
    ring

/-- Hasler formula at 8 * u + 17. -/
lemma v9 (u : ℕ) : hasler (8 * u + 17) = 440000 * rep u + 4455 := by
  unfold hasler
  have e1 : (8 * u + 17 - 10) / 4 = 2 * u + 1 := by omega
  have e2 : (8 * u + 17 - 10) % 4 = 3 := by omega
  split_ifs with hc hd
  · omega
  · rw [e1] at hd
    omega
  · rw [e1, e2, show (2 * u + 1 + 1) / 2 = u + 1 from by omega, rep_succ]
    norm_num
    ring

/-- The order-nine recurrence on the eight residue classes above index 18. -/
lemma stepRec (u e : ℕ) (he : e < 8) :
    (hasler (8 * u + 19 + e) : ℤ) = hasler (8 * u + 18 + e) + 9 * hasler (8 * u + 15 + e)
      - 9 * hasler (8 * u + 14 + e) + 10 * hasler (8 * u + 11 + e) - 10 * hasler (8 * u + 10 + e) := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- e = 0
    rw [show 8 * u + 19 + 0 = 8 * (u + 1) + 11 from by ring, v3 (u + 1)]
    rw [show 8 * u + 18 + 0 = 8 * (u + 1) + 10 from by ring, v2 (u + 1)]
    rw [show 8 * u + 15 + 0 = 8 * u + 15 from by ring, v7 u]
    rw [show 8 * u + 14 + 0 = 8 * u + 14 from by ring, v6 u]
    rw [show 8 * u + 11 + 0 = 8 * u + 11 from by ring, v3 u]
    rw [show 8 * u + 10 + 0 = 8 * u + 10 from by ring, v2 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 1
    rw [show 8 * u + 19 + 1 = 8 * (u + 1) + 12 from by ring, v4 (u + 1)]
    rw [show 8 * u + 18 + 1 = 8 * (u + 1) + 11 from by ring, v3 (u + 1)]
    rw [show 8 * u + 15 + 1 = 8 * u + 16 from by ring, v8 u]
    rw [show 8 * u + 14 + 1 = 8 * u + 15 from by ring, v7 u]
    rw [show 8 * u + 11 + 1 = 8 * u + 12 from by ring, v4 u]
    rw [show 8 * u + 10 + 1 = 8 * u + 11 from by ring, v3 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 2
    rw [show 8 * u + 19 + 2 = 8 * (u + 1) + 13 from by ring, v5 (u + 1)]
    rw [show 8 * u + 18 + 2 = 8 * (u + 1) + 12 from by ring, v4 (u + 1)]
    rw [show 8 * u + 15 + 2 = 8 * u + 17 from by ring, v9 u]
    rw [show 8 * u + 14 + 2 = 8 * u + 16 from by ring, v8 u]
    rw [show 8 * u + 11 + 2 = 8 * u + 13 from by ring, v5 u]
    rw [show 8 * u + 10 + 2 = 8 * u + 12 from by ring, v4 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 3
    rw [show 8 * u + 19 + 3 = 8 * (u + 1) + 14 from by ring, v6 (u + 1)]
    rw [show 8 * u + 18 + 3 = 8 * (u + 1) + 13 from by ring, v5 (u + 1)]
    rw [show 8 * u + 15 + 3 = 8 * (u + 1) + 10 from by ring, v2 (u + 1)]
    rw [show 8 * u + 14 + 3 = 8 * u + 17 from by ring, v9 u]
    rw [show 8 * u + 11 + 3 = 8 * u + 14 from by ring, v6 u]
    rw [show 8 * u + 10 + 3 = 8 * u + 13 from by ring, v5 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 4
    rw [show 8 * u + 19 + 4 = 8 * (u + 1) + 15 from by ring, v7 (u + 1)]
    rw [show 8 * u + 18 + 4 = 8 * (u + 1) + 14 from by ring, v6 (u + 1)]
    rw [show 8 * u + 15 + 4 = 8 * (u + 1) + 11 from by ring, v3 (u + 1)]
    rw [show 8 * u + 14 + 4 = 8 * (u + 1) + 10 from by ring, v2 (u + 1)]
    rw [show 8 * u + 11 + 4 = 8 * u + 15 from by ring, v7 u]
    rw [show 8 * u + 10 + 4 = 8 * u + 14 from by ring, v6 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 5
    rw [show 8 * u + 19 + 5 = 8 * (u + 1) + 16 from by ring, v8 (u + 1)]
    rw [show 8 * u + 18 + 5 = 8 * (u + 1) + 15 from by ring, v7 (u + 1)]
    rw [show 8 * u + 15 + 5 = 8 * (u + 1) + 12 from by ring, v4 (u + 1)]
    rw [show 8 * u + 14 + 5 = 8 * (u + 1) + 11 from by ring, v3 (u + 1)]
    rw [show 8 * u + 11 + 5 = 8 * u + 16 from by ring, v8 u]
    rw [show 8 * u + 10 + 5 = 8 * u + 15 from by ring, v7 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 6
    rw [show 8 * u + 19 + 6 = 8 * (u + 1) + 17 from by ring, v9 (u + 1)]
    rw [show 8 * u + 18 + 6 = 8 * (u + 1) + 16 from by ring, v8 (u + 1)]
    rw [show 8 * u + 15 + 6 = 8 * (u + 1) + 13 from by ring, v5 (u + 1)]
    rw [show 8 * u + 14 + 6 = 8 * (u + 1) + 12 from by ring, v4 (u + 1)]
    rw [show 8 * u + 11 + 6 = 8 * u + 17 from by ring, v9 u]
    rw [show 8 * u + 10 + 6 = 8 * u + 16 from by ring, v8 u]
    simp only [rep_succ]
    push_cast
    ring
  · -- e = 7
    rw [show 8 * u + 19 + 7 = 8 * (u + 1 + 1) + 10 from by ring, v2 (u + 1 + 1)]
    rw [show 8 * u + 18 + 7 = 8 * (u + 1) + 17 from by ring, v9 (u + 1)]
    rw [show 8 * u + 15 + 7 = 8 * (u + 1) + 14 from by ring, v6 (u + 1)]
    rw [show 8 * u + 14 + 7 = 8 * (u + 1) + 13 from by ring, v5 (u + 1)]
    rw [show 8 * u + 11 + 7 = 8 * (u + 1) + 10 from by ring, v2 (u + 1)]
    rw [show 8 * u + 10 + 7 = 8 * u + 17 from by ring, v9 u]
    simp only [rep_succ]
    push_cast
    ring

/-- The recurrence at every index from 19 on. -/
lemma recAll (n : ℕ) (hn : 19 ≤ n) :
    (hasler n : ℤ) = hasler (n - 1) + 9 * hasler (n - 4) - 9 * hasler (n - 5) + 10 * hasler (n - 8) - 10 * hasler (n - 9) := by
  obtain ⟨u, e, he, hne⟩ : ∃ u e, e < 8 ∧ n = 8 * u + 19 + e :=
    ⟨(n - 19) / 8, (n - 19) % 8, by omega, by omega⟩
  have h1 : n - 1 = 8 * u + 18 + e := by omega
  have h4 : n - 4 = 8 * u + 15 + e := by omega
  have h5 : n - 5 = 8 * u + 14 + e := by omega
  have h8 : n - 8 = 8 * u + 11 + e := by omega
  have h9 : n - 9 = 8 * u + 10 + e := by omega
  rw [h1, h4, h5, h8, h9, hne]
  exact stepRec u e he

/-- The same combination at index 18 misses by 460. -/
lemma gap18 :
    (hasler 18 : ℤ) - (hasler 17 + 9 * hasler 14 - 9 * hasler 13 + 10 * hasler 10 - 10 * hasler 9) = -460 := by
  have q18 : hasler 18 = 17182 := by decide
  have q17 : hasler 17 = 4455 := by decide
  have q14 : hasler 14 = 1728 := by decide
  have q13 : hasler 13 = 455 := by decide
  have q10 : hasler 10 = 182 := by decide
  have q9 : hasler 9 = 9 := by decide
  rw [q18, q17, q14, q13, q10, q9]
  norm_num

/-- The 40 printed terms. -/
lemma dataOK : ∀ i, i < 40 → hasler (i + 1) = dataList.getD i 0 := by decide

end OMA.P_oeis_a328279_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a328279_c2.main :=
  ⟨OMA.P_oeis_a328279_c2.dataOK, OMA.P_oeis_a328279_c2.recAll, OMA.P_oeis_a328279_c2.gap18⟩
