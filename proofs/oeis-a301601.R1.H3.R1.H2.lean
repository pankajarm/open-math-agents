import OMAReductions.R_oeis_a301601_R1_H3_R1

/-!
The bounded products in @Qwert-ly's reduction of A301601. The sequence is
due to Seiichi Manyama and the conjecture to Jon E. Schoenfield. Statement
by @mradon1337 and first reduction by @corentingenton.

Following the scaling observation in A301601 and @wzwzwz9394's desk note,
it suffices to exhibit representations for divisors. The list below was
generated independently by searching seven summands against a table of
four-term sums. Lean checks all entries and the full coverage separately.
-/

namespace SixthPowerCover

open OMA.S_oeis_a301601

private def certificates : List (ℕ × List ℕ) :=
  [(18, [2, 5, 5, 5, 7, 7, 9, 9, 10, 14, 17]),
   (19, [1, 7, 7, 7, 8, 12, 13, 13, 13, 13, 17]),
   (30, [1, 2, 7, 7, 9, 12, 17, 17, 19, 23, 28]),
   (31, [3, 4, 7, 7, 11, 11, 13, 13, 23, 25, 28]),
   (32, [7, 7, 7, 17, 17, 17, 18, 20, 20, 25, 29]),
   (33, [1, 8, 8, 8, 8, 12, 14, 14, 14, 24, 32]),
   (34, [1, 1, 2, 5, 7, 7, 12, 17, 23, 28, 31]),
   (37, [7, 7, 8, 13, 13, 13, 15, 23, 25, 26, 35]),
   (39, [3, 3, 7, 11, 11, 19, 25, 26, 28, 29, 35]),
   (41, [7, 11, 11, 16, 17, 19, 21, 29, 29, 34, 35]),
   (42, [7, 7, 12, 13, 14, 14, 17, 23, 31, 31, 39]),
   (43, [2, 2, 2, 10, 11, 14, 22, 22, 22, 28, 42]),
   (44, [7, 14, 14, 17, 17, 19, 19, 27, 31, 32, 41]),
   (45, [1, 7, 7, 13, 15, 21, 23, 25, 25, 26, 44]),
   (46, [6, 7, 13, 13, 14, 17, 19, 19, 25, 35, 44]),
   (47, [1, 1, 5, 5, 7, 7, 23, 26, 28, 39, 43]),
   (49, [2, 8, 15, 25, 29, 31, 35, 35, 35, 35, 41]),
   (50, [7, 11, 11, 16, 17, 21, 23, 26, 26, 31, 49]),
   (51, [2, 3, 5, 7, 7, 15, 25, 25, 25, 38, 49]),
   (52, [1, 1, 7, 13, 14, 17, 20, 24, 31, 41, 49]),
   (53, [2, 5, 14, 19, 19, 19, 23, 29, 35, 35, 51]),
   (55, [1, 5, 14, 19, 23, 32, 35, 35, 37, 37, 51]),
   (56, [5, 5, 8, 9, 22, 28, 35, 35, 35, 37, 53]),
   (58, [1, 2, 5, 5, 5, 14, 17, 20, 35, 35, 57]),
   (59, [1, 7, 14, 15, 16, 19, 35, 37, 41, 47, 53]),
   (61, [4, 20, 22, 22, 22, 22, 28, 28, 34, 35, 60]),
   (63, [7, 7, 7, 23, 24, 30, 31, 31, 35, 43, 61]),
   (65, [8, 11, 13, 15, 19, 23, 31, 35, 35, 49, 62]),
   (67, [8, 10, 20, 22, 28, 28, 29, 42, 44, 44, 64]),
   (69, [8, 10, 10, 14, 20, 27, 28, 32, 34, 42, 68]),
   (70, [1, 7, 7, 7, 13, 13, 16, 33, 35, 50, 68]),
   (71, [6, 10, 10, 14, 20, 20, 22, 25, 28, 46, 70]),
   (73, [1, 5, 7, 14, 25, 27, 35, 37, 37, 50, 71]),
   (77, [8, 8, 12, 14, 14, 14, 14, 16, 19, 50, 76]),
   (79, [5, 11, 11, 11, 17, 17, 27, 34, 35, 56, 77]),
   (81, [14, 14, 17, 22, 22, 24, 28, 34, 36, 50, 80]),
   (85, [7, 9, 11, 20, 29, 35, 35, 37, 50, 55, 83]),
   (87, [5, 7, 9, 15, 19, 23, 35, 35, 38, 53, 86]),
   (91, [5, 10, 13, 19, 21, 34, 49, 49, 49, 55, 89]),
   (105, [5, 21, 23, 28, 29, 35, 35, 36, 47, 71, 103]),
   (115, [1, 7, 7, 11, 11, 25, 37, 37, 49, 68, 114]),
   (119, [9, 14, 28, 44, 44, 50, 64, 64, 70, 70, 116]),
   (121, [8, 11, 17, 17, 35, 35, 38, 41, 41, 81, 119]),
   (125, [5, 7, 17, 17, 21, 29, 43, 44, 49, 73, 124]),
   (143, [7, 13, 17, 19, 47, 49, 51, 56, 71, 73, 142]),
   (145, [4, 16, 20, 32, 32, 47, 56, 68, 70, 70, 144]),
   (161, [2, 8, 8, 12, 14, 28, 28, 31, 56, 92, 160]),
   (169, [11, 11, 11, 17, 19, 29, 34, 35, 79, 91, 168]),
   (175, [21, 25, 37, 49, 49, 58, 67, 71, 77, 106, 173]),
   (187, [1, 7, 23, 28, 35, 53, 71, 83, 85, 89, 186]),
   (203, [11, 14, 22, 28, 28, 52, 66, 74, 98, 130, 200]),
   (221, [19, 21, 35, 35, 37, 61, 65, 82, 85, 115, 220]),
   (253, [8, 14, 14, 40, 44, 74, 80, 80, 86, 131, 252]),
   (289, [5, 23, 23, 31, 49, 49, 49, 52, 65, 151, 288]),
   (299, [11, 17, 21, 37, 46, 49, 59, 65, 77, 155, 298]),
   (319, [7, 29, 29, 29, 35, 71, 76, 77, 85, 163, 318]),
   (377, [28, 34, 38, 52, 56, 68, 71, 84, 92, 188, 376]),
   (391, [7, 19, 35, 49, 50, 59, 65, 127, 157, 181, 390]),
   (493, [5, 29, 35, 35, 49, 61, 61, 71, 97, 236, 492]),
   (529, [10, 40, 46, 49, 62, 70, 76, 100, 154, 248, 528]),
   (667, [14, 37, 44, 56, 58, 100, 112, 122, 170, 302, 666]),
   (841, [1, 7, 13, 16, 79, 91, 125, 137, 199, 367, 840])]

private def valid (row : ℕ × List ℕ) : Bool :=
  decide (row.2.length = 11) && row.2.all (fun x => decide (0 < x)) &&
    decide ((row.2.map (fun x => x ^ 6)).sum = row.1 ^ 6)

private theorem checked : certificates.all valid = true := by
  decide +kernel

private theorem sound (d : ℕ) (xs : List ℕ) (h : (d, xs) ∈ certificates) : IsTerm d := by
  have hv := List.all_eq_true.mp checked (d, xs) h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨⟨hlen, hpos⟩, hsum⟩ := hv
  obtain ⟨x, rfl⟩ : ∃ x : Fin 11 → ℕ, List.ofFn x = xs := by
    rw [← hlen]
    exact ⟨xs.get, List.ofFn_get xs⟩
  refine ⟨x, fun i => hpos _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hsum

private def covered (a b : ℕ) : Bool :=
  if 2 ≤ a ∧ a ≤ b ∧ 82 < a * b then
    certificates.any (fun row => decide (row.1 ∣ a * b))
  else true

set_option maxHeartbeats 2000000 in
private theorem complete :
    (List.range 83).all (fun b => (List.range 83).all (fun a => covered a b)) = true := by
  decide +kernel

end SixthPowerCover

open SixthPowerCover in
theorem OMA.solution : OMA.R_oeis_a301601_R1_H3_R1.H2 := by
  intro a b ha hab hb hp
  have row := List.all_eq_true.mp complete b (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  rw [covered, if_pos ⟨ha, hab, hp⟩] at h
  obtain ⟨⟨d, xs⟩, hx, hd⟩ := List.any_eq_true.mp h
  obtain ⟨r, hr⟩ : d ∣ a * b := of_decide_eq_true hd
  have hpos : 0 < r := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hr; omega)
  obtain ⟨x, hxpos, hsum⟩ := sound d xs hx
  -- Scale all eleven summands as in the parent reduction.
  refine ⟨fun i => x i * r, fun i => Nat.mul_pos (hxpos i) hpos, ?_⟩
  rw [hr]
  simp only [mul_pow, ← Finset.sum_mul, hsum]
