import OMAStatements.S_arxiv_2602_19989_c2
import Mathlib

/-
Route. |A| <= 3: an ordering x, y, z has distinct, nonzero-before-last partial sums exactly when
x + y and y + z are nonzero; among the three choices of middle element one always works. Full set,
k = 2h even: Gordon (1961), elements 1, k-2, 3, k-4, ..., k-1 with partial sums 1, k-1, 2, k-2, ..., h.
-/

namespace K2_2602

open OMA.S_arxiv_2602_19989_c2

theorem seq3 {k : ℕ} (x y z : ZMod k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hy : y ≠ 0) (hz : z ≠ 0) (hx : x ≠ 0)
    (h1 : x + y ≠ 0) (h2 : y + z ≠ 0) : IsSequenceable ({x, y, z} : Finset (ZMod k)) := by
  have hc : ({x, y, z} : Finset (ZMod k)).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h3 : y + z + x ≠ x := by
    intro h; apply h2; simpa using h
  refine ⟨fun i => if i = 0 then x else if i = 1 then y else z, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hc]
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [eq_comm]
  · ext w
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by simp⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp [psum, Finset.sum_range_succ, add_assoc] at hij ⊢ <;> simp_all [eq_comm]
  · intro j hj
    have hj' : j < 2 := by omega
    interval_cases j <;> simp [psum, Finset.sum_range_succ] <;> assumption

theorem small {k : ℕ} (A : Finset (ZMod k)) (h0 : (0 : ZMod k) ∉ A) (hA : A.card ≤ 3) :
    IsSequenceable A := by
  interval_cases hcard : A.card
  · rw [Finset.card_eq_zero] at hcard
    subst hcard
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard
    refine ⟨fun _ => x, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Finset.card_singleton]
    · intro i hi j hj _; simp only [Set.mem_Iio] at hi hj; omega
    · simp
    · intro i hi j hj _; simp only [Set.mem_Iio] at hi hj; omega
    · intro j hj; omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
    have hy : y ≠ 0 := fun h => h0 (by simp [h])
    have hx : x ≠ 0 := fun h => h0 (by simp [h])
    refine ⟨fun i => if i = 0 then x else y, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hcard]
    · intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      interval_cases i <;> interval_cases j <;> simp_all [eq_comm]
    · ext w
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        interval_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
    · intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      interval_cases i <;> interval_cases j <;> simp [psum, Finset.sum_range_succ] at hij ⊢ <;>
        simp_all [eq_comm]
    · intro j hj
      have hj' : j = 0 := by omega
      subst hj'; simpa [psum] using hx
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hcard
    have hx : x ≠ 0 := fun h => h0 (by simp [h])
    have hy : y ≠ 0 := fun h => h0 (by simp [h])
    have hz : z ≠ 0 := fun h => h0 (by simp [h])
    by_cases hxy0 : x + y = 0
    · have e : ({x, y, z} : Finset (ZMod k)) = {x, z, y} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [e]
      refine seq3 x z y hxz hxy hyz.symm hz hy hx ?_ ?_
      · intro h; apply hyz
        have : y = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hxy0
        have : z = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
        simp_all
      · intro h; apply hxz
        have : x = -y := by rw [eq_neg_iff_add_eq_zero]; exact hxy0
        have : z = -y := by rw [eq_neg_iff_add_eq_zero]; exact h
        simp_all
    · by_cases hyz0 : y + z = 0
      · have e : ({x, y, z} : Finset (ZMod k)) = {y, x, z} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [e]
        refine seq3 y x z hxy.symm hyz hxz hx hz hy (by rwa [add_comm]) ?_
        intro h; apply hxy
        have : z = -y := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hyz0
        have : z = -x := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
        simp_all
      · exact seq3 x y z hxy hxz hyz hy hz hx hxy0 hyz0

theorem cast_inj {n u v : ℕ} (hu : u < n) (hv : v < n) (h : (u : ZMod n) = (v : ZMod n)) :
    u = v := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h

theorem cast_ne_zero' {n u : ℕ} (hu : u < n) (h0 : 0 < u) : (u : ZMod n) ≠ 0 := by
  intro h
  have : (u : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using h
  have := cast_inj hu (by omega) this
  omega

/-- The element `e i` of Gordon's sequencing at position `i ≥ 1` (as a residue in `[1, k-1]`). -/
def ge (k i : ℕ) : ℕ := if i % 2 = 1 then i else k - i

/-- The partial sum of the first `i` elements of Gordon's sequencing (as a residue in `[1, k-1]`). -/
def gf (k i : ℕ) : ℕ := if i % 2 = 1 then (i + 1) / 2 else k - i / 2

theorem gordon (k : ℕ) (hk : 2 ≤ k) (hev : Even k) (A : Finset (ZMod k))
    (hA : ∀ x, x ∈ A ↔ x ≠ 0) : IsSequenceable A := by
  obtain ⟨h, rfl⟩ := hev
  have : NeZero (h + h) := ⟨by omega⟩
  have hAe : A = Finset.univ.erase 0 := by ext x; simp [hA]
  have hcard : A.card = h + h - 1 := by
    rw [hAe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  set a : ℕ → ZMod (h + h) := fun j => ((ge (h + h) (j + 1) : ℕ) : ZMod (h + h)) with ha
  have hebd : ∀ i, i < h + h - 1 → ge (h + h) (i + 1) < h + h ∧ 0 < ge (h + h) (i + 1) := by
    intro i hi; simp only [ge]; split_ifs <;> omega
  have hfbd : ∀ i, i < h + h - 1 → gf (h + h) (i + 1) < h + h ∧ 0 < gf (h + h) (i + 1) := by
    intro i hi; simp only [gf]; split_ifs <;> omega
  have hinj : ∀ i j, i < h + h - 1 → j < h + h - 1 → a i = a j → i = j := by
    intro i j hi hj hij
    have := cast_inj (hebd i hi).1 (hebd j hj).1 hij
    simp only [ge] at this; split_ifs at this <;> omega
  have hps : ∀ j, j + 1 < h + h → psum a j = ((gf (h + h) (j + 1) : ℕ) : ZMod (h + h)) := by
    intro j
    induction j with
    | zero => intro _; simp [psum, ha, ge, gf]
    | succ j ih =>
      intro hj
      have hs : psum a (j + 1) = psum a j + a (j + 1) := Finset.sum_range_succ _ _
      rw [hs, ih (by omega), ha]
      have key : gf (h + h) (j + 1) + ge (h + h) (j + 1 + 1) = gf (h + h) (j + 1 + 1) ∨
          gf (h + h) (j + 1) + ge (h + h) (j + 1 + 1) = gf (h + h) (j + 1 + 1) + (h + h) := by
        simp only [gf, ge]; split_ifs <;> omega
      dsimp only
      rw [← Nat.cast_add]
      rcases key with e | e <;> rw [e]
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hcard]
  · intro i hi j hj hij
    exact hinj i j hi hj hij
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_range] at hi
      rw [hA]
      exact cast_ne_zero' (hebd i hi).1 (hebd i hi).2
    · rw [Finset.card_image_of_injOn, Finset.card_range, hcard]
      intro i hi j hj hij
      exact hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    rw [hps i (by omega), hps j (by omega)] at hij
    have := cast_inj (hfbd i hi).1 (hfbd j hj).1 hij
    simp only [gf] at this; split_ifs at this <;> omega
  · intro j hj
    rw [hps j (by omega)]
    exact cast_ne_zero' (hfbd j (by omega)).1 (hfbd j (by omega)).2

end K2_2602

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_19989_c2.main :=
  ⟨fun _ _ A h0 hA => K2_2602.small A h0 hA, fun k hk hev A hA => K2_2602.gordon k hk hev A hA⟩
