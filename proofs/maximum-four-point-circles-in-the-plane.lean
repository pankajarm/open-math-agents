import OMAStatements.S_maximum_four_point_circles_in_the_plane
import Mathlib

namespace OMA_H_O
open OMA.S_maximum_four_point_circles_in_the_plane EuclideanGeometry

abbrev Z := ℤ√3

/-- `δ ^ 2 = -4 + 6 √3`. The points are `(x, y δ)` with `x, y` in `ℤ[√3]`. -/
def D0 : Z := ⟨-4, 6⟩

def pts : Fin 13 → Z × Z := ![(⟨-1056, -660⟩, ⟨66, 66⟩), (⟨264, 132⟩, ⟨-264, -132⟩), (⟨132, 66⟩, ⟨363, 231⟩), (⟨108, 18⟩, ⟨-189, -81⟩), (⟨66, 0⟩, ⟨-99, -33⟩), (⟨-22, -22⟩, ⟨-110, -44⟩), (⟨168, 72⟩, ⟨-168, -72⟩), (⟨528, -132⟩, ⟨-330, -66⟩), (⟨132, 198⟩, ⟨-231, -99⟩), (⟨-264, -66⟩, ⟨-33, -33⟩), (⟨264, -66⟩, ⟨-165, -33⟩), (⟨-66, 66⟩, ⟨-132, -66⟩), (⟨0, 0⟩, ⟨0, 0⟩)]

def circs : List (Fin 13 × Fin 13 × Fin 13 × Fin 13) := [(0, 1, 4, 6), (0, 1, 8, 12), (0, 1, 9, 11), (0, 2, 3, 6), (0, 2, 4, 5), (0, 2, 7, 8), (0, 2, 9, 12), (0, 2, 10, 11), (0, 3, 7, 9), (0, 3, 10, 12), (0, 4, 7, 10), (0, 4, 11, 12), (0, 5, 7, 11), (0, 5, 8, 9), (0, 6, 7, 12), (0, 6, 8, 10), (1, 2, 3, 5), (1, 2, 7, 9), (1, 2, 10, 12), (1, 3, 7, 10), (1, 3, 11, 12), (1, 4, 7, 11), (1, 4, 8, 9), (1, 5, 7, 12), (1, 5, 8, 10), (1, 6, 8, 11), (1, 6, 9, 10), (2, 3, 7, 11), (2, 3, 8, 9), (2, 4, 7, 12), (2, 4, 8, 10), (2, 5, 8, 11), (2, 5, 9, 10), (2, 6, 8, 12), (2, 6, 9, 11), (3, 4, 5, 6), (3, 4, 8, 11), (3, 4, 9, 10), (3, 5, 8, 12), (3, 5, 9, 11), (3, 6, 7, 8), (3, 6, 9, 12), (3, 6, 10, 11), (4, 5, 7, 8), (4, 5, 9, 12), (4, 5, 10, 11), (4, 6, 7, 9), (4, 6, 10, 12), (5, 6, 7, 10), (5, 6, 11, 12), (7, 8, 9, 12), (7, 8, 10, 11), (9, 10, 11, 12)]

def dx (i j : Fin 13) : Z := (pts j).1 - (pts i).1
def dy (i j : Fin 13) : Z := (pts j).2 - (pts i).2
def nn (i j : Fin 13) : Z := dx i j * dx i j + D0 * (dy i j * dy i j)
def ww (i j k : Fin 13) : Z := dx i j * dy i k - dy i j * dx i k
def uu (i j k : Fin 13) : Z := nn i j * dy i k - nn i k * dy i j
def vv (i j k : Fin 13) : Z := dx i j * nn i k - dx i k * nn i j
/-- The concyclicity determinant. -/
def dt (i j k l : Fin 13) : Z := ww i j k * nn i l - (uu i j k * dx i l + vv i j k * dy i l)

def S4 (t : Fin 13 × Fin 13 × Fin 13 × Fin 13) : Finset (Fin 13) := {t.1, t.2.1, t.2.2.1, t.2.2.2}

def ck (t : Fin 13 × Fin 13 × Fin 13 × Fin 13) : Bool :=
  decide (ww t.1 t.2.1 t.2.2.1 ≠ 0) && (decide (dt t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) &&
    (decide ((S4 t).card = 4) &&
      (List.finRange 13).all fun m => decide (m ∈ S4 t) || decide (dt t.1 t.2.1 t.2.2.1 m ≠ 0)))

lemma chk0 : circs.all ck = true := by decide +kernel

lemma chk (t : Fin 13 × Fin 13 × Fin 13 × Fin 13) (ht : t ∈ circs) :
    ww t.1 t.2.1 t.2.2.1 ≠ 0 ∧ dt t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 ∧
    (S4 t).card = 4 ∧ ∀ m, m ∉ S4 t → dt t.1 t.2.1 t.2.2.1 m ≠ 0 := by
  have h := List.all_eq_true.mp chk0 t ht
  simp only [ck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun m hm => (h.2.2.2 m (List.mem_finRange m)).resolve_left hm⟩

def LF : Finset (Finset (Fin 13)) := (circs.map S4).toFinset

lemma LF_card : LF.card = 53 := by decide +kernel

lemma pts_inj : Function.Injective pts := by
  have : ∀ i j, pts i = pts j → i = j := by decide +kernel
  exact fun i j => this i j

noncomputable def ph : Z →+* ℝ := Zsqrtd.toReal (by norm_num : (0 : ℤ) ≤ 3)

lemma ph_inj : Function.Injective ph := by
  apply Zsqrtd.toReal_injective
  intro n h
  have h1 : n < 2 := by nlinarith
  have h2 : -2 < n := by nlinarith
  interval_cases n <;> omega

lemma D0_pos : 0 < ph D0 := by
  have h : ph D0 = -4 + 6 * √3 := by simp [ph, D0, Zsqrtd.toReal]
  rw [h]
  have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  linarith

noncomputable def de : ℝ := √(ph D0)
lemma de_pos : 0 < de := Real.sqrt_pos.mpr D0_pos
lemma de_sq : ph D0 = de * de := (Real.mul_self_sqrt D0_pos.le).symm

noncomputable def pt (i : Fin 13) : Plane := !₂[ph (pts i).1, ph (pts i).2 * de]

lemma pt_inj : Function.Injective pt := by
  intro i j h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact pts_inj (Prod.ext (ph_inj h0) (ph_inj (mul_right_cancel₀ de_pos.ne' h1)))

lemma dist_pt (i : Fin 13) (c : Plane) :
    dist (pt i) c = √((ph (pts i).1 - c 0) ^ 2 + (ph (pts i).2 * de - c 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pt, Real.dist_eq, sq_abs]

lemma sq_of_dist {i j : Fin 13} {c : Plane} (h : dist (pt j) c = dist (pt i) c) :
    (ph (pts j).1 - c 0) ^ 2 + (ph (pts j).2 * de - c 1) ^ 2 =
    (ph (pts i).1 - c 0) ^ 2 + (ph (pts i).2 * de - c 1) ^ 2 := by
  rw [dist_pt, dist_pt] at h
  exact (Real.sqrt_inj (by positivity) (by positivity)).mp h

/-- Equidistance from `c`, written linearly in the differences. -/
lemma lin {i j : Fin 13} {c : Plane} (h : dist (pt j) c = dist (pt i) c) :
    ph (nn i j) = 2 * (c 0 - ph (pts i).1) * ph (dx i j)
      + 2 * de * (c 1 - ph (pts i).2 * de) * ph (dy i j) := by
  have := sq_of_dist h
  simp only [nn, dx, dy, map_add, map_mul, map_sub, de_sq]
  linear_combination this

lemma dt_zero {i j k l : Fin 13} {c : Plane} (hj : dist (pt j) c = dist (pt i) c)
    (hk : dist (pt k) c = dist (pt i) c) (hl : dist (pt l) c = dist (pt i) c) :
    dt i j k l = 0 := by
  apply ph_inj
  have a := lin hj
  have b := lin hk
  have d := lin hl
  simp only [dt, ww, uu, vv, map_add, map_mul, map_sub, map_zero]
  rw [a, b, d]
  ring

noncomputable def cen (i j k : Fin 13) : Plane :=
  !₂[ph (pts i).1 + ph (uu i j k) / (2 * ph (ww i j k)),
    ph (pts i).2 * de + ph (vv i j k) / (2 * ph (ww i j k) * de)]

lemma dist_cen {i j k l : Fin 13} (hw : ww i j k ≠ 0) (h : dt i j k l = 0) :
    dist (pt l) (cen i j k) = dist (pt i) (cen i j k) := by
  have hw' : ph (ww i j k) ≠ 0 := fun h0 => hw (ph_inj (by rw [h0, map_zero]))
  have hd := de_pos.ne'
  have h' := congrArg ph h
  simp only [dt, map_add, map_mul, map_sub, map_zero] at h'
  have e : ph (nn i l) = (ph (uu i j k) * ph (dx i l) + ph (vv i j k) * ph (dy i l))
      / ph (ww i j k) := by
    rw [eq_div_iff hw']; linear_combination h'
  have e2 : ph (nn i l) = (ph (pts l).1 - ph (pts i).1) ^ 2
      + de * de * (ph (pts l).2 - ph (pts i).2) ^ 2 := by
    simp only [nn, dx, dy, map_add, map_mul, map_sub, de_sq]; ring
  have e3 : ph (dx i l) = ph (pts l).1 - ph (pts i).1 := by simp [dx]
  have e4 : ph (dy i l) = ph (pts l).2 - ph (pts i).2 := by simp [dy]
  rw [e2, e3, e4] at e
  rw [dist_pt, dist_pt]
  congr 1
  simp only [cen, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize ph (uu i j k) = U at *
  generalize ph (vv i j k) = V at *
  generalize ph (ww i j k) = W at *
  field_simp at e ⊢
  linear_combination (4 * W * de ^ 2) * e

lemma dt_self (i j k : Fin 13) : dt i j k i = 0 ∧ dt i j k j = 0 ∧ dt i j k k = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dt, ww, uu, vv, nn, dx, dy] <;> ring

noncomputable def PP : Finset Plane := Finset.univ.map ⟨pt, pt_inj⟩

lemma PP_card : PP.card = 13 := by simp [PP]

lemma mem_four {t : Fin 13 × Fin 13 × Fin 13 × Fin 13} (ht : t ∈ circs) :
    (S4 t).map ⟨pt, pt_inj⟩ ∈ fourPointCircles PP := by
  obtain ⟨hw, h0, hc, hm⟩ := chk t ht
  obtain ⟨i, j, k, l⟩ := t
  classical
  unfold fourPointCircles
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr (Finset.subset_univ _), by rw [Finset.card_map, hc]⟩, ?_, ?_⟩
  · refine ⟨cen i j k, dist (pt i) (cen i j k), ?_⟩
    intro p hp
    simp only [S4, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨m, hm', rfl⟩ := hp
    obtain ⟨s1, s2, s3⟩ := dt_self i j k
    rcases hm' with rfl | rfl | rfl | rfl
    · rfl
    · exact dist_cen hw s2
    · exact dist_cen hw s3
    · exact dist_cen hw h0
  · intro p hp hpS hcos
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hp
    simp only [Function.Embedding.coeFn_mk] at *
    have hmS : m ∉ S4 (i, j, k, l) := fun h => hpS (Finset.mem_map_of_mem ⟨pt, pt_inj⟩ h)
    obtain ⟨c, r, hr⟩ := hcos
    have q : ∀ n ∈ S4 (i, j, k, l), dist (pt n) c = r := fun n hn =>
      hr _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem ⟨pt, pt_inj⟩ hn)))
    have qi := q i (by simp [S4])
    have qj := q j (by simp [S4])
    have qk := q k (by simp [S4])
    have qm := hr (pt m) (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    exact hm m hmS (dt_zero (qj.trans qi.symm) (qk.trans qi.symm) (qm.trans qi.symm))

lemma count : 53 ≤ (fourPointCircles PP).card := by
  rw [← LF_card, ← Finset.card_map (Finset.mapEmbedding ⟨pt, pt_inj⟩).toEmbedding]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact mem_four ht

lemma bdd : BddAbove {k : ℕ | ∃ P : Finset Plane, P.card = 13 ∧ (fourPointCircles P).card = k} := by
  refine ⟨Nat.choose 13 4, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  rw [← hP, ← Finset.card_powersetCard]
  classical
  unfold fourPointCircles
  exact Finset.card_filter_le _ _

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_maximum_four_point_circles_in_the_plane.main :=
  OMA_H_O.count.trans (le_csSup OMA_H_O.bdd ⟨OMA_H_O.PP, OMA_H_O.PP_card, rfl⟩)
