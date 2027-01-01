import OMAStatements.S_arxiv_2210_09051_c2
import Mathlib

namespace P2210
open OMA.S_arxiv_2210_09051_c2 Matrix Finset

variable {n : ℕ}

/-! ### Triangular matrices -/

lemma up_mul {A B : Mat n} (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0) :
    (∀ i j, j < i → (A * B) i j = 0) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with h | h
    · rw [hA i l h, zero_mul]
    · rw [hB l j (hij.trans_le h), mul_zero]
  · intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ i) h)
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hA i l h, zero_mul]
    · rw [hB l i h, mul_zero]

lemma det_up {x : Mat n} (hx : x ∈ UPos n) : x.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j h => hx.1 i j h)]
  exact Finset.prod_eq_one fun i _ => hx.2 i

lemma det_lo {y : Mat n} (hy : y ∈ UNeg n) : y.det = 1 := by
  rw [Matrix.det_of_lowerTriangular y (fun i j h => hy.1 i j h)]
  exact Finset.prod_eq_one fun i _ => hy.2 i

lemma inv_up {x : Mat n} (hx : x ∈ UPos n) : x⁻¹ ∈ UPos n := by
  have hd : IsUnit x.det := by rw [det_up hx]; exact isUnit_one
  have : Invertible x := x.invertibleOfIsUnitDet hd
  have h1 : ∀ i j, j < i → x⁻¹ i j = 0 := fun i j h =>
    Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun i j h => hx.1 i j h) h
  refine ⟨h1, fun i => ?_⟩
  have h2 := (up_mul h1 hx.1).2 i
  rw [Matrix.nonsing_inv_mul x hd, hx.2 i, mul_one, Matrix.one_apply_eq] at h2
  exact h2.symm

lemma up_B {x : Mat n} (hx : x ∈ UPos n) : x ∈ BPos n :=
  ⟨hx.1, fun i => by rw [hx.2 i]; exact one_ne_zero⟩

lemma coset_mul {g X x : Mat n} (hX : X ∈ coset g) (hx : x ∈ UPos n) : X * x ∈ coset g := by
  obtain ⟨b, hb, rfl⟩ := hX
  have h := up_mul hb.1 hx.1
  exact ⟨b * x, ⟨h.1, fun i => by rw [h.2 i, hx.2 i, mul_one]; exact hb.2 i⟩, by rw [Matrix.mul_assoc]⟩

/-! ### Shape of the coset -/

/-- The subdiagonal. -/
def sub (X : Mat n) : Fin n → ℂ := fun j => X j.succ j.castSucc

lemma cyc_succ (b : Mat n) (j : Fin n) (k : Fin (n + 1)) :
    (cyc n * b) j.succ k = b j.castSucc k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
  · have : (j : ℕ) + 1 = (j + 1) % (n + 1) := (Nat.mod_eq_of_lt (by omega)).symm
    simp [cyc, ← this]
  · intro l _ hl
    have h1 : ¬ ((j : ℕ) + 1 = (l + 1) % (n + 1)) := by
      intro h
      apply hl
      apply Fin.ext
      rcases Nat.lt_or_ge ((l : ℕ) + 1) (n + 1) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at h
        simp; omega
      · have h3 : (l : ℕ) + 1 = n + 1 := by omega
        rw [h3, Nat.mod_self] at h
        omega
    simp [cyc, h1]
  · simp

lemma coset_low {X : Mat n} (hX : X ∈ coset (cyc n)) (j : Fin n) (k : Fin (n + 1))
    (h : k < j.castSucc) : X j.succ k = 0 := by
  obtain ⟨b, hb, rfl⟩ := hX
  rw [cyc_succ]; exact hb.1 _ _ h

lemma coset_sub {X : Mat n} (hX : X ∈ coset (cyc n)) (j : Fin n) : sub X j ≠ 0 := by
  obtain ⟨b, hb, rfl⟩ := hX
  unfold sub
  rw [cyc_succ]; exact hb.2 _

lemma sub_mul {X x : Mat n} (hX : X ∈ coset (cyc n)) (hx : x ∈ UPos n) : sub (X * x) = sub X := by
  funext j
  unfold sub
  rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
  · rw [hx.2, mul_one]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [coset_low hX j l h, zero_mul]
    · rw [hx.1 _ _ h, mul_zero]
  · simp

/-- The matrix with subdiagonal `a` and zeros elsewhere. -/
def S (a : Fin n → ℂ) : Mat n :=
  Matrix.of fun i k => if h : (i : ℕ) = k + 1 then a ⟨k, by omega⟩ else 0

lemma mul_S (A : Mat n) (a : Fin n → ℂ) (i : Fin (n + 1)) :
    (∀ k : Fin n, (A * S a) i k.castSucc = A i k.succ * a k) ∧ (A * S a) i (Fin.last n) = 0 := by
  constructor
  · intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k.succ]
    · simp [S]
    · intro l _ hl
      have : ¬ ((l : ℕ) = k + 1) := fun h => hl (Fin.ext (by simpa using h))
      simp [S, this]
    · simp
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ¬ ((l : ℕ) = n + 1) := by omega
    simp [S, this]

lemma S_lo (a : Fin n → ℂ) : 1 + S a ∈ UNeg n := by
  constructor
  · intro i j h
    have h1 : ¬ ((i : ℕ) = j + 1) := by
      have : (i : ℕ) < j := h
      omega
    simp [S, h1, h.ne]
  · intro i; simp [S]

lemma S_nil (a : Fin n → ℂ) : S a ^ (n + 1) = 0 := by
  have h : ∀ k : ℕ, ∀ i j : Fin (n + 1), (i : ℕ) < j + k → (S a ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j h
      rw [pow_zero]; exact Matrix.one_apply_ne (by intro h'; rw [h'] at h; omega)
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (l : ℕ) = j + 1
      · rw [ih i l (by omega), zero_mul]
      · simp [S, hl]
  ext i j
  exact h _ i j (by omega)

/-- In `V_g` the factor in `U₋` is determined by the subdiagonal. -/
lemma lo_eq {x y : Mat n} (hx : x ∈ UPos n) (hy : y ∈ UNeg n) (hX : x * y ∈ coset (cyc n)) :
    y = 1 + S (sub (x * y)) := by
  have hi := inv_up hx
  have hd : IsUnit x.det := by rw [det_up hx]; exact isUnit_one
  have h1 : y = x⁻¹ * (x * y) := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
  have h2 := S_lo (sub (x * y))
  ext i k
  rcases lt_trichotomy i k with h | h | h
  · rw [hy.1 _ _ h, h2.1 _ _ h]
  · subst h; rw [hy.2, h2.2]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ :=
      ⟨i.pred (by rintro rfl; exact absurd h (Fin.not_lt_zero _)), by simp⟩
    have hkj : k ≤ j.castSucc := by
      have : (k : ℕ) < j + 1 := h
      exact Fin.le_def.mpr (by simp; omega)
    have h3 : y j.succ k = (x * y) j.succ k := by
      conv_lhs => rw [h1]
      rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
      · rw [hi.2, one_mul]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h4 | h4
        · rw [hi.1 _ _ h4, zero_mul]
        · obtain ⟨m, rfl⟩ : ∃ m : Fin n, l = m.succ :=
            ⟨l.pred (by rintro rfl; exact absurd h4 (Fin.not_lt_zero _)), by simp⟩
          rw [coset_low hX m k, mul_zero]
          refine lt_of_le_of_lt hkj ?_
          have : (j : ℕ) + 1 < m + 1 := h4
          exact Fin.lt_def.mpr (by simp; omega)
      · simp
    rw [h3]
    have hne : j.succ ≠ k := h.ne'
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    rcases hkj.lt_or_eq with h5 | h5
    · rw [coset_low hX j k h5]
      have h6 : ¬ (((j.succ : Fin (n + 1)) : ℕ) = k + 1) := by
        have : (k : ℕ) < j := h5
        rw [Fin.val_succ]; omega
      rw [S, Matrix.of_apply, dif_neg h6]
    · subst h5
      rw [S, Matrix.of_apply, dif_pos (by simp)]; rfl

/-! ### The forward map -/

noncomputable def fwd (X : Mat n) : Mat n := X * (1 + S (sub X)) * X.adjugate

lemma adj_eq {X : Mat n} (h : X.det = 1) : X.adjugate = X⁻¹ := by
  rw [Matrix.inv_def, h]; simp

lemma fwd_eq {x y : Mat n} (hx : x ∈ UPos n) (hy : y ∈ UNeg n) (hX : x * y ∈ coset (cyc n)) :
    fwd (x * y) = x * y * x⁻¹ := by
  have hd : IsUnit y.det := by rw [det_lo hy]; exact isUnit_one
  rw [fwd, ← lo_eq hx hy hX, adj_eq (by rw [Matrix.det_mul, det_up hx, det_lo hy, one_mul]),
    Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hd]

lemma conj_nil {x : Mat n} (hx : x ∈ UPos n) (a : Fin n → ℂ) :
    IsNilpotent (x * (1 + S a) * x⁻¹ - 1) := by
  have hd : IsUnit x.det := by rw [det_up hx]; exact isUnit_one
  have h1 : x * (1 + S a) * x⁻¹ - 1 = x * S a * x⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hd]; abel
  have h2 : ∀ k : ℕ, (x * S a * x⁻¹) ^ k = x * S a ^ k * x⁻¹ := by
    intro k
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv _ hd]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
  exact ⟨n + 1, by rw [h1, h2, S_nil]; simp⟩

lemma fwd_mem {X : Mat n} (hX : X ∈ V (cyc n)) : fwd X ∈ U (cyc n) := by
  obtain ⟨⟨x, hx, y, hy, rfl⟩, hc⟩ := hX
  rw [fwd_eq hx hy hc]
  refine ⟨?_, coset_mul hc (inv_up hx)⟩
  have := conj_nil hx (sub (x * y))
  rwa [← lo_eq hx hy hc] at this

/-! ### The backward map -/

noncomputable def P (a : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ range k, if h : j < n then (a ⟨j, h⟩)⁻¹ else 1

lemma P_succ (a : Fin n → ℂ) (k : Fin n) : P a (k + 1) = P a k * (a k)⁻¹ := by
  rw [P, Finset.prod_range_succ, dif_pos k.2]; rfl

/-- Columns: the normalised vectors `(Y - 1)^k e_0`. -/
noncomputable def kry (Y : Mat n) : Mat n :=
  Matrix.of fun i k => P (sub Y) k * ((Y - 1) ^ (k : ℕ)) i 0

noncomputable def bwd (Y : Mat n) : Mat n := kry Y * (1 + S (sub Y))

lemma nil_pow {N : Mat n} (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have h1 : IsNilpotent (Matrix.toLin' N) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [← Matrix.toLin'_pow, hk, map_zero]⟩
  have h2 := (LinearMap.isNilpotent_iff_charpoly _).mp h1
  have h3 := LinearMap.aeval_self_charpoly (Matrix.toLin' N)
  rw [h2] at h3
  simp only [map_pow, Polynomial.aeval_X, Module.finrank_fin_fun] at h3
  rw [← Matrix.toLin'_pow] at h3
  exact (LinearEquiv.map_eq_zero_iff _).mp h3

lemma sub_one_low {Y : Mat n} (hY : Y ∈ coset (cyc n)) (j : Fin n) (k : Fin (n + 1))
    (h : k < j.castSucc) : (Y - 1) j.succ k = 0 := by
  have h1 : j.succ ≠ k := (h.trans (Fin.castSucc_lt_succ)).ne'
  rw [Matrix.sub_apply, coset_low hY j k h, Matrix.one_apply_ne h1, sub_zero]

lemma sub_one_sub (Y : Mat n) (j : Fin n) : (Y - 1) j.succ j.castSucc = sub Y j := by
  have h1 : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ).ne'
  rw [Matrix.sub_apply, Matrix.one_apply_ne h1, sub_zero]; rfl

lemma kry_supp {Y : Mat n} (hY : Y ∈ coset (cyc n)) (k : ℕ) : ∀ i : Fin (n + 1),
    (k < i → ((Y - 1) ^ k) i 0 = 0) ∧ ((i : ℕ) = k → P (sub Y) k * ((Y - 1) ^ k) i 0 = 1) := by
  induction k with
  | zero =>
    intro i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [pow_zero]; exact Matrix.one_apply_ne (by rintro rfl; simp at h)
    · have : i = 0 := Fin.ext h
      subst this; simp [P]
  | succ k ih =>
    intro i
    have hz : ∀ j : Fin n, k ≤ j → ∀ l : Fin (n + 1), l ≠ j.castSucc →
        (Y - 1) j.succ l * ((Y - 1) ^ k) l 0 = 0 := by
      intro j hj l hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [sub_one_low hY j l h, zero_mul]
      · have : (j : ℕ) < l := h
        rw [(ih l).1 (by omega), mul_zero]
    have hs : ∀ j : Fin n, k ≤ j →
        ((Y - 1) ^ (k + 1)) j.succ 0 = sub Y j * ((Y - 1) ^ k) j.castSucc 0 := by
      intro j hj
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single j.castSucc
        (fun l _ hl => hz j hj l hl) (by simp), sub_one_sub]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ :=
        ⟨i.pred (by rintro rfl; simp at h), by simp⟩
      have h' : k < (j : ℕ) := by simpa using h
      rw [hs j h'.le, (ih j.castSucc).1 (by simpa using h'), mul_zero]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ :=
        ⟨i.pred (by rintro rfl; simp at h), by simp⟩
      have h' : (j : ℕ) = k := by simpa using h
      subst h'
      rw [hs j le_rfl, P_succ]
      have h1 := (ih j.castSucc).2 (by simp)
      have h2 := coset_sub hY j
      rw [← h1]; field_simp

lemma kry_up {Y : Mat n} (hY : Y ∈ coset (cyc n)) : kry Y ∈ UPos n := by
  refine ⟨fun i k h => ?_, fun i => (kry_supp hY i i).2 rfl⟩
  have := (kry_supp hY k i).1 h
  simp [kry, this]

lemma kry_comm {Y : Mat n} (hY : Y ∈ U (cyc n)) : Y * kry Y = bwd Y := by
  have h : (Y - 1) * kry Y = kry Y * S (sub Y) := by
    ext i k
    have h1 : ∀ k : Fin (n + 1), ((Y - 1) * kry Y) i k
        = P (sub Y) k * ((Y - 1) ^ ((k : ℕ) + 1)) i 0 := by
      intro k
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [kry, Matrix.of_apply]; ring
    rw [h1]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [(mul_S _ _ i).2, Fin.val_last, nil_pow hY.1]; simp
    · rw [(mul_S _ _ i).1]
      have h2 := coset_sub hY.2 k
      simp only [kry, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, P_succ]
      field_simp
  rw [bwd, Matrix.mul_add, ← h, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]; abel

lemma bwd_mem {Y : Mat n} (hY : Y ∈ U (cyc n)) : bwd Y ∈ V (cyc n) := by
  have hu := kry_up hY.2
  exact ⟨⟨_, hu, _, S_lo _, rfl⟩, by rw [← kry_comm hY]; exact coset_mul hY.2 hu⟩

lemma fwd_bwd {Y : Mat n} (hY : Y ∈ U (cyc n)) : fwd (bwd Y) = Y := by
  have hu := kry_up hY.2
  have hd : IsUnit (kry Y).det := by rw [det_up hu]; exact isUnit_one
  have h := fwd_eq hu (S_lo (sub Y)) (bwd_mem hY).2
  have h1 : fwd (bwd Y) = bwd Y * (kry Y)⁻¹ := h
  rw [h1, ← kry_comm hY, Matrix.mul_nonsing_inv_cancel_right _ _ hd]

lemma bwd_fwd {X : Mat n} (hX : X ∈ V (cyc n)) : bwd (fwd X) = X := by
  obtain ⟨⟨x, hx, y, hy, rfl⟩, hc⟩ := hX
  have hd : IsUnit x.det := by rw [det_up hx]; exact isUnit_one
  have hy' := lo_eq hx hy hc
  rw [fwd_eq hx hy hc]
  set a := sub (x * y) with ha
  set Y := x * y * x⁻¹ with hY
  have hs : sub Y = a := sub_mul hc (inv_up hx)
  have hN : (Y - 1) * x = x * S a := by
    rw [Matrix.sub_mul, hY, Matrix.nonsing_inv_mul_cancel_right _ _ hd, Matrix.one_mul]
    nth_rewrite 1 [hy']
    rw [Matrix.mul_add, Matrix.mul_one]; abel
  have hk : ∀ k : ℕ, ∀ hk : k < n + 1, ∀ i, P a k * ((Y - 1) ^ k) i 0 = x i ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ i
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, pow_zero, P, Finset.range_zero, Finset.prod_empty, one_mul]
      by_cases hi : i = 0
      · subst hi; rw [Matrix.one_apply_eq, hx.2]
      · rw [Matrix.one_apply_ne hi, hx.1 _ _ (Fin.pos_of_ne_zero hi)]
    | succ k ih =>
      intro hk i
      have hkn : k < n := by omega
      have h1 : P a k * ((Y - 1) ^ (k + 1)) i 0 = ((Y - 1) * x) i (⟨k, hkn⟩ : Fin n).castSucc := by
        rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have := ih (by omega) l
        rw [show (⟨k, hkn⟩ : Fin n).castSucc = ⟨k, by omega⟩ from rfl, ← this]; ring
      rw [hN, (mul_S _ _ i).1] at h1
      have h2 : a ⟨k, hkn⟩ ≠ 0 := coset_sub hc _
      have h3 := P_succ a ⟨k, hkn⟩
      simp only at h3
      rw [h3, show (⟨k + 1, hk⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).succ from rfl,
        mul_right_comm, h1]
      field_simp
  have hkx : kry Y = x := by
    ext i k
    simp only [kry, Matrix.of_apply, hs]
    exact hk k k.2 i
  rw [bwd, hkx, hs, ← hy']

/-! ### Continuity -/

lemma cont_S : Continuous fun X : Mat n => S (sub X) := by
  refine continuous_matrix fun i k => ?_
  by_cases h : (i : ℕ) = k + 1
  · simp only [S, Matrix.of_apply, dif_pos h, sub]
    exact continuous_id.matrix_elem _ _
  · simp only [S, Matrix.of_apply, dif_neg h]
    exact continuous_const

lemma cont_fwd : Continuous (fwd : Mat n → Mat n) :=
  (continuous_id.matrix_mul (continuous_const.add cont_S)).matrix_mul continuous_id.matrix_adjugate

lemma cont_bwd : Continuous fun Y : U (cyc n) => bwd (Y : Mat n) := by
  have hc : Continuous fun Y : U (cyc n) => (Y : Mat n) := continuous_subtype_val
  refine Continuous.matrix_mul (continuous_matrix fun i k => ?_)
    (continuous_const.add (cont_S.comp hc))
  simp only [kry, Matrix.of_apply]
  refine Continuous.mul ?_ (((hc.sub continuous_const).pow _).matrix_elem _ _)
  refine continuous_finsetProd _ fun j _ => ?_
  by_cases h : j < n
  · simp only [dif_pos h]
    exact (hc.matrix_elem _ _).inv₀ fun Y => coset_sub Y.2.2 ⟨j, h⟩
  · simp only [dif_neg h]
    exact continuous_const

end P2210

open P2210 OMA.S_arxiv_2210_09051_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051_c2.main := by
  intro n
  refine ⟨{
    toFun := fun X => ⟨fwd X.1, fwd_mem X.2⟩
    invFun := fun Y => ⟨bwd Y.1, bwd_mem Y.2⟩
    left_inv := fun X => Subtype.ext (bwd_fwd X.2)
    right_inv := fun Y => Subtype.ext (fwd_bwd Y.2)
    continuous_toFun := (cont_fwd.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := cont_bwd.subtype_mk _ }, ?_⟩
  intro x hx y hy h
  exact fwd_eq hx hy h.2
