import OMAStatements.S_mo_361507
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5F
open OMA.S_mo_361507

/-! ## generic lemmas -/

theorem form_supp {n k : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (f : Fin k → Fin n)
    (hf : Function.Injective f) (w : Fin k → ℤ) :
    cartanForm d A (Function.extend f w 0) =
      ∑ a, ∑ b, d (f a) * A (f a) (f b) * w a * w b := by
  unfold cartanForm
  set x := Function.extend f w 0 with hxdef
  have hx1 : ∀ a, x (f a) = w a := fun a => hf.extend_apply w 0 a
  have hx0 : ∀ i, i ∉ Finset.univ.image f → x i = 0 := by
    intro i hi
    rw [hxdef, Function.extend_apply']
    · rfl
    · rintro ⟨a, rfl⟩
      exact hi (Finset.mem_image_of_mem f (Finset.mem_univ a))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hf h)]
      simp only [hx1]
    · intro j _ hj
      rw [hx0 j hj]; ring
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [hx0 i hi]; ring

theorem extend_ne {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) (w : Fin k → ℤ)
    (a : Fin k) (ha : w a ≠ 0) : ∃ i, Function.extend f w 0 i ≠ 0 :=
  ⟨f a, by rw [hf.extend_apply]; exact ha⟩

theorem form_null {n : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ)
    (h : ∀ i, ∑ j, A i j * u j = 0) : cartanForm d A u = 0 := by
  unfold cartanForm
  have : ∀ i j, d i * A i j * u i * u j = (d i * u i) * (A i j * u j) := by intros; ring
  simp_rw [this, ← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

theorem indec_of_chain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h1 : ∀ (i j : Fin n), i.val + 1 = j.val → A i j ≠ 0 ∧ A j i ≠ 0) :
    IsIndecomposable A := by
  intro S ⟨i, hi⟩ ⟨j, hj⟩
  by_contra hcon
  have hc : ∀ a b, S a → ¬ S b → A a b = 0 := by
    intro a b ha hb
    by_contra hab
    exact hcon ⟨a, b, ha, hb, hab⟩
  have step : ∀ (a b : Fin n), a.val + 1 = b.val → (S a ↔ S b) := by
    intro a b hab
    constructor
    · intro ha; by_contra hb; exact (h1 a b hab).1 (hc a b ha hb)
    · intro hb; by_contra ha; exact (h1 a b hab).2 (hc b a hb ha)
  have hn : 0 < n := by have := i.2; omega
  have all : ∀ t (ht : t < n), (S ⟨t, ht⟩ ↔ S ⟨0, hn⟩) := by
    intro t
    induction t with
    | zero => intro _; exact Iff.rfl
    | succ t ih =>
      intro ht
      rw [← step ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl]
      exact ih _
  have a1 := all i.1 i.2
  have a2 := all j.1 j.2
  exact hj (a2.2 (a1.1 hi))

theorem sa1 (n : ℕ) (j : Fin n) : Fin.succAbove (1 : Fin (n + 2)) j.succ = j.succ.succ :=
  Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)

theorem det_rec (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (h00 : M 0 0 = 2)
    (h01 : M 0 1 = -1) (h0j : ∀ j : Fin n, M 0 j.succ.succ = 0) (h10 : M 1 0 = -1)
    (hi0 : ∀ i : Fin n, M i.succ.succ 0 = 0) :
    M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succAbove 1 ∘ Fin.succ)).det := by
  have e1 : Fin.succAbove (1 : Fin (n + 2)) 0 = 0 := rfl
  have hB : (M.submatrix Fin.succ (Fin.succAbove 1)).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succAbove 1 ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Matrix.submatrix_apply, e1, Fin.succ_zero_eq_one, h10, hi0, Fin.val_zero,
      pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
      Matrix.submatrix_submatrix]
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, h00, h01, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
  rw [hB]
  ring

def endEmb (n k : ℕ) (hk : k ≤ n) (a : Fin k) : Fin n := ⟨n - k + a, by omega⟩

/-! ## F family -/

theorem cartanF_end (n k : ℕ) (hk : k ≤ n) (a b : Fin k) :
    cartanF n (endEmb n k hk a) (endEmb n k hk b) = cartanF k a b := by
  unfold cartanF endEmb
  simp only
  split_ifs <;> omega

theorem symF_end (n k : ℕ) (hk : k ≤ n) (a : Fin k) :
    symF n (endEmb n k hk a) = symF k a := by
  unfold symF endEmb
  simp only
  split_ifs <;> omega

theorem endEmb_inj (n k : ℕ) (hk : k ≤ n) : Function.Injective (endEmb n k hk) := by
  intro a b h
  simp only [endEmb, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem formF_end (n k : ℕ) (hk : k ≤ n) (w : Fin k → ℤ) :
    cartanForm (symF n) (cartanF n) (Function.extend (endEmb n k hk) w 0) =
      cartanForm (symF k) (cartanF k) w := by
  rw [form_supp _ _ _ (endEmb_inj n k hk)]
  unfold cartanForm
  simp only [cartanF_end, symF_end]

theorem subF_succ (n : ℕ) : (cartanF (n + 1)).submatrix Fin.succ Fin.succ = cartanF n := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanF, Fin.val_succ]
  split_ifs <;> omega

theorem subF_two (n : ℕ) : (cartanF (n + 2)).submatrix (Fin.succ ∘ Fin.succ)
    (Fin.succAbove 1 ∘ Fin.succ) = cartanF n := by
  ext i j
  simp only [Matrix.submatrix_apply, Function.comp, cartanF, sa1, Fin.val_succ]
  split_ifs <;> omega

theorem detF_rec (n : ℕ) (hn : 2 ≤ n) :
    (cartanF (n + 2)).det = 2 * (cartanF (n + 1)).det - (cartanF n).det := by
  rw [det_rec n (cartanF (n + 2)), subF_succ, subF_two]
  all_goals first
    | (simp [cartanF]; done)
    | (intro j; simp [cartanF]; omega)
    | (simp [cartanF]; omega)

theorem detF (n : ℕ) (hn : 2 ≤ n) : (cartanF n).det = 5 - (n : ℤ) := by
  have key : ∀ m, (cartanF (m + 2)).det = 5 - ((m + 2 : ℕ) : ℤ) ∧
      (cartanF (m + 3)).det = 5 - ((m + 3 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [Matrix.det_fin_two]; simp [cartanF]
      · rw [Matrix.det_fin_three]; simp [cartanF]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 3 = (m + 2) + 2 by ring, detF_rec (m + 2) (by omega), ih.1, ih.2]
      push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact (key m).1

theorem gcmF (n : ℕ) : IsGeneralizedCartanMatrix (cartanF n) := by
  refine ⟨fun i => by simp [cartanF], fun i j hij => ?_, fun i j => ?_⟩
  · have : i.val ≠ j.val := Fin.val_ne_of_ne hij
    unfold cartanF; split_ifs <;> omega
  · unfold cartanF; split_ifs <;> constructor <;> intro h <;> omega

theorem symmF (n : ℕ) : IsSymmetrizer (cartanF n) (symF n) := by
  refine ⟨fun i => by unfold symF; split_ifs <;> norm_num, fun i j => ?_⟩
  unfold symF cartanF; split_ifs <;> omega

theorem indecF (n : ℕ) : IsIndecomposable (cartanF n) := by
  apply indec_of_chain
  intro i j h
  unfold cartanF
  constructor
  · rw [if_neg (by omega), if_pos h]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]; split_ifs <;> norm_num

theorem QF4 (x : Fin 4 → ℤ) : cartanForm (symF 4) (cartanF 4) x =
    4*x 0^2 - 4*x 0*x 1 + 4*x 1^2 - 4*x 1*x 2 + 2*x 2^2 - 2*x 2*x 3 + 2*x 3^2 := by
  simp [cartanForm, Fin.sum_univ_four, cartanF, symF]; ring

theorem QF5 (x : Fin 5 → ℤ) : cartanForm (symF 5) (cartanF 5) x =
    4*x 0^2 - 4*x 0*x 1 + 4*x 1^2 - 4*x 1*x 2 + 4*x 2^2 - 4*x 2*x 3 + 2*x 3^2 - 2*x 3*x 4
      + 2*x 4^2 := by
  simp [cartanForm, Fin.sum_univ_five, cartanF, symF]; ring

theorem posF4 (x : Fin 4 → ℤ) (hx : ∃ i, x i ≠ 0) : 0 < cartanForm (symF 4) (cartanF 4) x := by
  rw [QF4]
  have h6 : 6 * (4*x 0^2 - 4*x 0*x 1 + 4*x 1^2 - 4*x 1*x 2 + 2*x 2^2 - 2*x 2*x 3 + 2*x 3^2) =
      6 * (2 * x 0 - x 1)^2 + 2 * (3 * x 1 - 2 * x 2)^2 + (2 * x 2 - 3 * x 3)^2 + 3 * x 3^2 := by
    ring
  by_contra hneg
  push Not at hneg
  have a1 := sq_nonneg (2 * x 0 - x 1)
  have a2 := sq_nonneg (3 * x 1 - 2 * x 2)
  have a3 := sq_nonneg (2 * x 2 - 3 * x 3)
  have a4 := sq_nonneg (x 3)
  have z4 : x 3 ^ 2 = 0 := by nlinarith
  have z4' : x 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z4
  have z3 : (2 * x 2 - 3 * x 3) ^ 2 = 0 := by nlinarith
  have z3' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z3
  have z2 : (3 * x 1 - 2 * x 2) ^ 2 = 0 := by nlinarith
  have z2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z2
  have z1 : (2 * x 0 - x 1) ^ 2 = 0 := by nlinarith
  have z1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1
  obtain ⟨i, hi⟩ := hx
  apply hi
  fin_cases i <;> simp <;> omega

theorem psdF4 (x : Fin 4 → ℤ) : 0 ≤ cartanForm (symF 4) (cartanF 4) x := by
  rw [QF4]
  nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2),
    sq_nonneg (2 * x 2 - 3 * x 3), sq_nonneg (x 3)]

theorem psdF5 (x : Fin 5 → ℤ) : 0 ≤ cartanForm (symF 5) (cartanF 5) x := by
  rw [QF5]
  nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2),
    sq_nonneg (4 * x 2 - 3 * x 3), sq_nonneg (x 3 - 2 * x 4)]

def uF5 : Fin 5 → ℤ := ![1, 2, 3, 4, 2]

theorem nullF5 : ∀ i, ∑ j, cartanF 5 i j * uF5 j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_five, cartanF, uF5]

def vF6 : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 3]

theorem negF6 : cartanForm (symF 6) (cartanF 6) vF6 < 0 := by
  simp [cartanForm, Fin.sum_univ_six, cartanF, symF, vF6]

theorem psdF_small (n : ℕ) (h4 : 4 ≤ n) (h5 : n ≤ 5) (x : Fin n → ℤ) :
    0 ≤ cartanForm (symF n) (cartanF n) x := by
  interval_cases n
  · exact psdF4 x
  · exact psdF5 x

theorem partF (n : ℕ) (hn : 4 ≤ n) :
      IsGeneralizedCartanMatrix (cartanF n) ∧
      IsIndecomposable (cartanF n) ∧
      (cartanF n).det = 5 - (n : ℤ) ∧
      (IsFiniteType (cartanF n) (symF n) ↔ n = 4) ∧
      (IsAffineType (cartanF n) (symF n) ↔ n = 5) ∧
      (IsIndefiniteType (cartanF n) (symF n) ↔ 6 ≤ n) := by
  have hneg : 6 ≤ n → ∃ x, cartanForm (symF n) (cartanF n) x < 0 := by
    intro h6
    refine ⟨Function.extend (endEmb n 6 h6) vF6 0, ?_⟩
    rw [formF_end]; exact negF6
  refine ⟨gcmF n, indecF n, detF n (by omega), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, hpos⟩
    by_contra h4
    have h5 : 5 ≤ n := by omega
    have := hpos (Function.extend (endEmb n 5 h5) uF5 0)
      (extend_ne _ (endEmb_inj n 5 h5) uF5 0 (by simp [uF5]))
    rw [formF_end, form_null _ _ _ nullF5] at this
    exact lt_irrefl _ this
  · rintro rfl; exact ⟨symmF 4, posF4⟩
  · rintro ⟨_, hpsd, u, hu, hnull⟩
    by_contra h5
    rcases (show n = 4 ∨ 6 ≤ n by omega) with h | h
    · subst h
      have := posF4 u ⟨0, (hu 0).ne'⟩
      rw [form_null _ _ _ hnull] at this
      exact lt_irrefl _ this
    · obtain ⟨x, hx⟩ := hneg h
      exact absurd (hpsd x) (not_le.mpr hx)
  · rintro rfl
    refine ⟨symmF 5, psdF5, uF5, ?_, nullF5⟩
    intro i; fin_cases i <;> simp [uF5]
  · rintro ⟨_, x, hx⟩
    by_contra h6
    exact absurd (psdF_small n hn (by omega) x) (not_le.mpr hx)
  · intro h6
    exact ⟨symmF n, hneg h6⟩

/-! ## G family -/

theorem cartanG_end (n k : ℕ) (hk : k ≤ n) (a b : Fin k) :
    cartanG n (endEmb n k hk a) (endEmb n k hk b) = cartanG k a b := by
  unfold cartanG endEmb
  simp only
  split_ifs <;> omega

theorem symG_end (n k : ℕ) (hk : k ≤ n) (a : Fin k) :
    symG n (endEmb n k hk a) = symG k a := by
  unfold symG endEmb
  simp only
  split_ifs <;> omega

theorem formG_end (n k : ℕ) (hk : k ≤ n) (w : Fin k → ℤ) :
    cartanForm (symG n) (cartanG n) (Function.extend (endEmb n k hk) w 0) =
      cartanForm (symG k) (cartanG k) w := by
  rw [form_supp _ _ _ (endEmb_inj n k hk)]
  unfold cartanForm
  simp only [cartanG_end, symG_end]

theorem subG_succ (n : ℕ) : (cartanG (n + 1)).submatrix Fin.succ Fin.succ = cartanG n := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanG, Fin.val_succ]
  split_ifs <;> omega

theorem subG_two (n : ℕ) : (cartanG (n + 2)).submatrix (Fin.succ ∘ Fin.succ)
    (Fin.succAbove 1 ∘ Fin.succ) = cartanG n := by
  ext i j
  simp only [Matrix.submatrix_apply, Function.comp, cartanG, sa1, Fin.val_succ]
  split_ifs <;> omega

theorem detG_rec (n : ℕ) (hn : 1 ≤ n) :
    (cartanG (n + 2)).det = 2 * (cartanG (n + 1)).det - (cartanG n).det := by
  rw [det_rec n (cartanG (n + 2)), subG_succ, subG_two]
  all_goals first
    | (simp [cartanG]; done)
    | (intro j; simp [cartanG]; omega)
    | (simp [cartanG]; omega)

theorem detG (n : ℕ) (hn : 1 ≤ n) : (cartanG n).det = 3 - (n : ℤ) := by
  have key : ∀ m, (cartanG (m + 1)).det = 3 - ((m + 1 : ℕ) : ℤ) ∧
      (cartanG (m + 2)).det = 3 - ((m + 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [Matrix.det_fin_one]; simp [cartanG]
      · rw [Matrix.det_fin_two]; simp [cartanG]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 2 = (m + 1) + 2 by ring, detG_rec (m + 1) (by omega), ih.1, ih.2]
      push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1

theorem gcmG (n : ℕ) : IsGeneralizedCartanMatrix (cartanG n) := by
  refine ⟨fun i => by simp [cartanG], fun i j hij => ?_, fun i j => ?_⟩
  · have : i.val ≠ j.val := Fin.val_ne_of_ne hij
    unfold cartanG; split_ifs <;> omega
  · unfold cartanG; split_ifs <;> constructor <;> intro h <;> omega

theorem symmG (n : ℕ) : IsSymmetrizer (cartanG n) (symG n) := by
  refine ⟨fun i => by unfold symG; split_ifs <;> norm_num, fun i j => ?_⟩
  unfold symG cartanG; split_ifs <;> omega

theorem indecG (n : ℕ) : IsIndecomposable (cartanG n) := by
  apply indec_of_chain
  intro i j h
  unfold cartanG
  constructor
  · rw [if_neg (by omega), if_pos h]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]; split_ifs <;> norm_num

theorem QG2 (x : Fin 2 → ℤ) : cartanForm (symG 2) (cartanG 2) x =
    6*x 0^2 - 6*x 0*x 1 + 2*x 1^2 := by
  simp [cartanForm, Fin.sum_univ_two, cartanG, symG]; ring

theorem QG3 (x : Fin 3 → ℤ) : cartanForm (symG 3) (cartanG 3) x =
    6*x 0^2 - 6*x 0*x 1 + 6*x 1^2 - 6*x 1*x 2 + 2*x 2^2 := by
  simp [cartanForm, Fin.sum_univ_three, cartanG, symG]; ring

theorem posG2 (x : Fin 2 → ℤ) (hx : ∃ i, x i ≠ 0) : 0 < cartanForm (symG 2) (cartanG 2) x := by
  rw [QG2]
  by_contra hneg
  push Not at hneg
  have a1 := sq_nonneg (2 * x 0 - x 1)
  have a2 := sq_nonneg (x 1)
  have z2 : x 1 ^ 2 = 0 := by nlinarith
  have z2' : x 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z2
  have z1 : (2 * x 0 - x 1) ^ 2 = 0 := by nlinarith
  have z1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1
  obtain ⟨i, hi⟩ := hx
  apply hi
  fin_cases i <;> simp <;> omega

theorem psdG2 (x : Fin 2 → ℤ) : 0 ≤ cartanForm (symG 2) (cartanG 2) x := by
  rw [QG2]; nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1)]

theorem psdG3 (x : Fin 3 → ℤ) : 0 ≤ cartanForm (symG 3) (cartanG 3) x := by
  rw [QG3]; nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (3 * x 1 - 2 * x 2)]

def uG3 : Fin 3 → ℤ := ![1, 2, 3]

theorem nullG3 : ∀ i, ∑ j, cartanG 3 i j * uG3 j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_three, cartanG, uG3]

def vG4 : Fin 4 → ℤ := ![1, 2, 3, 4]

theorem negG4 : cartanForm (symG 4) (cartanG 4) vG4 < 0 := by
  simp [cartanForm, Fin.sum_univ_four, cartanG, symG, vG4]

theorem psdG_small (n : ℕ) (h2 : 2 ≤ n) (h3 : n ≤ 3) (x : Fin n → ℤ) :
    0 ≤ cartanForm (symG n) (cartanG n) x := by
  interval_cases n
  · exact psdG2 x
  · exact psdG3 x

theorem partG (n : ℕ) (hn : 2 ≤ n) :
      IsGeneralizedCartanMatrix (cartanG n) ∧
      IsIndecomposable (cartanG n) ∧
      (cartanG n).det = 3 - (n : ℤ) ∧
      (IsFiniteType (cartanG n) (symG n) ↔ n = 2) ∧
      (IsAffineType (cartanG n) (symG n) ↔ n = 3) ∧
      (IsIndefiniteType (cartanG n) (symG n) ↔ 4 ≤ n) := by
  have hneg : 4 ≤ n → ∃ x, cartanForm (symG n) (cartanG n) x < 0 := by
    intro h4
    refine ⟨Function.extend (endEmb n 4 h4) vG4 0, ?_⟩
    rw [formG_end]; exact negG4
  refine ⟨gcmG n, indecG n, detG n (by omega), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, hpos⟩
    by_contra h2
    have h3 : 3 ≤ n := by omega
    have := hpos (Function.extend (endEmb n 3 h3) uG3 0)
      (extend_ne _ (endEmb_inj n 3 h3) uG3 0 (by simp [uG3]))
    rw [formG_end, form_null _ _ _ nullG3] at this
    exact lt_irrefl _ this
  · rintro rfl; exact ⟨symmG 2, posG2⟩
  · rintro ⟨_, hpsd, u, hu, hnull⟩
    by_contra h3
    rcases (show n = 2 ∨ 4 ≤ n by omega) with h | h
    · subst h
      have := posG2 u ⟨0, (hu 0).ne'⟩
      rw [form_null _ _ _ hnull] at this
      exact lt_irrefl _ this
    · obtain ⟨x, hx⟩ := hneg h
      exact absurd (hpsd x) (not_le.mpr hx)
  · rintro rfl
    refine ⟨symmG 3, psdG3, uG3, ?_, nullG3⟩
    intro i; fin_cases i <;> simp [uG3]
  · rintro ⟨_, x, hx⟩
    by_contra h4
    exact absurd (psdG_small n hn (by omega) x) (not_le.mpr hx)
  · intro h4
    exact ⟨symmG n, hneg h4⟩

/-! ## Parts 3 and 4 -/

theorem no_ext {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → Fin n) (he : Function.Injective e)
    (hk : 0 < k) (hkn : k < n) (hA : IsGeneralizedCartanMatrix A) (hI : IsIndecomposable A)
    (hsub : ∀ a b, A (e a) (e b) = C a b) (W : Fin k → Fin k → ℤ)
    (hW : ∀ c a, ∑ b, C a b * W c b = if a = c then 1 else 0) (hWpos : ∀ c b, 0 ≤ W c b)
    (hWdiag : ∀ c, 2 ≤ W c c) : ¬ IsFiniteType A d := by
  rintro ⟨⟨hdpos, hdsym⟩, hpos⟩
  obtain ⟨hdiag, hoff, hzero⟩ := hA
  have hnot : ∃ j, ¬ (fun t => ∃ a, e a = t) j := by
    by_contra hc
    push Not at hc
    have hs : Function.Surjective e := fun t => hc t
    have := Fintype.card_le_of_surjective e hs
    simp at this
    omega
  obtain ⟨i, v, ⟨c, rfl⟩, hv, hcv⟩ := hI (fun t => ∃ a, e a = t) ⟨e ⟨0, hk⟩, _, rfl⟩ hnot
  have hva : ∀ a, e a ≠ v := fun a h => hv ⟨a, h⟩
  let f : Fin (k + 1) → Fin n := Fin.lastCases (motive := fun _ => Fin n) v e
  let w : Fin (k + 1) → ℤ := Fin.lastCases (motive := fun _ => ℤ) 1 (W c)
  have hf : Function.Injective f := by
    intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (hva b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hva a)
      | cast b =>
        simp only [f, Fin.lastCases_castSucc] at h
        rw [he h]
  have hQpos := hpos (Function.extend f w 0)
    (extend_ne f hf w (Fin.last k) (by simp [w]))
  rw [form_supp _ _ _ hf] at hQpos
  simp only [Fin.sum_univ_castSucc, f, w, Fin.lastCases_castSucc, Fin.lastCases_last,
    Finset.sum_add_distrib, hsub, mul_one] at hQpos
  -- T1
  have T1 : ∑ a, ∑ b, d (e a) * C a b * W c a * W c b = d (e c) * W c c := by
    have : ∀ a, ∑ b, d (e a) * C a b * W c a * W c b = d (e a) * W c a * ∑ b, C a b * W c b := by
      intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    simp_rw [this, hW]
    simp
  have T3 : ∑ b, d v * A v (e b) * W c b = ∑ a, d (e a) * A (e a) v * W c a := by
    apply Finset.sum_congr rfl; intro b _; rw [hdsym v (e b)]
  set g : Fin k → ℤ := fun a => d (e a) * A (e a) v * W c a with hg
  have T2 : ∑ a, g a ≤ g c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have : ∑ a ∈ Finset.univ.erase c, g a ≤ 0 := by
      apply Finset.sum_nonpos
      intro a _
      have h1 := hdpos (e a)
      have h2 := hoff (e a) v (hva a)
      have h3 := hWpos c a
      simp only [g]
      have : d (e a) * A (e a) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le h2
      exact mul_nonpos_of_nonpos_of_nonneg this h3
    linarith
  have hα : A (e c) v ≤ -1 := by
    have := hoff (e c) v (hva c); omega
  have hβ : A v (e c) ≤ -1 := by
    have h1 := hoff v (e c) (hva c).symm
    have h2 : A v (e c) ≠ 0 := fun h => hcv ((hzero (e c) v).2 h)
    omega
  have hsymc := hdsym (e c) v
  have hDv := hdpos v
  have hDc := hdpos (e c)
  have hWc := hWdiag c
  have k1 : d v * A v (e c) ≤ -d v := by nlinarith
  have k2 : d (e c) * A (e c) v ≤ -d (e c) := by nlinarith
  have k3 : d (e c) * A (e c) v * (W c c - 1) ≤ -d (e c) * (W c c - 1) :=
    mul_le_mul_of_nonneg_right k2 (by linarith)
  have hvv := hdiag v
  have T2' : ∑ a, d (e a) * A (e a) v * W c a ≤ d (e c) * A (e c) v * W c c := T2
  rw [T1, T3, hvv] at hQpos
  nlinarith

def WF : Fin 4 → Fin 4 → ℤ := ![![2, 3, 4, 2], ![3, 6, 8, 4], ![2, 4, 6, 3], ![1, 2, 3, 2]]

def WG : Fin 2 → Fin 2 → ℤ := ![![2, 3], ![1, 2]]

theorem sol : type_of% @OMA.S_mo_361507.main := by
  refine ⟨partF, partG, ?_, ?_⟩
  · intro n A d e h5 hA hI he hsub
    refine no_ext A d (cartanF 4) e he (by norm_num) (by omega) hA hI hsub WF ?_ ?_ ?_
    · intro c a; fin_cases c <;> fin_cases a <;> simp [Fin.sum_univ_four, cartanF, WF]
    · intro c b; fin_cases c <;> fin_cases b <;> simp [WF]
    · intro c; fin_cases c <;> simp [WF]
  · intro n A d e h3 hA hI he hsub
    refine no_ext A d (cartanG 2) e he (by norm_num) (by omega) hA hI hsub WG ?_ ?_ ?_
    · intro c a; fin_cases c <;> fin_cases a <;> simp [Fin.sum_univ_two, cartanG, WG]
    · intro c b; fin_cases c <;> fin_cases b <;> simp [WG]
    · intro c; fin_cases c <;> simp [WG]

end OMA.X210w5F

theorem OMA.solution : type_of% @OMA.S_mo_361507.main := OMA.X210w5F.sol
