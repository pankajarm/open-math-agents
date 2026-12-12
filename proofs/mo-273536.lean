import OMAStatements.S_mo_273536
import Mathlib
-- Credit: @pankajarm

open Finset

namespace X273

open OMA.S_mo_273536

theorem bf_congr {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y x' y' : Col n)
    (hx : ∀ i ∈ s, x i = x' i) (hy : ∀ j ∈ t, y j = y' j) :
    blockForm G s t x y = blockForm G s t x' y' := by
  unfold blockForm
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hx i hi, hy j hj]

def ind {n : ℕ} (s : Finset (Fin n)) (x : Col n) : Col n := fun i => if i ∈ s then x i else 0

theorem bf_ind {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) :
    blockForm G s t x y = blockForm G univ univ (ind s x) (ind t y) := by
  unfold blockForm ind
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem bf_empty_left {n : ℕ} (G : Gram n) (t : Finset (Fin n)) (x y : Col n) :
    blockForm G ∅ t x y = 0 := by simp [blockForm]

theorem reaches_nonempty {n : ℕ} (G : Gram n) (s : Finset (Fin n)) (r : ℝ) (h : reaches G s r) :
    s.Nonempty ∧ sᶜ.Nonempty := by
  obtain ⟨x, y, h1, h2, -⟩ := h
  constructor
  · rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [bf_empty_left] at h1
  · rw [Finset.nonempty_iff_ne_empty]; intro he; rw [he, bf_empty_left] at h2; exact lt_irrefl _ h2

theorem part1 {n : ℕ} (G : Gram n) (r : ℝ) : (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i*y i=0) ∧
        0<blockForm G univ univ x x ∧ 0<blockForm G univ univ y y ∧
        r*(blockForm G univ univ x x * blockForm G univ univ y y) ≤ (blockForm G univ univ x y)^2 := by
  constructor
  · rintro ⟨s, x, y, h1, h2, h3⟩
    refine ⟨ind s x, ind sᶜ y, fun i => ?_, ?_, ?_, ?_⟩
    · unfold ind; by_cases hi : i ∈ s <;> simp [hi]
    · rwa [← bf_ind]
    · rwa [← bf_ind]
    · rwa [← bf_ind G s s, ← bf_ind G sᶜ sᶜ, ← bf_ind G s sᶜ]
  · rintro ⟨x, y, hxy, h1, h2, h3⟩
    classical
    let s := univ.filter (fun i => x i ≠ 0)
    have ex : ind s x = x := by
      ext i; unfold ind; by_cases hi : x i = 0 <;> simp [s, hi]
    have ey : ind sᶜ y = y := by
      ext i; unfold ind
      by_cases hi : x i = 0
      · simp [s, hi]
      · have := hxy i
        simp [s, hi]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hi
        · exact h.symm
    refine ⟨s, x, y, ?_, ?_, ?_⟩
    · rw [bf_ind G s s, ex]; exact h1
    · rw [bf_ind G sᶜ sᶜ, ey]; exact h2
    · rw [bf_ind G s s, bf_ind G sᶜ sᶜ, bf_ind G s sᶜ, ex, ey]; exact h3

theorem bf_smul_left {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (c : ℝ) (x y : Col n) :
    blockForm G s t (fun i => c * x i) y = c * blockForm G s t x y := by
  unfold blockForm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem bf_smul_right {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (c : ℝ) (x y : Col n) :
    blockForm G s t x (fun i => c * y i) = c * blockForm G s t x y := by
  unfold blockForm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem pd_pos {n : ℕ} (G : Gram n) (hG : ∀ z : Col n, z≠0 → 0<blockForm G univ univ z z)
    (s : Finset (Fin n)) (z : Col n) : 0 ≤ blockForm G s s z z ∧
      (blockForm G s s z z = 0 → ∀ i ∈ s, z i = 0) := by
  rw [bf_ind]
  by_cases h : ind s z = 0
  · refine ⟨by rw [h]; simp [blockForm], fun _ i hi => ?_⟩
    have := congrFun h i; simpa [ind, hi] using this
  · have := hG _ h
    exact ⟨this.le, fun h' => absurd h' this.ne'⟩

theorem part2 {n : ℕ} (G : Gram n) (hG : ∀ z : Col n, z≠0 → 0<blockForm G univ univ z z)
    (s : Finset (Fin n)) (t : ℝ) (ht : 0<t) :
    (reaches G s (t^2) ↔ ∃ z : Col n, z≠0 ∧ pencil G s t z≤0) := by
  classical
  constructor
  · rintro ⟨x, y, hA, hC, hB⟩
    set A := blockForm G s s x x
    set C := blockForm G sᶜ sᶜ y y
    set B := blockForm G s sᶜ x y
    set c := -B / (t * A)
    let z : Col n := fun i => if i ∈ s then c * x i else y i
    have e1 : blockForm G s s z z = c * c * A := by
      rw [bf_congr G s s z z (fun i => c * x i) (fun i => c * x i)
        (fun i hi => by simp [z, hi]) (fun i hi => by simp [z, hi]), bf_smul_left, bf_smul_right]
      ring
    have e2 : blockForm G sᶜ sᶜ z z = C := by
      rw [bf_congr G sᶜ sᶜ z z y y (fun i hi => by simp_all [z]) (fun i hi => by simp_all [z])]
    have e3 : blockForm G s sᶜ z z = c * B := by
      rw [bf_congr G s sᶜ z z (fun i => c * x i) y
        (fun i hi => by simp [z, hi]) (fun i hi => by simp_all [z]), bf_smul_left]
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have : blockForm G sᶜ sᶜ z z = 0 := by rw [hz]; simp [blockForm]
      rw [e2] at this; linarith
    · unfold pencil
      rw [e1, e2, e3]
      have htA : 0 < t * A := mul_pos ht hA
      have : t * (c * c * A + C) + 2 * (c * B) = (t ^ 2 * (A * C) - B ^ 2) / (t * A) := by
        simp only [c]; field_simp; ring
      rw [this]
      apply div_nonpos_of_nonpos_of_nonneg _ htA.le
      linarith
  · rintro ⟨z, hz, hp⟩
    unfold pencil at hp
    obtain ⟨hA0, hA⟩ := pd_pos G hG s z
    obtain ⟨hC0, hC⟩ := pd_pos G hG sᶜ z
    set A := blockForm G s s z z
    set C := blockForm G sᶜ sᶜ z z
    set B := blockForm G s sᶜ z z
    have hzero : A = 0 → C = 0 → False := by
      intro a c
      apply hz; ext i
      by_cases hi : i ∈ s
      · exact hA a i hi
      · exact hC c i (Finset.mem_compl.mpr hi)
    have hBA : A = 0 → B = 0 := by
      intro a
      have := bf_congr G s sᶜ z z 0 z (fun i hi => hA a i hi) (fun _ _ => rfl)
      show blockForm G s sᶜ z z = 0
      rw [this]; simp [blockForm]
    have hBC : C = 0 → B = 0 := by
      intro c
      have := bf_congr G s sᶜ z z z 0 (fun _ _ => rfl) (fun i hi => hC c i hi)
      show blockForm G s sᶜ z z = 0
      rw [this]; simp [blockForm]
    have hApos : 0 < A := by
      rcases lt_or_eq_of_le hA0 with h | h
      · exact h
      · exfalso; have hb := hBA h.symm; rw [← h, hb] at hp
        have : C ≤ 0 := by nlinarith
        exact hzero h.symm (le_antisymm this hC0)
    have hCpos : 0 < C := by
      rcases lt_or_eq_of_le hC0 with h | h
      · exact h
      · exfalso; have hb := hBC h.symm; rw [← h, hb] at hp
        have : A ≤ 0 := by nlinarith
        exact (lt_irrefl _ (lt_of_lt_of_le hApos this))
    refine ⟨z, z, hApos, hCpos, ?_⟩
    have hB : B ≤ -(t * (A + C)) / 2 := by linarith
    have hB' : 0 ≤ t * (A + C) := by positivity
    nlinarith [sq_nonneg (A - C), mul_pos ht ht]

theorem sumTable_mem {n : ℕ} (w : Fin n → ℕ) : ∀ (l : List (Fin n)), l.Nodup → ∀ a : ℕ,
    a ∈ sumTable w l ↔ ∃ s : Finset (Fin n), s ⊆ l.toFinset ∧ mass w s = a
  | [], _, a => by
    simp only [sumTable, Finset.mem_singleton, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp [mass]⟩
    · rintro ⟨s, rfl, h⟩; simp [mass] at h; exact h.symm
  | i :: is, hnd, a => by
    have hi : i ∉ is := (List.nodup_cons.mp hnd).1
    have ih := sumTable_mem w is (List.nodup_cons.mp hnd).2
    simp only [sumTable, Finset.mem_union, Finset.mem_image, List.toFinset_cons]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · obtain ⟨s, hs, rfl⟩ := (ih a).mp h
        exact ⟨s, hs.trans (Finset.subset_insert _ _), rfl⟩
      · obtain ⟨s, hs, rfl⟩ := (ih b).mp hb
        have his : i ∉ s := fun h => hi (List.mem_toFinset.mp (hs h))
        refine ⟨insert i s, Finset.insert_subset_insert _ hs, ?_⟩
        simp [mass, Finset.sum_insert his]
    · rintro ⟨s, hs, rfl⟩
      by_cases his : i ∈ s
      · right
        refine ⟨mass w (s.erase i), (ih _).mpr ⟨s.erase i, ?_, rfl⟩, ?_⟩
        · intro j hj
          have := hs (Finset.mem_of_mem_erase hj)
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd h (Finset.ne_of_mem_erase hj)
          · exact h
        · simp only [mass]; rw [Finset.add_sum_erase _ _ his]
      · left
        refine (ih _).mpr ⟨s, ?_, rfl⟩
        intro j hj
        rcases Finset.mem_insert.mp (hs hj) with h | h
        · exact absurd (h ▸ hj) his
        · exact h

theorem part7 {n : ℕ} (w : Fin n → ℕ) (a : ℕ) : a∈totals w ↔ ∃ s : Finset (Fin n), mass w s=a := by
  rw [totals, sumTable_mem w _ (List.nodup_finRange n)]
  simp

theorem sd_sq : ∀ (L w : ℕ), w < 4 ^ L →
    ∑ k : Fin L, ∑ r : Fin 3, (squareDigit L w k r) ^ 2 = w
  | 0, w, h => by simp at h; simp [h]
  | L + 1, w, h => by
    rw [Fin.sum_univ_succ]
    simp only [squareDigit, Fin.cases_zero, Fin.cases_succ, mul_pow]
    rw [Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
      sd_sq L (w / 4) (by rw [pow_succ] at h; omega)]
    rw [Fin.sum_univ_three]
    have h4 : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hw : w = w % 4 + 4 * (w / 4) := (Nat.mod_add_div w 4).symm
    generalize w % 4 = d at h4 hw ⊢
    interval_cases d <;> simp <;> omega

theorem gram_int {n : ℕ} (w : Fin n → ℕ) (L : ℕ) (hwL : ∀ i, w i < 4 ^ L) (i j : Fin n) :
    ∑ t : Row n L, integerEntry w L t i * integerEntry w L t j =
      2 * ((if i = j then (w i : ℤ) else 0) + (w i : ℤ) * w j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [integerEntry, if_true, Bool.false_eq_true, if_false, neg_mul_neg]
  rw [← two_mul]
  congr 1
  rw [Fintype.sum_option]
  simp only [unsignedEntry]
  rw [add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    split_ifs with hij
    · subst hij
      have := sd_sq L (w i) (hwL i)
      rw [Fintype.sum_prod_type]
      have h2 : (∑ k : Fin L, ∑ r : Fin 3, ((squareDigit L (w i) k r : ℤ) * (squareDigit L (w i) k r : ℤ)))
          = ((∑ k : Fin L, ∑ r : Fin 3, (squareDigit L (w i) k r) ^ 2 : ℕ) : ℤ) := by
        push_cast; simp only [sq]
      rw [h2, this]
    · simp
  · intro b _ hb; simp [hb]
  · simp

theorem gram_eq {n : ℕ} (w : Fin n → ℕ) (L : ℕ) (hwL : ∀ i, w i < 4 ^ L) (i j : Fin n) :
    inputGram (design w L) i j = 2 * ((if i = j then (w i : ℝ) else 0) + (w i : ℝ) * w j) := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (gram_int w L hwL i j)
  simp only [inputGram, design]
  push_cast at this
  rw [this]

theorem bfD {n : ℕ} (w : Fin n → ℕ) (L : ℕ) (hwL : ∀ i, w i < 4 ^ L) (s t : Finset (Fin n))
    (x y : Col n) :
    blockForm (inputGram (design w L)) s t x y =
      2 * ((∑ i ∈ s, x i * (w i : ℝ)) * (∑ j ∈ t, y j * (w j : ℝ)) +
        ∑ i ∈ s, if i ∈ t then (w i : ℝ) * x i * y i else 0) := by
  unfold blockForm
  simp only [gram_eq w L hwL]
  rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∑ j ∈ t, x i * (2 * ((if i = j then (w i : ℝ) else 0) + (w i : ℝ) * w j)) * y j =
      ∑ j ∈ t, (2 * (x i * (w i : ℝ) * (y j * w j))) +
        ∑ j ∈ t, (if i = j then 2 * ((w i : ℝ) * x i * y i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; ring
    · ring
  rw [this, Finset.sum_ite_eq]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
  · split_ifs <;> simp

theorem bf_same {n : ℕ} (w : Fin n → ℕ) (L : ℕ) (hwL : ∀ i, w i < 4 ^ L) (s : Finset (Fin n))
    (x : Col n) :
    blockForm (inputGram (design w L)) s s x x =
      2 * ((∑ i ∈ s, x i * (w i : ℝ)) ^ 2 + ∑ i ∈ s, (w i : ℝ) * x i ^ 2) := by
  rw [bfD w L hwL, sq]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]; ring

theorem bf_cross {n : ℕ} (w : Fin n → ℕ) (L : ℕ) (hwL : ∀ i, w i < 4 ^ L) (s : Finset (Fin n))
    (x y : Col n) :
    blockForm (inputGram (design w L)) s sᶜ x y =
      2 * ((∑ i ∈ s, x i * (w i : ℝ)) * (∑ j ∈ sᶜ, y j * (w j : ℝ))) := by
  rw [bfD w L hwL]
  congr 1
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun i hi => by rw [if_neg (by simpa using hi)]

theorem cs {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) (x : Col n) :
    (∑ i ∈ s, x i * (w i : ℝ)) ^ 2 ≤ (∑ i ∈ s, (w i : ℝ)) * ∑ i ∈ s, (w i : ℝ) * x i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * x i)
  have h1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = x i * (w i : ℝ) := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
  have h2 : ∀ i, Real.sqrt (w i) ^ 2 = (w i : ℝ) := fun i => Real.sq_sqrt (Nat.cast_nonneg _)
  have h3 : ∀ i, (Real.sqrt (w i) * x i) ^ 2 = (w i : ℝ) * x i ^ 2 := by
    intro i; rw [mul_pow, h2]
  simp only [h1, h2, h3] at this
  exact this

theorem mass_cast {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) :
    (mass w s : ℝ) = ∑ i ∈ s, (w i : ℝ) := by simp [mass]

theorem mass_pos {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (s : Finset (Fin n))
    (hs : s.Nonempty) : (0 : ℝ) < mass w s := by
  rw [mass_cast]
  exact Finset.sum_pos (fun i _ => by exact_mod_cast hw i) hs

theorem part4 {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (hwL : ∀ i, w i < 4 ^ L)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hc : sᶜ.Nonempty) (r : ℝ) :
    reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ) := by
  have ha := mass_pos w hw s hs
  have hb := mass_pos w hw sᶜ hc
  set a : ℝ := (mass w s : ℝ)
  set b : ℝ := (mass w sᶜ : ℝ)
  unfold reaches
  simp only [bf_same w L hwL, bf_cross w L hwL]
  constructor
  · rintro ⟨x, y, hA, hC, h⟩
    set p := ∑ i ∈ s, x i * (w i : ℝ)
    set P := ∑ i ∈ s, (w i : ℝ) * x i ^ 2
    set q := ∑ j ∈ sᶜ, y j * (w j : ℝ)
    set Q := ∑ j ∈ sᶜ, (w j : ℝ) * y j ^ 2
    have cs1 : p ^ 2 ≤ a * P := by have := cs w s x; rw [← mass_cast] at this; exact this
    have cs2 : q ^ 2 ≤ b * Q := by have := cs w sᶜ y; rw [← mass_cast] at this; exact this
    have hA' : 0 < p ^ 2 + P := by linarith
    have hC' : 0 < q ^ 2 + Q := by linarith
    have h' : r * ((p ^ 2 + P) * (q ^ 2 + Q)) ≤ p ^ 2 * q ^ 2 := by nlinarith
    have e1 : p ^ 2 * (1 + a) ≤ a * (p ^ 2 + P) := by nlinarith
    have e2 : q ^ 2 * (1 + b) ≤ b * (q ^ 2 + Q) := by nlinarith
    have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ (1 + a) * (1 + b))
    have e5 : r * ((1 + a) * (1 + b)) * ((p ^ 2 + P) * (q ^ 2 + Q)) ≤
        a * b * ((p ^ 2 + P) * (q ^ 2 + Q)) := by nlinarith
    have e6 := le_of_mul_le_mul_right e5 (mul_pos hA' hC')
    rw [splitScore, le_div_iff₀ (by positivity)]
    exact e6
  · intro h
    rw [splitScore, le_div_iff₀ (by positivity)] at h
    refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · simp only [one_mul, one_pow, mul_one, ← mass_cast]; positivity
    · simp only [one_mul, one_pow, mul_one, ← mass_cast]; positivity
    · simp only [one_mul, one_pow, mul_one, ← mass_cast]
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * a * b)
      nlinarith

theorem thr_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / (2 + (a + b))) ^ 2 ≤ splitScore a b ↔ a = b := by
  rw [splitScore, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : a * b * (2 + (a + b)) ^ 2 - (a + b) ^ 2 * ((1 + a) * (1 + b)) =
      -((1 + a + b) * (a - b) ^ 2) := by ring
  constructor
  · intro h
    have h1 : (1 + a + b) * (a - b) ^ 2 ≤ 0 := by linarith
    have h2 : (a - b) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (by linarith : (0 : ℝ) < 1 + a + b) hc
      linarith
    have : (a - b) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rintro rfl
    have : (a - a) ^ 2 = 0 := by ring
    rw [this] at key
    linarith

theorem part5 {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (hwL : ∀ i, w i < 4 ^ L)
    (s : Finset (Fin n)) :
    reaches (inputGram (design w L)) s (partitionThreshold w) ↔
        s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s=mass w sᶜ := by
  have htot : (mass w univ : ℝ) = (mass w s : ℝ) + mass w sᶜ := by
    simp only [mass_cast]; rw [Finset.sum_add_sum_compl]
  have key : partitionThreshold w = (((mass w s : ℝ) + mass w sᶜ) / (2 + ((mass w s : ℝ) + mass w sᶜ))) ^ 2 := by
    rw [partitionThreshold, htot]
  constructor
  · intro h
    obtain ⟨hs, hc⟩ := reaches_nonempty _ _ _ h
    rw [part4 w hw hwL s hs hc, key, thr_iff _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
    exact ⟨hs, hc, by exact_mod_cast h⟩
  · rintro ⟨hs, hc, he⟩
    rw [part4 w hw hwL s hs hc, key, thr_iff _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast he

theorem part6 {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (hwL : ∀ i, w i < 4 ^ L)
    (hM : 0 < mass w univ) :
    ((∃ s, reaches (inputGram (design w L)) s (partitionThreshold w)) ↔
        mass w univ % 2=0 ∧ mass w univ / 2∈totals w) := by
  have htot : ∀ s : Finset (Fin n), mass w univ = mass w s + mass w sᶜ := by
    intro s; simp only [mass]; rw [Finset.sum_add_sum_compl]
  simp only [part5 w hw hwL, part7]
  constructor
  · rintro ⟨s, -, -, he⟩
    have := htot s
    exact ⟨by omega, s, by omega⟩
  · rintro ⟨h2, s, hs⟩
    have := htot s
    refine ⟨s, ?_, ?_, by omega⟩
    · rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      have : mass w ∅ = 0 := by simp [mass]
      omega
    · rw [Finset.nonempty_iff_ne_empty]; intro he
      have : mass w sᶜ = 0 := by rw [he]; simp [mass]
      omega

end X273

theorem OMA.solution : type_of% @OMA.S_mo_273536.main := by
  refine ⟨fun G r => X273.part1 G r, fun G hG s t ht => X273.part2 G hG s t ht, ?_,
    fun w a => X273.part7 w a⟩
  intro n L w hw hwL
  refine ⟨?_, ?_, ?_, fun s hs hc r => X273.part4 w hw hwL s hs hc r,
    fun s => X273.part5 w hw hwL s, fun hM => X273.part6 w hw hwL hM⟩
  · intro i
    simp only [OMA.S_mo_273536.design, OMA.S_mo_273536.integerEntry]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, Int.cast_neg]
    rw [← Finset.sum_add_distrib]
    simp
  · intro x hx
    rw [X273.bf_same w L hwL]
    have : 0 < ∑ i, (w i : ℝ) * x i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      apply Finset.sum_pos' (fun j _ => by positivity)
      exact ⟨i, Finset.mem_univ _, mul_pos (by exact_mod_cast hw i) (by positivity)⟩
    positivity
  · simp [Fintype.card_prod, Fintype.card_option]
    ring
