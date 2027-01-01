import OMAStatements.S_mo_283193_c2
import Mathlib

namespace MO283193

open OMA.S_mo_283193_c2

/-- The exponent vector of a word read from position `i`: the letter `b` moves one step to the right, and any
other letter is counted at the current position. -/
noncomputable def expo (b : Fin 2) : ℕ → List (Fin 2) → (ℕ →₀ ℕ)
  | _, [] => 0
  | i, l :: w => if l = b then expo b (i + 1) w else Finsupp.single i 1 + expo b i w

lemma expo_lt (b : Fin 2) : ∀ (w : List (Fin 2)) (i j : ℕ), j < i → expo b i w j = 0
  | [], _, _, _ => rfl
  | l :: w, i, j, h => by
    rw [expo]
    split_ifs
    · exact expo_lt b w (i + 1) j (by omega)
    · rw [Finsupp.add_apply, expo_lt b w i j h, Finsupp.single_eq_of_ne (by omega)]

lemma other {b l l' : Fin 2} (h : l ≠ b) (h' : l' ≠ b) : l = l' := by omega

/-- Words with the same number of letters `b` are determined by their exponent vectors. -/
lemma expo_inj (b : Fin 2) : ∀ (w w' : List (Fin 2)) (i : ℕ), w.count b = w'.count b →
    expo b i w = expo b i w' → w = w'
  | [], [], _, _, _ => rfl
  | [], l :: w', i, hc, h => by
    by_cases hl : l = b
    · subst hl; simp at hc
    · have := DFunLike.congr_fun h i
      simp [expo, hl] at this
      omega
  | l :: w, [], i, hc, h => by
    by_cases hl : l = b
    · subst hl; simp at hc
    · have := DFunLike.congr_fun h i
      simp [expo, hl] at this
  | l :: w, l' :: w', i, hc, h => by
    by_cases hl : l = b <;> by_cases hl' : l' = b
    · subst hl hl'
      simp only [expo, if_true] at h
      rw [expo_inj _ w w' (i + 1) (by simpa using hc) h]
    · have := DFunLike.congr_fun h i
      simp only [expo, if_pos hl, if_neg hl', Finsupp.add_apply, Finsupp.single_eq_same,
        expo_lt b w (i + 1) i (by omega)] at this
      omega
    · have := DFunLike.congr_fun h i
      simp only [expo, if_pos hl', if_neg hl, Finsupp.add_apply, Finsupp.single_eq_same,
        expo_lt b w' (i + 1) i (by omega)] at this
      omega
    · simp only [expo, if_neg hl, if_neg hl'] at h
      rw [expo_inj b w w' i (by simpa [List.count_cons, hl, hl'] using hc) (add_left_cancel h),
        other hl hl']

/-- The letter `b` becomes the nilpotent shift, the other letter a diagonal matrix. -/
noncomputable def mats (n : ℕ) (b : Fin 2) (t : ℕ → ℂ) (l : Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  if l = b then Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0
  else Matrix.diagonal fun i => t i

lemma entry (n : ℕ) (b : Fin 2) (t : ℕ → ℂ) : ∀ (w : List (Fin 2)) (i j : Fin n),
    (w.map (mats n b t)).prod i j =
      if (j : ℕ) = i + w.count b then MvPolynomial.eval t (MvPolynomial.monomial (expo b i w) 1) else 0
  | [], i, j => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.count_nil, add_zero, expo,
      MvPolynomial.monomial_zero', map_one, Fin.ext_iff, eq_comm]
  | l :: w, i, j => by
    rw [List.map_cons, List.prod_cons]
    by_cases hl : l = b
    · subst hl
      rw [Matrix.mul_apply, List.count_cons_self, expo, if_pos rfl]
      simp only [mats, if_true, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      by_cases hi : (i : ℕ) + 1 < n
      · rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
        · rw [if_pos rfl]
          have h1 := entry n l t w ⟨i + 1, hi⟩ j
          simp only [mats] at h1
          rw [h1]
          simp only [add_assoc, add_comm 1]
        · intro k _ hk
          rw [if_neg fun h => hk (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, if_neg (by omega)]
        intro k _
        rw [if_neg (by omega)]
    · have h1 : mats n b t l = Matrix.diagonal fun i : Fin n => t i := if_neg hl
      rw [h1, Matrix.diagonal_mul, entry n b t w i j, List.count_cons_of_ne (by exact hl), expo, if_neg hl]
      split_ifs
      · have h2 : MvPolynomial.monomial (Finsupp.single (i : ℕ) 1 + expo b i w) (1 : ℂ) =
            MvPolynomial.X (i : ℕ) * MvPolynomial.monomial (expo b i w) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        rw [h2, map_mul, MvPolynomial.eval_X]
      · rw [mul_zero]

/-- In an identity of `M_n(ℂ)` every word contains every letter at least `n` times. -/
lemma count_ge (n : ℕ) (p : NCPoly) (hp : IsIdentity n p) (w₀ : List (Fin 2)) (hw : w₀ ∈ p.support)
    (b : Fin 2) : n ≤ w₀.count b := by
  by_contra! hk
  have hpoly : (∑ w ∈ p.support with w.count b = w₀.count b,
      MvPolynomial.monomial (expo b 0 w) (p w)) = 0 := by
    refine MvPolynomial.funext fun t => ?_
    have h1 := congrFun (congrFun (hp (mats n b t)) ⟨0, by omega⟩) ⟨w₀.count b, hk⟩
    rw [eval, Finsupp.sum, Matrix.sum_apply, Matrix.zero_apply] at h1
    rw [map_zero, map_sum, Finset.sum_filter]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_apply, entry, smul_eq_mul]
    simp only [zero_add]
    by_cases h2 : w.count b = w₀.count b
    · rw [if_pos h2, if_pos h2.symm, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
    · rw [if_neg h2, if_neg (Ne.symm h2), mul_zero]
  have h2 := congrArg (MvPolynomial.coeff (expo b 0 w₀)) hpoly
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single w₀] at h2
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at h2
    exact Finsupp.mem_support_iff.1 hw h2
  · intro w hw' hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    exact fun h => hne (expo_inj b w w₀ 0 (Finset.mem_filter.1 hw').2 h)
  · intro h
    exact (h (Finset.mem_filter.2 ⟨hw, rfl⟩)).elim

lemma length_eq : ∀ w : List (Fin 2), w.length = w.count 0 + w.count 1
  | [] => rfl
  | l :: w => by
    have := length_eq w
    fin_cases l <;> simp [this] <;> omega

lemma deg_ge (n : ℕ) (d : ℕ) (hd : d ∈ degrees n) : 2 * n ≤ d := by
  obtain ⟨p, h0, hp, rfl⟩ := hd
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.2 h0
  have h1 := count_ge n p hp w hw 0
  have h2 := count_ge n p hp w hw 1
  have h3 := length_eq w
  have h4 : w.length ≤ deg p := Finset.le_sup (f := List.length) hw
  omega

/-- The commutator `x y - y x`. -/
noncomputable def comm : NCPoly := Finsupp.single [0, 1] 1 - Finsupp.single [1, 0] 1

/-- Hall's polynomial `[[x, y]², x]`, expanded. -/
noncomputable def hall : NCPoly :=
  Finsupp.single [1, 0, 1, 0, 0] 1 + Finsupp.single [0, 0, 1, 1, 0] 1 + Finsupp.single [0, 1, 0, 0, 1] 1
    - Finsupp.single [0, 1, 1, 0, 0] 1 - Finsupp.single [1, 0, 0, 1, 0] 1 - Finsupp.single [0, 0, 1, 0, 1] 1

lemma eval_add {n : ℕ} (M : Fin 2 → Matrix (Fin n) (Fin n) ℂ) (p q : NCPoly) :
    eval M (p + q) = eval M p + eval M q :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma eval_sub {n : ℕ} (M : Fin 2 → Matrix (Fin n) (Fin n) ℂ) (p q : NCPoly) :
    eval M (p - q) = eval M p - eval M q :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

lemma eval_single {n : ℕ} (M : Fin 2 → Matrix (Fin n) (Fin n) ℂ) (w : List (Fin 2)) :
    eval M (Finsupp.single w 1) = (w.map M).prod := by
  have h := Finsupp.sum_single_index (a := w) (b := (1 : ℂ))
    (h := fun w c => c • (w.map M).prod) (zero_smul ℂ _)
  exact h.trans (one_smul ℂ _)

lemma deg_eq {p : NCPoly} {d : ℕ} {w : List (Fin 2)} (hw : w ∈ p.support) (hd : w.length = d)
    (h : ∀ v, d < v.length → p v = 0) : deg p = d := by
  refine le_antisymm (Finset.sup_le fun v hv => ?_) (hd ▸ Finset.le_sup (f := List.length) hw)
  by_contra! hlt
  exact Finsupp.mem_support_iff.1 hv (h v hlt)

lemma two_mem : 2 ∈ degrees 1 := by
  have h1 : comm [0, 1] = 1 := by simp [comm, Finsupp.single_apply]
  have h2 : [0, 1] ∈ comm.support := by rw [Finsupp.mem_support_iff, h1]; exact one_ne_zero
  refine ⟨comm, fun h => by rw [h] at h1; simp at h1, fun M => ?_, deg_eq h2 rfl fun v hv => ?_⟩
  · rw [comm, eval_sub, eval_single, eval_single]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  · have n1 : ([0, 1] : List (Fin 2)) ≠ v := by rintro rfl; simp at hv
    have n2 : ([1, 0] : List (Fin 2)) ≠ v := by rintro rfl; simp at hv
    simp [comm, Finsupp.single_apply, n1, n2]

lemma five_mem : 5 ∈ degrees 2 := by
  have h1 : hall [1, 0, 1, 0, 0] = 1 := by simp [hall, Finsupp.single_apply]
  have h2 : [1, 0, 1, 0, 0] ∈ hall.support := by rw [Finsupp.mem_support_iff, h1]; exact one_ne_zero
  refine ⟨hall, fun h => by rw [h] at h1; simp at h1, fun M => ?_, deg_eq h2 rfl fun v hv => ?_⟩
  · simp only [hall, eval_sub, eval_add, eval_single]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have n : ∀ u : List (Fin 2), u.length = 5 → u ≠ v := by rintro u hu rfl; omega
    simp [hall, Finsupp.single_apply, n]

/-- The words of length four with two letters of each kind. -/
def six : Finset (List (Fin 2)) :=
  {[0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 0]}

lemma mem_six : ∀ w : List (Fin 2), w.length ≤ 4 → 2 ≤ w.count 0 → 2 ≤ w.count 1 → w ∈ six := by
  intro w h h0 h1
  have h2 := length_eq w
  have h3 : w.length = 4 := by omega
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 h3
  clear h h2 h3
  revert a b c d
  decide

lemma no_four (p : NCPoly) (hp : IsIdentity 2 p) (hd : deg p ≤ 4) : p = 0 := by
  have hs : p.support ⊆ six := fun w hw => mem_six w
    ((Finset.le_sup (f := List.length) hw).trans hd) (count_ge 2 p hp w hw 0) (count_ge 2 p hp w hw 1)
  have he : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      p [0, 0, 1, 1] • (X * (X * (Y * Y))) + (p [0, 1, 0, 1] • (X * (Y * (X * Y)))
      + (p [0, 1, 1, 0] • (X * (Y * (Y * X))) + (p [1, 0, 0, 1] • (Y * (X * (X * Y)))
      + (p [1, 0, 1, 0] • (Y * (X * (Y * X))) + p [1, 1, 0, 0] • (Y * (Y * (X * X))))))) = 0 := by
    intro X Y
    have h := hp ![X, Y]
    rw [eval, Finsupp.sum_of_support_subset p hs (fun w c => c • (w.map ![X, Y]).prod)
      fun _ _ => zero_smul ℂ _, six] at h
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simpa using h
  have a1 := he !![0, 1; 0, 0] !![0, 0; 1, 0]
  have a2 := he !![1, 0; 0, 0] !![0, 1; 1, 0]
  have a3 := he !![0, 1; 1, 0] !![1, 0; 0, 0]
  have a4 := he !![1, 0; 0, 0] !![1, 1; 0, 0]
  have b1 := congrFun (congrFun a1 0) 0
  have b2 := congrFun (congrFun a1 1) 1
  have b3 := congrFun (congrFun a2 1) 1
  have b4 := congrFun (congrFun a3 1) 1
  have b5 := congrFun (congrFun a4 0) 1
  have b6 := congrFun (congrFun a4 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at b1 b2 b3 b4 b5 b6
  ext w
  by_contra hw
  have hw' := hs (Finsupp.mem_support_iff.2 hw)
  simp only [six, Finset.mem_insert, Finset.mem_singleton] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

end MO283193

open MO283193 in
theorem OMA.solution : type_of% @OMA.S_mo_283193_c2.main := by
  refine ⟨count_ge, deg_ge, ⟨two_mem, fun d hd => deg_ge 1 d hd⟩, ⟨five_mem, fun d hd => ?_⟩⟩
  obtain ⟨p, h0, hp, rfl⟩ := hd
  by_contra! hlt
  exact h0 (no_four p hp (by omega))
