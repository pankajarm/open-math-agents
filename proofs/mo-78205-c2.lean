import OMAStatements.S_mo_78205_c2
import Mathlib

/-!
Proof for mo-78205-c2.

Write `A j = 1 / a j ^ 2` and let `t i > 0` be the multiplier of the normal at the `i`-th point
`p i`, so `t i * u i j = (p i j - c j) * A j`. Since the points lie on the ellipsoid,
`2 * t i * gap i k = ∑ j, (p i j - p k j) ^ 2 * A j`. This is positive and symmetric in `i, k`, so
the gaps are positive and fix the ratios `t i / t k = gap k i / gap i k`. That gives the necessary
conditions, and also uniqueness: two solutions have proportional multipliers, hence proportional
`A` and `c * A`, and the equation of the ellipsoid makes the factor `1`.
Conversely the ratios define multipliers `τ`, consistent by the condition on triples; these give
`b j = -c j * A j` and `A j > 0`, the quadratic takes the same value at all the points, and a
rescaling makes it `1`.
-/

namespace OMA.P78205c2
open Finset OMA.S_mo_78205_c2

variable {n : ℕ}

theorem sum_pt (x f : Fin n → ℝ) (i k : Fin n) :
    ∑ j, f j * (axisPoint x i j - axisPoint x k j) = x i * f i - x k * f k := by
  simp only [mul_sub, sum_sub_distrib, axisPoint, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, if_true]
  ring

theorem pt_self (x : Fin n → ℝ) (i : Fin n) : axisPoint x i i = x i := by simp [axisPoint]

theorem pt_ne (x : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) : axisPoint x i j = 0 := by simp [axisPoint, h]

/-- The consequences of `Fits` used below, with multipliers `t`. -/
theorem fits_data {x : Fin n → ℝ} {u : Fin n → Fin n → ℝ} {a c : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (h : Fits x u (a, c)) : ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧
      (∀ i j, t i * u i j = (axisPoint x i j - c j) / a j ^ 2) ∧
      ∀ i k, i ≠ k → 0 < t i * gap x u i k ∧ t i * gap x u i k = t k * gap x u k i := by
  obtain ⟨ha, hf⟩ := h
  simp only at ha hf
  choose t ht htu using fun i => (hf i).2.2
  have ha2 : ∀ j, 0 < a j ^ 2 := fun j => pow_pos (ha j) 2
  have key : ∀ i k, 2 * (t i * gap x u i k) = ∑ j, (axisPoint x i j - axisPoint x k j) ^ 2 / a j ^ 2 := by
    intro i k
    have e1 : t i * gap x u i k = ∑ j, (t i * u i j) * (axisPoint x i j - axisPoint x k j) := by
      rw [sum_pt]; unfold gap; ring
    have e2 : ∑ j, ((axisPoint x i j - c j) ^ 2 / a j ^ 2 - (axisPoint x k j - c j) ^ 2 / a j ^ 2) = 0 := by
      have h1 : ∑ j, (axisPoint x i j - c j) ^ 2 / a j ^ 2 = 1 := (hf i).1
      have h2 : ∑ j, (axisPoint x k j - c j) ^ 2 / a j ^ 2 = 1 := (hf k).1
      rw [sum_sub_distrib, h1, h2, sub_self]
    rw [e1, mul_sum, ← sub_eq_zero, ← sum_sub_distrib, ← e2]
    refine sum_congr rfl fun j _ => ?_
    rw [htu]; ring
  refine ⟨t, ht, htu, fun i k hik => ?_⟩
  have hsym : 2 * (t i * gap x u i k) = 2 * (t k * gap x u k i) := by
    rw [key, key]
    exact sum_congr rfl fun j _ => by ring
  have hpos : 0 < 2 * (t i * gap x u i k) := by
    rw [key]
    refine sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (ha2 j).le) ⟨i, mem_univ _, ?_⟩
    rw [pt_self, pt_ne x hik, sub_zero]
    exact div_pos (pow_pos (hx i) 2) (ha2 i)
  exact ⟨by linarith, by linarith⟩

theorem compatible_of_fits {x : Fin n → ℝ} {u : Fin n → Fin n → ℝ} {a c : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (h : Fits x u (a, c)) : Compatible x u := by
  obtain ⟨t, ht, htu, hm⟩ := fits_data hx h
  have ha2 : ∀ j, 0 < a j ^ 2 := fun j => pow_pos (h.1 j) 2
  refine ⟨fun i k hik => ?_, fun i k hik => ?_, fun i j k hij hkj => ?_, fun i j k => ?_⟩
  · exact (pos_iff_pos_of_mul_pos (hm i k hik).1).1 (ht i)
  · obtain ⟨hp, hs⟩ := hm i k hik
    have h1 : t k * u k i < t i * u i i := by
      rw [htu, htu, pt_self, pt_ne x hik]
      exact div_lt_div_of_pos_right (by linarith [hx i]) (ha2 i)
    have h2 := mul_lt_mul_of_pos_left h1 hp
    have h3 : (t i * t k) * (gap x u i k * u k i) < (t i * t k) * (gap x u k i * u i i) := by
      calc _ = t i * gap x u i k * (t k * u k i) := by ring
        _ < _ := h2
        _ = _ := by rw [hs]; ring
    exact lt_of_mul_lt_mul_left h3 (mul_pos (ht i) (ht k)).le
  · by_cases hik : i = k
    · subst hik; rfl
    obtain ⟨hp, hs⟩ := hm i k hik
    have h1 : t i * u i j = t k * u k j := by
      rw [htu, htu, pt_ne x hij.symm, pt_ne x hkj.symm]
    refine mul_left_cancel₀ (mul_pos (ht i) (ht k)).ne' ?_
    linear_combination (t k * gap x u k i) * h1 - (t k * u k j) * hs
  · by_cases hij : i = j
    · subst hij; ring
    by_cases hjk : j = k
    · subst hjk; ring
    by_cases hik : i = k
    · subst hik; ring
    have h1 := (hm i j hij).2
    have h2 := (hm j k hjk).2
    have h3 := (hm i k hik).2
    refine mul_left_cancel₀ (mul_pos (mul_pos (ht i) (ht j)) (ht k)).ne' ?_
    calc _ = (t i * gap x u i j) * (t j * gap x u j k) * (t k * gap x u k i) := by ring
      _ = _ := by rw [h1, h2, ← h3]; ring

theorem fits_unique [Nontrivial (Fin n)] {x : Fin n → ℝ} {u : Fin n → Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {E E' : (Fin n → ℝ) × (Fin n → ℝ)} (h : Fits x u E) (h' : Fits x u E') : E = E' := by
  obtain ⟨a, c⟩ := E
  obtain ⟨a', c'⟩ := E'
  obtain ⟨t, ht, htu, hm⟩ := fits_data hx h
  obtain ⟨t', ht', htu', hm'⟩ := fits_data hx h'
  have ha : ∀ j, 0 < a j := h.1
  have ha' : ∀ j, 0 < a' j := h'.1
  obtain ⟨o⟩ : Nonempty (Fin n) := inferInstance
  set l := t' o / t o with hl
  have hlpos : 0 < l := div_pos (ht' o) (ht o)
  have hprop : ∀ i, t' i = l * t i := by
    intro i
    by_cases hio : i = o
    · subst hio; rw [hl, div_mul_cancel₀ _ (ht i).ne']
    obtain ⟨hp, hs⟩ := hm i o hio
    obtain ⟨hp', hs'⟩ := hm' i o hio
    have m1 : 0 < gap x u i o := (pos_iff_pos_of_mul_pos hp).1 (ht i)
    have m2 : 0 < gap x u o i := (pos_iff_pos_of_mul_pos (hs ▸ hp)).1 (ht o)
    have : t' i * t o = t' o * t i := by
      refine mul_right_cancel₀ (mul_pos m1 m2).ne' ?_
      linear_combination (t o * gap x u o i) * hs' - (t' o * gap x u o i) * hs
    rw [hl, div_mul_eq_mul_div, eq_div_iff (ht o).ne', this]
  have hA : ∀ j, 1 / a' j ^ 2 = l * (1 / a j ^ 2) ∧ c' j / a' j ^ 2 = l * (c j / a j ^ 2) := by
    intro j
    obtain ⟨k, hk⟩ := exists_ne j
    have e1 := htu j j
    have e2 := htu k j
    have e1' := htu' j j
    have e2' := htu' k j
    rw [pt_self] at e1 e1'
    rw [pt_ne x hk.symm] at e2 e2'
    rw [hprop] at e1' e2'
    have e3 : c' j / a' j ^ 2 = l * (c j / a j ^ 2) := by linear_combination e2' - l * e2
    refine ⟨?_, e3⟩
    refine mul_left_cancel₀ (hx j).ne' ?_
    linear_combination -e1' + l * e1 + e3
  have hc : c' = c := by
    funext j
    obtain ⟨h1, h2⟩ := hA j
    have hne : l * (1 / a j ^ 2) ≠ 0 := by
      have := ha j
      positivity
    refine mul_right_cancel₀ hne ?_
    rw [← h1]
    linear_combination h2 - c j * h1
  have hl1 : l = 1 := by
    have h1 : ∑ j, (axisPoint x o j - c j) ^ 2 / a j ^ 2 = 1 := (h.2 o).1
    have h2 : ∑ j, (axisPoint x o j - c' j) ^ 2 / a' j ^ 2 = 1 := (h'.2 o).1
    have h3 : ∑ j, (axisPoint x o j - c' j) ^ 2 / a' j ^ 2 =
        l * ∑ j, (axisPoint x o j - c j) ^ 2 / a j ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hc]
      linear_combination (axisPoint x o j - c j) ^ 2 * (hA j).1
    rw [h1, h2] at h3
    linarith
  have haa : a = a' := by
    funext j
    have h1 := (hA j).1
    rw [hl1, one_mul, one_div, one_div, inv_inj] at h1
    exact ((pow_left_inj₀ (ha' j).le (ha j).le two_ne_zero).1 h1).symm
  rw [haa, hc]

theorem fits_of_compatible [Nontrivial (Fin n)] {x : Fin n → ℝ} {u : Fin n → Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hu : ∀ i, ∑ j, u i j ^ 2 = 1) (h : Compatible x u) : ∃ E, Fits x u E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨o⟩ : Nonempty (Fin n) := inferInstance
  -- the multipliers
  obtain ⟨τ, hτ, hτm⟩ : ∃ τ : Fin n → ℝ, (∀ i, 0 < τ i) ∧
      ∀ i k, τ i * gap x u i k = τ k * gap x u k i := by
    refine ⟨fun i => if i = o then 1 else gap x u o i / gap x u i o, fun i => ?_, fun i k => ?_⟩
    · by_cases hi : i = o
      · simp [hi]
      · simp only [hi, if_false]
        exact div_pos (h1 _ _ (Ne.symm hi)) (h1 _ _ hi)
    · by_cases hi : i = o
      · by_cases hk : k = o
        · subst hi; subst hk; rfl
        · subst hi
          have := (h1 _ _ hk).ne'
          simp only [hk, if_true, if_false]
          field_simp
      · by_cases hk : k = o
        · subst hk
          have := (h1 _ _ hi).ne'
          simp only [hi, if_true, if_false]
          field_simp
        · have e1 := (h1 _ _ hi).ne'
          have e2 := (h1 _ _ hk).ne'
          simp only [hi, hk, if_false]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff e1 e2]
          linear_combination -(h4 i o k)
  choose κ hκ using fun j : Fin n => exists_ne j
  set b : Fin n → ℝ := fun j => τ (κ j) * u (κ j) j with hb
  have hbk : ∀ i j, i ≠ j → τ i * u i j = b j := by
    intro i j hij
    by_cases hik : i = κ j
    · rw [hik]
    have e := h3 i j (κ j) hij (hκ j)
    have e' := hτm i (κ j)
    refine mul_right_cancel₀ (h1 i (κ j) hik).ne' ?_
    rw [hb]
    linear_combination u i j * e' + τ (κ j) * e
  set A : Fin n → ℝ := fun j => (τ j * u j j - b j) / x j with hAdef
  have hA : ∀ j, 0 < A j := by
    intro j
    refine div_pos ?_ (hx j)
    have e := h2 j (κ j) (hκ j).symm
    have e' := hτm j (κ j)
    have hp : 0 < gap x u j (κ j) := h1 _ _ (hκ j).symm
    have : 0 < (τ j * u j j - b j) * gap x u j (κ j) := by
      have := mul_pos (hτ (κ j)) (sub_pos.2 e)
      calc 0 < _ := this
        _ = _ := by rw [hb]; linear_combination -(u j j) * e'
    exact (pos_iff_pos_of_mul_pos this).2 hp
  have hG : ∀ i j, axisPoint x i j * A j + b j = τ i * u i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have := (hx i).ne'
      rw [pt_self, hAdef]
      field_simp
      ring
    · rw [pt_ne x (Ne.symm hij), zero_mul, zero_add, hbk i j hij]
  set r : Fin n → ℝ := fun i => ∑ j, (τ i * u i j) ^ 2 / A j with hr
  have hrr : ∀ i k, r i = r k := by
    intro i k
    rw [← sub_eq_zero, hr]
    simp only
    rw [← sum_sub_distrib]
    have e : ∀ j, (τ i * u i j) ^ 2 / A j - (τ k * u k j) ^ 2 / A j =
        (τ i * u i j + τ k * u k j) * (axisPoint x i j - axisPoint x k j) := by
      intro j
      have := (hA j).ne'
      rw [← hG i j, ← hG k j]
      field_simp
      ring
    rw [sum_congr rfl fun j _ => e j, sum_pt]
    have := hτm i k
    unfold gap at this
    linear_combination this
  have hrpos : ∀ i, 0 < r i := by
    intro i
    have hnn : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ (τ i * u i j) ^ 2 / A j :=
      fun j _ => div_nonneg (sq_nonneg _) (hA j).le
    refine lt_of_le_of_ne (sum_nonneg hnn) fun h0 => ?_
    have hz := (sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
    have : ∑ j, u i j ^ 2 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have := hz j hj
      rw [div_eq_zero_iff, or_iff_left (hA j).ne', sq_eq_zero_iff, mul_eq_zero,
        or_iff_right (hτ i).ne'] at this
      rw [this]; ring
    rw [hu i] at this
    exact one_ne_zero this
  have ha2 : ∀ j, Real.sqrt (r o / A j) ^ 2 = r o / A j :=
    fun j => Real.sq_sqrt (div_pos (hrpos o) (hA j)).le
  refine ⟨(fun j => Real.sqrt (r o / A j), fun j => -b j / A j), fun j => ?_, fun i => ⟨?_, hu i,
    τ i / r o, div_pos (hτ i) (hrpos o), fun j => ?_⟩⟩
  · exact Real.sqrt_pos.2 (div_pos (hrpos o) (hA j))
  · unfold OnEllipsoid
    simp only [ha2]
    have e : ∀ j, (axisPoint x i j - -b j / A j) ^ 2 / (r o / A j) = (τ i * u i j) ^ 2 / A j / r o := by
      intro j
      have := (hA j).ne'
      have := (hrpos o).ne'
      rw [← hG i j]
      field_simp
      ring
    rw [sum_congr rfl fun j _ => e j, ← sum_div]
    exact (div_eq_one_iff_eq (hrpos o).ne').2 (hrr i o)
  · simp only [ha2]
    have := (hA j).ne'
    have := (hrpos o).ne'
    rw [div_mul_eq_mul_div, ← hG i j]
    field_simp
    ring

theorem plane_compatible {x y : ℝ} {u v : Fin 2 → ℝ} :
    Compatible ![x, y] ![u, v] ↔
      0 < x * u 0 - y * u 1 ∧ 0 < y * v 1 - x * v 0 ∧
      (x * u 0 - y * u 1) * v 0 < (y * v 1 - x * v 0) * u 0 ∧
      (y * v 1 - x * v 0) * u 1 < (x * u 0 - y * u 1) * v 1 := by
  constructor
  · rintro ⟨h1, h2, -, -⟩
    have a1 := h1 0 1 (by decide)
    have a2 := h1 1 0 (by decide)
    have a3 := h2 0 1 (by decide)
    have a4 := h2 1 0 (by decide)
    simp only [gap, Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨fun i k hik => ?_, fun i k hik => ?_, fun i j k hij hkj => ?_, fun i j k => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp_all [gap]
    · fin_cases i <;> fin_cases k <;> simp_all [gap]
    · have : i = k := by omega
      rw [this]
    · have : i = j ∨ j = k ∨ i = k := by omega
      rcases this with rfl | rfl | rfl <;> ring

theorem pair_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ i, 0 < (![x, y] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> simpa

theorem pair_unit {u v : Fin 2 → ℝ} (hu : ∑ j, u j ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    ∀ i, ∑ j, (![u, v] : Fin 2 → Fin 2 → ℝ) i j ^ 2 = 1 := by
  intro i
  fin_cases i
  · exact hu
  · exact hv

theorem counterexample : ∃ x y : ℝ, ∃ u v : Fin 2 → ℝ, 0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧
    ∑ j, v j ^ 2 = 1 ∧ Nice u v ∧ ¬ ∃ E, Fits ![x, y] ![u, v] E := by
  refine ⟨1, 1, ![3 / 5, 4 / 5], ![0, 1], one_pos, one_pos, ?_, ?_, ⟨fun _ => ?_, ?_, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · refine ⟨5 / 8, 5 / 8, by norm_num, by norm_num, ?_⟩
    funext j
    fin_cases j <;> (simp; try norm_num)
  · intro h; norm_num at h
  · intro h; norm_num at h
  · rintro ⟨⟨a, c⟩, hE⟩
    have h := (plane_compatible.1 (compatible_of_fits (pair_pos one_pos one_pos) hE)).1
    norm_num at h

end OMA.P78205c2

theorem OMA.solution : type_of% @OMA.S_mo_78205_c2.main := by
  refine ⟨OMA.P78205c2.counterexample, ?_, ?_, ?_⟩
  · intro x y u v hx hy hu hv
    rw [← OMA.P78205c2.plane_compatible]
    have hp := OMA.P78205c2.pair_pos hx hy
    constructor
    · rintro ⟨⟨a, c⟩, hE, -⟩
      exact OMA.P78205c2.compatible_of_fits hp hE
    · intro h
      obtain ⟨E, hE⟩ := OMA.P78205c2.fits_of_compatible hp (OMA.P78205c2.pair_unit hu hv) h
      exact ⟨E, hE, fun E' hE' => OMA.P78205c2.fits_unique hp hE' hE⟩
  · intro n hn x u hx hu
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact ⟨fun ⟨⟨a, c⟩, hE⟩ => OMA.P78205c2.compatible_of_fits hx hE,
      OMA.P78205c2.fits_of_compatible hx hu⟩
  · intro n hn x u hx E E' hE hE'
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact OMA.P78205c2.fits_unique hx hE hE'
