import OMAStatements.S_mo_83841
import Mathlib
-- Credit: @pankajarm

namespace OMA.X172W2B
open OMA.S_mo_83841

theorem cv_ext {x y : W} (h : ∀ n, coeffVec x n = coeffVec y n) : x = y := by
  funext i
  apply HahnSeries.ext
  funext n
  exact congrFun (h n) i

theorem cv_add (x y : W) (n : ℤ) : coeffVec (x + y) n = coeffVec x n + coeffVec y n := by
  funext i; simp [coeffVec, HahnSeries.coeff_add]

theorem cv_sub (x y : W) (n : ℤ) : coeffVec (x - y) n = coeffVec x n - coeffVec y n := by
  funext i; simp [coeffVec, HahnSeries.coeff_sub]

theorem cv_shift (k : ℤ) (x : W) (n : ℤ) : coeffVec (shift k x) n = coeffVec x (n - k) := by
  funext i
  simp only [coeffVec, shift]
  rw [HahnSeries.coeff_single_mul, one_mul]

theorem coeff_C_mul (c : ℂ) (y : K) (n : ℤ) : (HahnSeries.C c * y).coeff n = c * y.coeff n := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

theorem cv_act (A : Mat) (x : W) (n : ℤ) : coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  funext i
  simp only [coeffVec, act, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    HahnSeries.coeff_add, coeff_C_mul]

theorem cv_mono (k : ℤ) (u : V) (n : ℤ) : coeffVec (monomial k u) n = if n = k then u else 0 := by
  funext i
  simp only [coeffVec, monomial, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem cv_loop (B : Mat) (x : W) (n : ℤ) :
    coeffVec (loop B x) n = coeffVec x n + B.mulVec (coeffVec x (n + 1)) := by
  rw [loop, cv_add, cv_shift, cv_act]
  congr 3

theorem sq_zero_of_nil (A : Mat) (hA : IsNilpotent A) : A * A = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ 2 := by
    have := h.eq_zero
    simpa [sub_eq_zero] using this
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2] at h3
  simpa [pow_two] using h3

theorem AA (A : Mat) (h : A * A = 0) (v : V) : A.mulVec (A.mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

theorem graph_iff (A : Mat) (h : A * A = 0) (x : W) : x ∈ graphLattice A ↔
    (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧ coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
  constructor
  · rintro ⟨u, w, hw, rfl⟩
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [cv_add, cv_add, cv_mono, cv_mono, hw n (by omega)]
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · rw [cv_add, cv_add, cv_mono, cv_mono, cv_add, cv_add, cv_mono, cv_mono,
        hw _ (by norm_num), hw _ (by norm_num)]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨coeffVec x (-1), x - monomial (-1) (coeffVec x (-1)) -
      monomial (-2) (A.mulVec (coeffVec x (-1))), ?_, by abel⟩
    intro n hn
    rw [cv_sub, cv_sub, cv_mono, cv_mono]
    rcases lt_trichotomy n (-2) with h3 | h3 | h3
    · rw [h1 n h3, if_neg (by omega), if_neg (by omega)]; simp
    · subst h3; rw [h2]; simp
    · have : n = -1 := by omega
      subst this; simp

theorem loop_inv (B : Mat) (h : B * B = 0) (x : W) : loop (-B) (loop B x) = x := by
  apply cv_ext
  intro n
  rw [cv_loop, cv_loop, cv_loop, Matrix.neg_mulVec, Matrix.mulVec_add, AA B h]
  abel

theorem ambient_aux (A : Mat) (h : A * A = 0) (x : W) (k : ℕ) (n : ℤ) :
    A.mulVec (coeffVec (ambientPower A x k) n) = A.mulVec (coeffVec x (n - k)) := by
  induction k generalizing n with
  | zero => simp [ambientPower]
  | succ k ih =>
    simp only [ambientPower]
    rw [cv_add, cv_shift, cv_act, Matrix.mulVec_add, AA A h, add_zero, ih]
    congr 2; push_cast; ring

theorem ambient_eq (A : Mat) (h : A * A = 0) (k : ℕ) (x : W) :
    ambientTerm A k x = shift (-1) (act A x) := by
  apply cv_ext
  intro n
  rw [ambientTerm, cv_shift, cv_act, ambient_aux A h, cv_shift, cv_act]
  congr 2; ring

theorem nil_part (A : Mat) (hA : IsNilpotent A) :
      graphLattice A = loop A '' baseLattice ∧
      (∀ x, loop A x =
        ((1 : Matrix (Fin 2) (Fin 2) K) +
          (HahnSeries.single (-1) 1 : K) • (A.map (HahnSeries.C : ℂ →+* K))).mulVec x) ∧
      (∀ x, loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x) ∧
      (∀ x, x ∈ graphLattice A ↔
        (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
          coeffVec x (-2) = A.mulVec (coeffVec x (-1))) ∧
      (∀ x ∈ graphLattice A,
        shift 1 x ∈ graphLattice A ∧
          coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1))) ∧
      (∀ u, graphTerm A 0 u = monomial (-2) (A.mulVec u) ∧
        ∀ k : ℕ, graphTerm A (k + 1) u = 0) ∧
      (∀ k x, ambientTerm A k x = shift (-1) (act A x)) ∧
      (∀ (u : V) (i : Fin 2), A.mulVec u i ≠ 0 →
        ¬ Summable (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1))) := by
  have h := sq_zero_of_nil A hA
  have hn : (-A) * (-A) = 0 := by rw [neg_mul_neg, h]
  have inv1 : ∀ x, loop (-A) (loop A x) = x := loop_inv A h
  have inv2 : ∀ x, loop A (loop (-A) x) = x := by
    intro x; have := loop_inv (-A) hn x; rwa [neg_neg] at this
  refine ⟨?_, ?_, fun x => ⟨inv1 x, inv2 x⟩, graph_iff A h, ?_, ?_, ambient_eq A h, ?_⟩
  · ext x
    constructor
    · intro hx
      rw [graph_iff A h] at hx
      refine ⟨loop (-A) x, ?_, inv2 x⟩
      intro n hn'
      rw [cv_loop]
      rcases lt_trichotomy n (-2) with h3 | h3 | h3
      · rw [hx.1 n h3]
        rcases lt_or_eq_of_le (show n + 1 ≤ -2 by omega) with h4 | h4
        · rw [hx.1 _ h4]; simp
        · rw [h4, hx.2, Matrix.neg_mulVec, AA A h]; simp
      · subst h3
        rw [show (-2 : ℤ) + 1 = -1 by norm_num, hx.2, Matrix.neg_mulVec]; simp
      · omega
    · rintro ⟨y, hy, rfl⟩
      rw [graph_iff A h]
      refine ⟨fun n hn' => ?_, ?_⟩
      · rw [cv_loop, hy n (by omega), hy (n + 1) (by omega)]; simp
      · rw [cv_loop, cv_loop, show (-2 : ℤ) + 1 = -1 by norm_num, hy (-2) (by norm_num),
          Matrix.mulVec_add, AA A h]
        simp
  · intro x
    funext i
    simp [loop, shift, act, Matrix.add_mulVec, Matrix.smul_mulVec]
    fin_cases i <;> rfl
  · intro x hx
    have hx' := (graph_iff A h x).1 hx
    have e : coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1)) := by
      rw [cv_shift, ← hx'.2]; norm_num
    refine ⟨?_, e⟩
    rw [graph_iff A h]
    refine ⟨fun n hn' => ?_, ?_⟩
    · rw [cv_shift]; exact hx'.1 _ (by omega)
    · rw [e, AA A h, cv_shift]; exact hx'.1 _ (by norm_num)
  · intro u
    refine ⟨?_, fun k => ?_⟩
    · simp [graphTerm]
    · unfold graphTerm
      rw [pow_succ', ← mul_assoc, h, zero_mul, Matrix.zero_mulVec]
      funext i
      simp [monomial]
  · intro u i hu hs
    have e : (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1)) =
        fun _ => A.mulVec u i := by
      funext k
      rw [ambient_eq A h]
      have := congrFun (cv_shift (-1) (act A (monomial 0 u)) (-1)) i
      simp only [coeffVec] at this
      rw [this]
      have := congrFun (cv_act A (monomial 0 u) (-1 - -1)) i
      simp only [coeffVec] at this
      rw [this, cv_mono]
      simp
    rw [e, summable_const_iff] at hs
    exact hu hs

theorem lat_part :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) ∧
    baseLattice = Set.range
      (fun y : Fin 2 → PowerSeries ℂ => shift (-1) (fun i => (y i : K))) ∧
    (∀ x ∈ baseLattice, ∀ u : V,
      x - monomial (-1) u ∈ standardLattice ↔ coeffVec x (-1) = u) ∧
    (∀ u : V, monomial (-1) u ∈ baseLattice ∧ coeffVec (monomial (-1) u) (-1) = u) ∧
    (∀ x ∈ baseLattice, shift 1 x ∈ standardLattice) ∧
    (∀ u, quotientT u = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨fun i => PowerSeries.mk (fun k => (x i).coeff k), ?_⟩
      funext i
      apply HahnSeries.ext
      funext n
      rw [PowerSeries.coeff_coe]
      split_ifs with hn
      · exact (congrFun (hx n hn) i).symm
      · rw [PowerSeries.coeff_mk]; congr 1; omega
    · rintro ⟨y, rfl⟩ n hn
      funext i
      simp only [coeffVec]
      rw [PowerSeries.coeff_coe, if_pos hn]; rfl
  · ext x
    constructor
    · intro hx
      refine ⟨fun i => PowerSeries.mk (fun k => (x i).coeff ((k : ℤ) - 1)), ?_⟩
      apply cv_ext
      intro n
      rw [cv_shift]
      funext i
      simp only [coeffVec]
      rw [PowerSeries.coeff_coe]
      split_ifs with hn
      · exact (congrFun (hx n (by omega)) i).symm
      · rw [PowerSeries.coeff_mk]; congr 1; omega
    · rintro ⟨y, rfl⟩ n hn
      rw [cv_shift]
      funext i
      simp only [coeffVec]
      rw [PowerSeries.coeff_coe, if_pos (by omega)]; rfl
  · intro x hx u
    constructor
    · intro h
      have := h (-1) (by norm_num)
      rw [cv_sub, cv_mono, if_pos rfl, sub_eq_zero] at this
      exact this
    · intro h n hn
      rw [cv_sub, cv_mono]
      rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h3 | h3
      · rw [hx n h3, if_neg (by omega)]; simp
      · subst h3; rw [if_pos rfl, h]; simp
  · intro u
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [cv_mono, if_neg (by omega)]
    · rw [cv_mono, if_pos rfl]
  · intro x hx n hn
    rw [cv_shift]; exact hx _ (by omega)
  · intro u
    unfold quotientT
    rw [cv_shift, cv_mono, if_neg (by norm_num)]

end OMA.X172W2B

open OMA.X172W2B in
theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lat_part
  exact ⟨h1, h2, h3, h4, h5, h6, fun A hA => nil_part A hA⟩
