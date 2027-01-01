import OMAStatements.S_mo_224007_c2
import Mathlib

namespace Zeros224007

open OMA.S_mo_224007_c2 Filter

lemma abs_lt_of_mem {n : ℕ} {Q : QuadraticForm ℤ (Fin n → ℤ)} {T : ℝ} {x : Fin n → ℤ}
    (hx : x ∈ zeros Q T) (i : Fin n) : |(x i : ℝ)| < T := by
  refine lt_of_le_of_lt ?_ hx.1
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The integers of absolute value at most `T`. -/
noncomputable def box (T : ℝ) : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋

lemma mem_box {T : ℝ} {z : ℤ} (h : |(z : ℝ)| < T) : z ∈ box T := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h2.le⟩
  have : -z ≤ ⌊T⌋ := Int.le_floor.2 (by push_cast; linarith)
  omega

lemma card_box {T : ℝ} (hT : 1 ≤ T) : ((box T).card : ℝ) ≤ 3 * T := by
  have h0 : (1 : ℤ) ≤ ⌊T⌋ := Int.le_floor.2 (by simpa using hT)
  have h1 : ((box T).card : ℤ) = 2 * ⌊T⌋ + 1 := by
    rw [box, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have h2 : ((box T).card : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by exact_mod_cast h1
  have := Int.floor_le T
  linarith

lemma finite_zeros {n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ)) (T : ℝ) : (zeros Q T).Finite := by
  classical
  refine (Fintype.piFinset fun _ : Fin n => box T).finite_toSet.subset fun x hx => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun i => mem_box (abs_lt_of_mem hx i)

lemma lower {n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ)) (m : ℕ) (hm : 1 ≤ m) (x₀ x : Fin n → ℤ)
    (hx : x ≠ 0) (hc : InClass m x₀ x) (hQ : Q x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, c * T ≤ ((zerosInClass Q T m x₀).ncard : ℝ) := by
  classical
  set N : ℝ := Real.sqrt (∑ i, (x i : ℝ) ^ 2) with hN
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    apply Real.sqrt_pos.2
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    have : (x i : ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN : 0 < 4 * m * N := by positivity
  refine ⟨1 / (4 * m * N), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * m * N)] with T hT
  set r : ℕ := ⌊T / (2 * m * N)⌋₊ with hr
  have hT0 : 0 < T := lt_of_lt_of_le hmN hT
  have hrle : (r : ℝ) ≤ T / (2 * m * N) := Nat.floor_le (by positivity)
  have hrgt : T / (2 * m * N) < r + 1 := Nat.lt_floor_add_one _
  have hinj : Function.Injective fun k : ℕ => (1 + (m : ℤ) * k) • x := by
    intro k l hkl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h := congrFun hkl i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have h2 := mul_right_cancel₀ hi h
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h3 : (m : ℤ) * k = m * l := by linarith
    exact_mod_cast mul_left_cancel₀ hm0 h3
  have hsub : (((Finset.range r).image fun k : ℕ => (1 + (m : ℤ) * k) • x : Finset (Fin n → ℤ)) :
      Set (Fin n → ℤ)) ⊆ zerosInClass Q T m x₀ := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have hk' : (k : ℝ) + 1 ≤ r := by exact_mod_cast Finset.mem_range.1 hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hfac : (0 : ℝ) ≤ 1 + m * k := by positivity
      have e : ∑ i, ((((1 + (m : ℤ) * k) • x) i : ℤ) : ℝ) ^ 2
          = (1 + (m : ℝ) * k) ^ 2 * ∑ i, (x i : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac, ← hN]
      have h1 : 1 + (m : ℝ) * k ≤ m * r := by nlinarith
      calc (1 + (m : ℝ) * k) * N ≤ m * r * N := by gcongr
        _ ≤ m * (T / (2 * m * N)) * N := by gcongr
        _ = T / 2 := by field_simp
        _ < T := by linarith
    · rw [QuadraticMap.map_smul, hQ, smul_zero]
    · intro i
      have : ((1 + (m : ℤ) * k) • x) i - x₀ i = (x i - x₀ i) + m * (k * x i) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact dvd_add (hc i) (dvd_mul_right _ _)
  have hcard := Set.ncard_le_ncard hsub ((finite_zeros Q T).subset fun y hy => hy.1)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  have hcard' : (r : ℝ) ≤ ((zerosInClass Q T m x₀).ncard : ℝ) := by exact_mod_cast hcard
  have e1 : T / (2 * m * N) = 2 * (1 / (4 * m * N) * T) := by field_simp; ring
  have e2 : 1 ≤ 1 / (4 * m * N) * T := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hmN]; linarith
  linarith

lemma form_eq (Q : QuadraticForm ℤ (Fin 2 → ℤ)) (x : Fin 2 → ℤ) :
    Q x = Q (Pi.single 0 1) * x 0 ^ 2 +
      QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1) * (x 0 * x 1) +
      Q (Pi.single 1 1) * x 1 ^ 2 := by
  have hx : x = x 0 • (Pi.single 0 1 : Fin 2 → ℤ) + x 1 • (Pi.single 1 1 : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

lemma det_eq (Q : QuadraticForm ℤ (Fin 2 → ℤ)) :
    (gram Q).det = 4 * Q (Pi.single 0 1) * Q (Pi.single 1 1)
      - QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [gram, Matrix.of_apply, QuadraticMap.polar_self]
  rw [QuadraticMap.polar_comm Q (Pi.single 1 1) (Pi.single 0 1)]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

/-- The zeros of a split binary form lie on two lines, each parametrised by a coordinate. -/
lemma two_lines (Q : QuadraticForm ℤ (Fin 2 → ℤ)) (hd : (gram Q).det ≠ 0)
    (hz : ∃ x, x ≠ 0 ∧ Q x = 0) :
    ∃ (L : Fin 2 → Set (Fin 2 → ℤ)) (j : Fin 2 → Fin 2),
      (∀ x, Q x = 0 → ∃ k, x ∈ L k) ∧ ∀ k, Set.InjOn (fun x : Fin 2 → ℤ => x (j k)) (L k) := by
  obtain ⟨v, hv, hQv⟩ := hz
  rw [det_eq] at hd
  set a := Q (Pi.single 0 1)
  set b := QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1)
  set c := Q (Pi.single 1 1)
  have hf : ∀ x, Q x = a * x 0 ^ 2 + b * (x 0 * x 1) + c * x 1 ^ 2 := form_eq Q
  by_cases hc : c = 0
  · have hb : b ≠ 0 := by rintro h; apply hd; rw [h, hc]; ring
    refine ⟨![{x | x 0 = 0}, {x | a * x 0 + b * x 1 = 0}], ![1, 0], ?_, ?_⟩
    · intro x hx
      rw [hf, hc] at hx
      have : x 0 * (a * x 0 + b * x 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · intro k x hx y hy hxy
      fin_cases k
      · simp at hx hy hxy
        ext i; fin_cases i
        · simp [hx, hy]
        · simpa using hxy
      · simp at hx hy hxy
        have : b * x 1 = b * y 1 := by rw [hxy] at hx; linarith
        ext i; fin_cases i
        · simpa using hxy
        · simpa using mul_left_cancel₀ hb this
  · have hp : v 0 ≠ 0 := by
      intro h
      rw [hf, h] at hQv
      have h1 : c * v 1 ^ 2 = 0 := by linarith
      have h2 : v 1 = 0 := by simpa [hc] using h1
      exact hv (by ext i; fin_cases i <;> simp [h, h2])
    have hne : 2 * c * v 0 ≠ 0 := by simp [hc, hp]
    refine ⟨![{x | v 0 * (2 * c * x 1 + b * x 0) - (2 * c * v 1 + b * v 0) * x 0 = 0},
      {x | v 0 * (2 * c * x 1 + b * x 0) + (2 * c * v 1 + b * v 0) * x 0 = 0}], ![0, 0], ?_, ?_⟩
    · intro x hx
      rw [hf] at hx hQv
      have : (v 0 * (2 * c * x 1 + b * x 0) - (2 * c * v 1 + b * v 0) * x 0) *
          (v 0 * (2 * c * x 1 + b * x 0) + (2 * c * v 1 + b * v 0) * x 0) = 0 := by
        linear_combination (4 * c * v 0 ^ 2) * hx - (4 * c * x 0 ^ 2) * hQv
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · intro k x hx y hy hxy
      have key : 2 * c * v 0 * x 1 = 2 * c * v 0 * y 1 ∧ x 0 = y 0 := by
        fin_cases k <;> simp at hx hy hxy <;> rw [hxy] at hx <;> exact ⟨by linarith, hxy⟩
      ext i; fin_cases i
      · exact key.2
      · exact mul_left_cancel₀ hne key.1

lemma upper (Q : QuadraticForm ℤ (Fin 2 → ℤ)) (hd : (gram Q).det ≠ 0)
    (hz : ∃ x, x ≠ 0 ∧ Q x = 0) (T : ℝ) (hT : 1 ≤ T) : ((zeros Q T).ncard : ℝ) ≤ 6 * T := by
  obtain ⟨L, j, h1, h2⟩ := two_lines Q hd hz
  have hb : ∀ k, (zeros Q T ∩ L k).ncard ≤ (box T).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn (fun x => x (j k))
      (fun x hx => mem_box (abs_lt_of_mem hx.1 _)) ((h2 k).mono Set.inter_subset_right)
      (Finset.finite_toSet _)
  have hsub : zeros Q T ⊆ (zeros Q T ∩ L 0) ∪ (zeros Q T ∩ L 1) := by
    intro x hx
    obtain ⟨k, hk⟩ := h1 x hx.2
    fin_cases k
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hx, hk⟩
  have h3 : (zeros Q T).ncard ≤ (box T).card + (box T).card := by
    refine (Set.ncard_le_ncard hsub ?_).trans ((Set.ncard_union_le _ _).trans (add_le_add (hb 0) (hb 1)))
    exact (((finite_zeros Q T).subset Set.inter_subset_left).union
      ((finite_zeros Q T).subset Set.inter_subset_left))
  have h4 : ((zeros Q T).ncard : ℝ) ≤ (box T).card + (box T).card := by exact_mod_cast h3
  have := card_box hT
  linarith

lemma binary (Q : QuadraticForm ℤ (Fin 2 → ℤ)) (hd : (gram Q).det ≠ 0)
    (hz : ∃ x, x ≠ 0 ∧ Q x = 0) (m : ℕ) (hm : 1 ≤ m) (x₀ : Fin 2 → ℤ) :
    0 < liminf (fun T : ℝ => ((zerosInClass Q T m x₀).ncard : ℝ) / ((zeros Q T).ncard : ℝ)) atTop ↔
      ∃ x, InClass m x₀ x ∧ Q x = 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have he : ∀ T : ℝ, zerosInClass Q T m x₀ = ∅ := fun T =>
      Set.eq_empty_of_forall_notMem fun x hx => hn x hx.2 hx.1.2
    simp [he] at h
  · rintro ⟨x, hx, hQx⟩
    have hex : ∃ y, y ≠ 0 ∧ InClass m x₀ y ∧ Q y = 0 := by
      by_cases h0 : x = 0
      · obtain ⟨v, hv, hQv⟩ := hz
        refine ⟨(m : ℤ) • v, smul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) hv, ?_, ?_⟩
        · intro i
          have := hx i
          rw [h0] at this
          have e : ((m : ℤ) • v) i - x₀ i = m * v i + ((0 : Fin 2 → ℤ) i - x₀ i) := by
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
          rw [e]
          exact dvd_add (dvd_mul_right _ _) this
        · rw [QuadraticMap.map_smul, hQv, smul_zero]
      · exact ⟨x, h0, hx, hQx⟩
    obtain ⟨y, hy0, hy, hQy⟩ := hex
    obtain ⟨c, hc, hev⟩ := lower Q m hm x₀ y hy0 hy hQy
    have hle : ∀ T : ℝ, (zerosInClass Q T m x₀).ncard ≤ (zeros Q T).ncard := fun T =>
      Set.ncard_le_ncard (fun z hz => hz.1) (finite_zeros Q T)
    refine lt_of_lt_of_le (by positivity : 0 < c / 6) (le_liminf_of_le ?_ ?_)
    · refine Filter.IsCoboundedUnder.of_frequently_le (a := 1) (Eventually.frequently ?_)
      refine Eventually.of_forall fun T => ?_
      exact div_le_one_of_le₀ (by exact_mod_cast hle T) (Nat.cast_nonneg _)
    · filter_upwards [hev, eventually_ge_atTop 1] with T h1 h2
      have h3 := upper Q hd hz T h2
      have h4 : ((zerosInClass Q T m x₀).ncard : ℝ) ≤ (zeros Q T).ncard := by exact_mod_cast hle T
      have h5 : 0 < ((zeros Q T).ncard : ℝ) := lt_of_lt_of_le (by positivity) (h1.trans h4)
      rw [le_div_iff₀ h5]
      calc c / 6 * ((zeros Q T).ncard : ℝ) ≤ c / 6 * (6 * T) := by gcongr
        _ = c * T := by ring
        _ ≤ _ := h1

end Zeros224007

open Zeros224007 in
theorem OMA.solution : type_of% @OMA.S_mo_224007_c2.main :=
  ⟨fun _ Q m hm x₀ ⟨x, h0, hc, hQ⟩ => lower Q m hm x₀ x h0 hc hQ,
    fun Q hd hz m hm x₀ => binary Q hd hz m hm x₀⟩
