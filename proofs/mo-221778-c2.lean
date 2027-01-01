import OMAStatements.S_mo_221778_c2
import Mathlib

namespace Gps221778
open OMA.S_mo_221778_c2 RealInnerProductSpace

/-- spheres with signed radii, in squared form -/
def T {V ι : Type} [NormedAddCommGroup V] (c : ι → V) (ρ : ι → ℝ) : Set (V × ℝ) :=
  {q | ∀ i, ‖q.1 - c i‖ ^ 2 = (q.2 + ρ i) ^ 2}

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma three (c : ι → V) (ρ : ι → ℝ) (i0 : ι)
    (hspan : ∀ y : V, (∀ i, ⟪y, c i - c i0⟫ = 0) → y = 0)
    (hcol : ¬ Collinear ℝ (Set.range c)) {x₁ x₂ x₃ : V} {s₁ s₂ s₃ : ℝ}
    (h₁ : (x₁, s₁) ∈ T c ρ) (h₂ : (x₂, s₂) ∈ T c ρ) (h₃ : (x₃, s₃) ∈ T c ρ)
    (h12 : (x₁, s₁) ≠ (x₂, s₂)) (h13 : (x₁, s₁) ≠ (x₃, s₃)) (h23 : (x₂, s₂) ≠ (x₃, s₃)) : False := by
  have lin : ∀ (x : V) (s : ℝ), (x, s) ∈ T c ρ → ∀ i,
      2 * ⟪x, c i - c i0⟫ = ‖c i‖ ^ 2 - ‖c i0‖ ^ 2 - (2 * s * (ρ i - ρ i0) + ρ i ^ 2 - ρ i0 ^ 2) := by
    intro x s h i
    have a := h i
    have b := h i0
    simp only at a b
    rw [norm_sub_sq_real] at a b
    rw [inner_sub_right]
    linarith
  have sne : ∀ {x y : V} {s t : ℝ}, (x, s) ∈ T c ρ → (y, t) ∈ T c ρ → (x, s) ≠ (y, t) → s ≠ t := by
    rintro x y s t hx hy hne rfl
    apply hne
    have : x - y = 0 := hspan _ fun i => by
      rw [inner_sub_left]; linarith [lin x s hx i, lin y s hy i]
    rw [sub_eq_zero.mp this]
  have e12 := sne h₁ h₂ h12
  have e13 := sne h₁ h₃ h13
  have e23 := sne h₂ h₃ h23
  have hd : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr e12.symm
  obtain ⟨t, ht⟩ : ∃ t, t = (s₃ - s₁) / (s₂ - s₁) := ⟨_, rfl⟩
  have hs3 : s₃ = (1 - t) * s₁ + t * s₂ := by rw [ht]; field_simp; ring
  have t0 : t ≠ 0 := by
    rintro rfl; apply e13; rw [hs3]; ring
  have t1 : 1 - t ≠ 0 := by
    intro h; apply e23; rw [hs3, h, show t = 1 by linarith]; ring
  have hx3 : x₃ = (1 - t) • x₁ + t • x₂ := by
    rw [← sub_eq_zero]
    refine hspan _ fun i => ?_
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have a1 := lin _ _ h₁ i
    have a2 := lin _ _ h₂ i
    have a3 := lin _ _ h₃ i
    rw [hs3] at a3
    linear_combination (1 / 2) * a3 - (1 - t) / 2 * a1 - t / 2 * a2
  have key : ∀ i, ‖x₃ - c i‖ ^ 2 = (1 - t) * ‖x₁ - c i‖ ^ 2 + t * ‖x₂ - c i‖ ^ 2
      - t * (1 - t) * ‖x₁ - x₂‖ ^ 2 := by
    intro i
    have e1 : x₃ - c i = (1 - t) • (x₁ - c i) + t • (x₂ - c i) := by rw [hx3]; module
    have e2 : x₁ - x₂ = (x₁ - c i) - (x₂ - c i) := by abel
    rw [e1, e2, norm_add_sq_real, norm_sub_sq_real (x₁ - c i) (x₂ - c i), norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hlen : ‖x₁ - x₂‖ ^ 2 = (s₁ - s₂) ^ 2 := by
    have k := key i0
    have b1 := h₁ i0
    have b2 := h₂ i0
    have b3 := h₃ i0
    simp only at b1 b2 b3
    rw [b1, b2, b3, hs3] at k
    have : t * (1 - t) * (‖x₁ - x₂‖ ^ 2 - (s₁ - s₂) ^ 2) = 0 := by linear_combination k
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero t0 t1)
    · linarith
  apply hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x₁, x₁ - x₂, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨-((s₁ + ρ i) / (s₁ - s₂)), ?_⟩
  have hd' : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr e12
  obtain ⟨u, hu⟩ : ∃ u, u = (s₁ + ρ i) / (s₁ - s₂) := ⟨_, rfl⟩
  have hu' : s₁ + ρ i = u * (s₁ - s₂) := by rw [hu]; field_simp
  rw [← hu]
  have b1 := h₁ i
  have b2 := h₂ i
  simp only at b1 b2
  have hin : 2 * ⟪x₁ - c i, x₁ - x₂⟫ = 2 * (s₁ + ρ i) * (s₁ - s₂) := by
    have e2 : x₂ - c i = (x₁ - c i) - (x₁ - x₂) := by abel
    rw [e2, norm_sub_sq_real, b1, hlen] at b2
    linear_combination -b2
  have hz : ‖(x₁ - c i) - u • (x₁ - x₂)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, b1, hlen]
    rw [hu'] at hin ⊢
    linear_combination -u * hin
  have hz' := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp hz)
  rw [vadd_eq_add, ← sub_eq_zero, ← neg_eq_zero, ← hz']
  module

lemma T_le (c : ι → V) (ρ : ι → ℝ) (i0 : ι)
    (hspan : ∀ y : V, (∀ i, ⟪y, c i - c i0⟫ = 0) → y = 0)
    (hcol : ¬ Collinear ℝ (Set.range c)) : (T c ρ).encard ≤ 2 := by
  by_contra h
  have h3 : (3 : ℕ∞) ≤ (T c ρ).encard := by
    have := Order.add_one_le_of_lt (not_le.mp h)
    rwa [show (2 : ℕ∞) + 1 = 3 by norm_num] at this
  obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨⟨x, a⟩, ⟨y, b⟩, ⟨z, e⟩, h1, h2, h3, rfl⟩ := Set.encard_eq_three.mp hc
  exact three c ρ i0 hspan hcol (ht (by simp)) (ht (by simp)) (ht (by simp)) h1 h2 h3

lemma spans {d : ℕ} {c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (h : AffineIndependent ℝ c)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ⟪y, c i - c 0⟫ = 0) : y = 0 := by
  have h1 := h.finrank_vectorSpan (n := d) (by simp)
  have h2 : vectorSpan ℝ (Set.range c) = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [h1])
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ c 0] at h2
  have h3 : ∀ z ∈ Submodule.span ℝ (Set.range fun i => c i -ᵥ c 0), ⟪y, z⟫ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hy i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul k a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.mp (h3 y (h2 ▸ Submodule.mem_top))

lemma noncol {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h : AffineIndependent ℝ c) : ¬ Collinear ℝ (Set.range c) := by
  rw [collinear_iff_finrank_le_one, h.finrank_vectorSpan (n := d) (by simp)]
  omega

lemma ext_le {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h : AffineIndependent ℝ c) (r : Fin (d + 1) → ℝ) : (external d c r).encard ≤ 2 := by
  refine (Set.encard_le_encard ?_).trans (T_le c r 0 (spans h) (noncol hd h))
  rintro ⟨x, s⟩ ⟨_, hs⟩ i
  have := hs i
  simp only at this ⊢
  rw [← dist_eq_norm, this]

/-- signs on the spheres `1, …, d`, sign `+` on sphere `0` -/
def sg {d : ℕ} (r : Fin (d + 1) → ℝ) (δ : Fin d → Bool) : Fin (d + 1) → ℝ :=
  Fin.cases (r 0) (fun j => if δ j then r j.succ else -r j.succ)

lemma tan_le {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (h : AffineIndependent ℝ c) (r : Fin (d + 1) → ℝ) :
    (tangent d c r).encard ≤ 2 ^ (d + 1) := by
  classical
  have hsub : tangent d c r ⊆ ⋃ δ : Fin d → Bool, (fun q => (q.1, |q.2|)) '' T c (sg r δ) := by
    rintro ⟨x, s⟩ ⟨hs, H⟩
    simp only at hs H
    have H' : ∀ i, ‖x - c i‖ ^ 2 = (s + r i) ^ 2 ∨ ‖x - c i‖ ^ 2 = (s - r i) ^ 2 := by
      intro i
      rw [← dist_eq_norm]
      rcases H i with h | h
      · left; rw [h]
      · right; rw [h, sq_abs]
    rw [Set.mem_iUnion]
    rcases H' 0 with h0 | h0
    · refine ⟨fun j => decide (‖x - c j.succ‖ ^ 2 = (s + r j.succ) ^ 2), (x, s), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · by_cases hj : ‖x - c j.succ‖ ^ 2 = (s + r j.succ) ^ 2
          · simpa [sg, hj] using hj
          · have := (H' j.succ).resolve_left hj
            simp only [sg, Fin.cases_succ, hj, decide_false, Bool.false_eq_true, if_false]
            rw [this]; ring
      · simp [abs_of_pos hs]
    · refine ⟨fun j => decide (‖x - c j.succ‖ ^ 2 = (s - r j.succ) ^ 2), (x, -s), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change _ = (-s + r 0) ^ 2
          rw [h0]; ring
        · by_cases hj : ‖x - c j.succ‖ ^ 2 = (s - r j.succ) ^ 2
          · simp only [sg, Fin.cases_succ, hj, decide_true, if_true]; ring
          · have := (H' j.succ).resolve_right hj
            simp only [sg, Fin.cases_succ, hj, decide_false, Bool.false_eq_true, if_false]
            rw [this]; ring
      · simp [abs_of_pos hs]
  refine (Set.encard_le_encard hsub).trans ((Set.encard_iUnion_le_of_fintype _).trans ?_)
  refine (Finset.sum_le_sum fun δ _ => (Set.encard_image_le _ _).trans
    (T_le c (sg r δ) 0 (spans h) (noncol hd h))).trans ?_
  simp [pow_succ]

noncomputable def cc : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-5, 0], !₂[5, 0], !₂[0, 1]]
noncomputable def rr : Fin 3 → ℝ := ![4, 4, 1]

lemma cc_ind : AffineIndependent ℝ cc := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h1
  rw [Finset.weightedVSub_eq_linear_combination _ h0] at h1
  have a0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have a1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp [Fin.sum_univ_three, cc] at a0 a1 h0
  intro i
  fin_cases i <;> simp <;> linarith

lemma dd (a b x y : ℝ) (t : ℝ) (ht : 0 ≤ t) (h : (a - x) ^ 2 + (b - y) ^ 2 = t ^ 2) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] = t := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, h, Real.sqrt_sq ht]

lemma dd' (a b x y : ℝ) (t : ℝ) (ht : 0 ≤ t) (h : t ^ 2 < (a - x) ^ 2 + (b - y) ^ 2) :
    t < dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  exact Real.lt_sqrt_of_sq_lt (by simpa using h)

lemma example2 : ∃ (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r : Fin 3 → ℝ), AffineIndependent ℝ c ∧
    (∀ i, 0 < r i) ∧ (∀ i j, i ≠ j → r i + r j < dist (c i) (c j)) ∧ (external 2 c r).encard = 2 := by
  refine ⟨cc, rr, cc_ind, ?_, ?_, le_antisymm (ext_le le_rfl cc_ind rr) ?_⟩
  · intro i; fin_cases i <;> simp [rr]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [cc, rr]; apply dd' <;> norm_num)
  · have hne : ((!₂[0, 21/4] : EuclideanSpace ℝ (Fin 2)), (13/4 : ℝ)) ≠ (!₂[0, -9/8], 9/8) := by
      intro h
      have := congrArg Prod.snd h
      norm_num at this
    rw [← Set.encard_pair hne]
    apply Set.encard_le_encard
    rintro s (rfl | rfl)
    · refine ⟨by norm_num, fun i => ?_⟩
      fin_cases i <;> (simp only [cc, rr]; apply dd <;> norm_num)
    · refine ⟨by norm_num, fun i => ?_⟩
      fin_cases i <;> (simp only [cc, rr]; apply dd <;> norm_num)

end Gps221778

theorem OMA.solution : type_of% @OMA.S_mo_221778_c2.main :=
  ⟨fun _ _ r hd h _ => ⟨Gps221778.ext_le hd h r, Gps221778.tan_le hd h r⟩, Gps221778.example2⟩
