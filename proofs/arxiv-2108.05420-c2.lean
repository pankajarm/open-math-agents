import OMAStatements.S_arxiv_2108_05420_c2
import Mathlib

/-! Proof: the partial derivatives are computed, and the step equations give `E (1 + κ h² / (4 m)) = H`, where `h` is the time
step; this determines `h`, and then the remaining equations are linear. -/

namespace MidpointOsc
open OMA.S_arxiv_2108_05420_c2

variable {m κ : ℝ}

lemma d2 (t₀ q₀ t₁ q₁ : ℝ) (h : t₀ < t₁) : deriv (fun q => Ld m κ t₀ q t₁ q₁) q₀ =
    -(m * ((q₁ - q₀) / (t₁ - t₀))) - (t₁ - t₀) * κ * ((q₀ + q₁) / 2) / 2 := by
  have hh : t₁ - t₀ ≠ 0 := (sub_pos.2 h).ne'
  have a1 : HasDerivAt (fun q => (q + q₁) / 2) (1 / 2) q₀ := ((hasDerivAt_id q₀).add_const q₁).div_const 2
  have a2 : HasDerivAt (fun q => (q₁ - q) / (t₁ - t₀)) (-1 / (t₁ - t₀)) q₀ :=
    ((hasDerivAt_id q₀).const_sub q₁).div_const _
  have a3 := ((((a2.pow 2).const_mul m).div_const 2).sub (((a1.pow 2).const_mul κ).div_const 2)).const_mul (t₁ - t₀)
  refine Eq.trans a3.deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize hT : t₁ - t₀ = T at hh ⊢
  field_simp <;> ring

lemma d4 (t₀ q₀ t₁ q₁ : ℝ) (h : t₀ < t₁) : deriv (fun q => Ld m κ t₀ q₀ t₁ q) q₁ =
    m * ((q₁ - q₀) / (t₁ - t₀)) - (t₁ - t₀) * κ * ((q₀ + q₁) / 2) / 2 := by
  have hh : t₁ - t₀ ≠ 0 := (sub_pos.2 h).ne'
  have a1 : HasDerivAt (fun q => (q₀ + q) / 2) (1 / 2) q₁ := ((hasDerivAt_id q₁).const_add q₀).div_const 2
  have a2 : HasDerivAt (fun q => (q - q₀) / (t₁ - t₀)) (1 / (t₁ - t₀)) q₁ :=
    ((hasDerivAt_id q₁).sub_const q₀).div_const _
  have a3 := ((((a2.pow 2).const_mul m).div_const 2).sub (((a1.pow 2).const_mul κ).div_const 2)).const_mul (t₁ - t₀)
  refine Eq.trans a3.deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize hT : t₁ - t₀ = T at hh ⊢
  field_simp <;> ring

lemma d1 (t₀ q₀ t₁ q₁ : ℝ) (h : t₀ < t₁) : deriv (fun t => Ld m κ t q₀ t₁ q₁) t₀ =
    m * ((q₁ - q₀) / (t₁ - t₀)) ^ 2 / 2 + κ * ((q₀ + q₁) / 2) ^ 2 / 2 := by
  have hh : t₁ - t₀ ≠ 0 := (sub_pos.2 h).ne'
  have a1 : HasDerivAt (fun t => t₁ - t) (-1) t₀ := (hasDerivAt_id t₀).const_sub t₁
  have a2 := (hasDerivAt_const t₀ (q₁ - q₀)).div a1 hh
  have a3 := a1.mul ((((a2.pow 2).const_mul m).div_const 2).sub_const (κ * ((q₀ + q₁) / 2) ^ 2 / 2))
  refine Eq.trans a3.deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize hT : t₁ - t₀ = T at hh ⊢
  field_simp <;> ring

lemma d3 (t₀ q₀ t₁ q₁ : ℝ) (h : t₀ < t₁) : deriv (fun t => Ld m κ t₀ q₀ t q₁) t₁ =
    -(m * ((q₁ - q₀) / (t₁ - t₀)) ^ 2 / 2 + κ * ((q₀ + q₁) / 2) ^ 2 / 2) := by
  have hh : t₁ - t₀ ≠ 0 := (sub_pos.2 h).ne'
  have a1 : HasDerivAt (fun t => t - t₀) 1 t₁ := (hasDerivAt_id t₁).sub_const t₀
  have a2 := (hasDerivAt_const t₁ (q₁ - q₀)).div a1 hh
  have a3 := a1.mul ((((a2.pow 2).const_mul m).div_const 2).sub_const (κ * ((q₀ + q₁) / 2) ^ 2 / 2))
  refine Eq.trans a3.deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize hT : t₁ - t₀ = T at hh ⊢
  field_simp <;> ring

/-- the step equations in terms of the time step `h` and the velocity `v` -/
lemma step_iff (x y : State) : Step m κ x y ↔ ∃ h v : ℝ, 0 < h ∧ y.t = x.t + h ∧ y.q = x.q + h * v ∧
    x.p = m * v + h * κ * (x.q + h * v / 2) / 2 ∧ x.E = m * v ^ 2 / 2 + κ * (x.q + h * v / 2) ^ 2 / 2 ∧
    y.p = m * v - h * κ * (x.q + h * v / 2) / 2 ∧ y.E = x.E := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [d2 _ _ _ _ h0] at h1
    rw [d1 _ _ _ _ h0] at h2
    rw [d4 _ _ _ _ h0] at h3
    rw [d3 _ _ _ _ h0, neg_neg, h2] at h4
    have hh : y.t - x.t ≠ 0 := (sub_pos.2 h0).ne'
    have e : x.q + (y.t - x.t) * ((y.q - x.q) / (y.t - x.t)) / 2 = (x.q + y.q) / 2 := by field_simp; ring
    refine ⟨y.t - x.t, (y.q - x.q) / (y.t - x.t), sub_pos.2 h0, by ring, by field_simp; ring, ?_, ?_, ?_, h4⟩
    · rw [e, ← h1]; ring
    · rw [e, ← h2]
    · rw [e, h3]
  · rintro ⟨h, v, h0, h1, h2, h3, h4, h5, h6⟩
    have hlt : x.t < y.t := by rw [h1]; linarith
    have e1 : y.t - x.t = h := by rw [h1]; ring
    have e2 : (y.q - x.q) / (y.t - x.t) = v := by rw [e1, h2]; field_simp; ring
    have e3 : (x.q + y.q) / 2 = x.q + h * v / 2 := by rw [h2]; ring
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · rw [d2 _ _ _ _ hlt, e2, e3, e1, h3]; ring
    · rw [d1 _ _ _ _ hlt, e2, e3, h4]
    · rw [d4 _ _ _ _ hlt, e2, e3, e1, h5]
    · rw [d3 _ _ _ _ hlt, e2, e3, neg_neg, h6, h4]

/-- energy relation -/
lemma relation (hm : 0 < m) {q p v h : ℝ} (hp : p = m * v + h * κ * (q + h * v / 2) / 2) :
    H m κ q p = (m * v ^ 2 / 2 + κ * (q + h * v / 2) ^ 2 / 2) * (1 + κ * h ^ 2 / (4 * m)) := by
  rw [H, hp]; field_simp; ring

lemma relation' (hm : 0 < m) {q v h : ℝ} :
    H m κ (q + h * v) (m * v - h * κ * (q + h * v / 2) / 2) =
      (m * v ^ 2 / 2 + κ * (q + h * v / 2) ^ 2 / 2) * (1 + κ * h ^ 2 / (4 * m)) := by
  rw [H]; field_simp; ring

lemma facts (hm : 0 < m) (hκ : 0 < κ) {x y : State} (hH : 0 < H m κ x.q x.p) (hs : Step m κ x y) :
    0 < x.E ∧ x.E < H m κ x.q x.p ∧ y.t - x.t = √(4 * m / κ * (H m κ x.q x.p / x.E - 1)) ∧ y.E = x.E ∧
      H m κ y.q y.p = H m κ x.q x.p := by
  obtain ⟨h, v, h0, h1, h2, h3, h4, h5, h6⟩ := (step_iff x y).1 hs
  have hr := relation (κ := κ) hm h3
  rw [← h4] at hr
  have hf : 1 < 1 + κ * h ^ 2 / (4 * m) := by
    have : 0 < κ * h ^ 2 / (4 * m) := by positivity
    linarith
  have hE : 0 < x.E := by
    by_contra hE
    push Not at hE
    have := mul_nonpos_of_nonpos_of_nonneg hE (by linarith : 0 ≤ 1 + κ * h ^ 2 / (4 * m))
    linarith
  refine ⟨hE, by rw [hr]; nlinarith, ?_, h6, ?_⟩
  · have : 4 * m / κ * (H m κ x.q x.p / x.E - 1) = h ^ 2 := by
      rw [hr, mul_div_cancel_left₀ _ hE.ne']; field_simp; ring
    rw [this, Real.sqrt_sq h0.le, h1]; ring
  · rw [h2, h5, relation' hm, ← h4, hr]

lemma unique (hm : 0 < m) (hκ : 0 < κ) {x y z : State} (hH : 0 < H m κ x.q x.p) (hy : Step m κ x y)
    (hz : Step m κ x z) : z = y := by
  have e : z.t - x.t = y.t - x.t := by rw [(facts hm hκ hH hy).2.2.1, (facts hm hκ hH hz).2.2.1]
  obtain ⟨h, v, h0, h1, h2, h3, -, h5, h6⟩ := (step_iff x y).1 hy
  obtain ⟨h', v', -, h1', h2', h3', -, h5', h6'⟩ := (step_iff x z).1 hz
  have eh : h' = h := by rw [h1, h1'] at e; linarith
  subst eh
  have hv : (v' - v) * (m + h' ^ 2 * κ / 4) = 0 := by linear_combination h3 - h3'
  have hv' : v' = v := by
    have hne : m + h' ^ 2 * κ / 4 ≠ 0 := by positivity
    rcases mul_eq_zero.1 hv with h | h
    · linarith
    · exact absurd h hne
  subst hv'
  cases y; cases z
  simp_all

lemma exist (hm : 0 < m) (hκ : 0 < κ) {x : State} (hE : 0 < x.E) (hH : x.E < H m κ x.q x.p) : ∃ y, Step m κ x y := by
  have h1 : 0 < 4 * m / κ * (H m κ x.q x.p / x.E - 1) := by
    have : 1 < H m κ x.q x.p / x.E := (one_lt_div hE).2 hH
    have : 0 < H m κ x.q x.p / x.E - 1 := by linarith
    positivity
  set h := √(4 * m / κ * (H m κ x.q x.p / x.E - 1)) with hh
  have h0 : 0 < h := Real.sqrt_pos.2 h1
  have hsq : h ^ 2 = 4 * m / κ * (H m κ x.q x.p / x.E - 1) := Real.sq_sqrt h1.le
  have hne : m + h ^ 2 * κ / 4 ≠ 0 := by positivity
  set v := (x.p - h * κ * x.q / 2) / (m + h ^ 2 * κ / 4) with hv
  have hp : x.p = m * v + h * κ * (x.q + h * v / 2) / 2 := by
    have : v * (m + h ^ 2 * κ / 4) = x.p - h * κ * x.q / 2 := div_mul_cancel₀ _ hne
    linear_combination -this
  have hr := relation (κ := κ) hm hp
  have hf : 1 + κ * h ^ 2 / (4 * m) = H m κ x.q x.p / x.E := by rw [hsq]; field_simp; ring
  have hE' : x.E = m * v ^ 2 / 2 + κ * (x.q + h * v / 2) ^ 2 / 2 := by
    rw [hf] at hr
    have hHne : H m κ x.q x.p ≠ 0 := (hE.trans hH).ne'
    generalize m * v ^ 2 / 2 + κ * (x.q + h * v / 2) ^ 2 / 2 = A at hr ⊢
    have h2 : H m κ x.q x.p * x.E = H m κ x.q x.p * A := by
      have := congrArg (fun r => r * x.E) hr
      rw [this]; field_simp
    exact mul_left_cancel₀ hHne h2
  exact ⟨⟨x.t + h, x.q + h * v, m * v - h * κ * (x.q + h * v / 2) / 2, x.E⟩,
    (step_iff _ _).2 ⟨h, v, h0, rfl, rfl, hp, hE', rfl, rfl⟩⟩

end MidpointOsc

open MidpointOsc in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420_c2.main := by
  intro m κ hm hκ
  refine ⟨fun x hH => ⟨fun ⟨y, hy⟩ => ⟨(facts hm hκ hH hy).1, (facts hm hκ hH hy).2.1⟩, fun h => exist hm hκ h.1 h.2⟩,
    fun x y hH hs => ⟨(facts hm hκ hH hs).2.2.1, (facts hm hκ hH hs).2.2.2.1, (facts hm hκ hH hs).2.2.2.2,
      fun z hz => unique hm hκ hH hs hz⟩, ?_⟩
  intro x hH hs
  have key : ∀ n, (x n).E = (x 0).E ∧ OMA.S_arxiv_2108_05420_c2.H m κ (x n).q (x n).p =
      OMA.S_arxiv_2108_05420_c2.H m κ (x 0).q (x 0).p := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have h := facts hm hκ (by rw [ih.2]; exact hH) (hs n)
      exact ⟨h.2.2.2.1.trans ih.1, h.2.2.2.2.trans ih.2⟩
  intro n
  refine ⟨?_, key n⟩
  rw [(facts hm hκ (by rw [(key n).2]; exact hH) (hs n)).2.2.1, (facts hm hκ hH (hs 0)).2.2.1, (key n).1, (key n).2]
