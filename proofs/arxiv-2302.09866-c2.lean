import OMAStatements.S_arxiv_2302_09866_c2
import Mathlib

namespace SchellingPhase
open OMA.S_arxiv_2302_09866_c2 Set

/-- Gronwall for the squared distance to a state `q`. -/
lemma decay {u : ℝ → ℝ} {q c : ℝ} (hc : ContinuousOn u (Ici 0))
    (h : ∀ t ≥ 0, ∃ v, HasDerivWithinAt u v (Ici t) t ∧ (u t - q) * v ≤ -c * (u t - q) ^ 2) :
    ∀ t ≥ 0, |u t - q| ≤ |u 0 - q| * Real.exp (-c * t) := by
  intro t ht
  choose! v hv hv2 using h
  have key : (u t - q) ^ 2 * Real.exp (2 * c * t) ≤ (u 0 - q) ^ 2 := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun t => (u t - q) ^ 2 * Real.exp (2 * c * t))
      (f' := fun t => (2 * (u t - q) * v t) * Real.exp (2 * c * t) + (u t - q) ^ 2 * (Real.exp (2 * c * t) * (2 * c)))
      (B := fun _ => (u 0 - q) ^ 2) (B' := fun _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ⟨ht, le_rfl⟩
    · exact (((hc.mono Icc_subset_Ici_self).sub continuousOn_const).pow 2).mul (by fun_prop)
    · intro x hx
      have h1 := ((hv x hx.1).sub_const q).pow 2
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * c * t)) (Real.exp (2 * c * x) * (2 * c)) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * c)).exp
      have h3 := h1.mul (h2.hasDerivWithinAt (s := Ici x))
      exact h3.congr_deriv (by simp)
    · simp
    · exact continuousOn_const
    · intro x _; exact hasDerivWithinAt_const _ _ _
    · intro x hx
      have := hv2 x hx.1
      have e := Real.exp_pos (2 * c * x)
      have : 2 * ((u x - q) * v x + c * (u x - q) ^ 2) * Real.exp (2 * c * x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) e.le
      linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
  have e : Real.exp (2 * c * t) * Real.exp ((2 : ℕ) * (-c * t)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  calc (u t - q) ^ 2 = (u t - q) ^ 2 * Real.exp (2 * c * t) * Real.exp ((2 : ℕ) * (-c * t)) := by
        rw [mul_assoc, e, mul_one]
    _ ≤ _ := by gcongr

/-- A level `b` which is crossed only downwards is never exceeded. -/
lemma barrier {w : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn w (Ici 0)) (h0 : w 0 ≤ b)
    (h : ∀ t ≥ 0, ∃ v, HasDerivWithinAt w v (Ici t) t ∧ (w t = b → v < 0)) : ∀ t ≥ 0, w t ≤ b := by
  intro t ht
  choose! v hv hv2 using h
  exact image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t) (f := w) (f' := v)
    (B := fun _ => b) (B' := fun _ => 0) (hc.mono Icc_subset_Ici_self) (fun x hx => hv x hx.1) h0
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx => hv2 x hx.1) ⟨ht, le_rfl⟩

lemma low {β p₀ : ℝ} (hβ : 0 < β) (hs : pSeg β < p₀) {u : ℝ → ℝ}
    (hu : IsSolution β p₀ u) (h0 : u 0 < p₀) :
    ∀ t ≥ 0, |u t - pSeg β| ≤ |u 0 - pSeg β| * Real.exp (-(1 + 2 * β) * t) := by
  have hq : pSeg β * (1 + 2 * β) = β := by unfold pSeg; field_simp
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt h0 hs)
  have hb3 : u 0 < b := (le_max_left _ _).trans_lt hb1
  have hb4 : pSeg β < b := (le_max_right _ _).trans_lt hb1
  have hlt : ∀ t ≥ 0, u t ≤ b := barrier hu.1 hb3.le fun t ht => by
    obtain ⟨s, hs1, hs2⟩ := hu.2 t ht
    refine ⟨_, hs2, fun e => ?_⟩
    have := hs1.1 (by rw [e]; exact hb2)
    rw [this, e]
    nlinarith
  refine decay hu.1 fun t ht => ?_
  obtain ⟨s, hs1, hs2⟩ := hu.2 t ht
  refine ⟨_, hs2, ?_⟩
  rw [hs1.1 ((hlt t ht).trans_lt hb2)]
  apply le_of_eq
  linear_combination -(u t - pSeg β) * hq

lemma mirror {β p₀ : ℝ} {u : ℝ → ℝ} (hu : IsSolution β p₀ u) : IsSolution β p₀ (fun t => 1 - u t) := by
  refine ⟨continuousOn_const.sub hu.1, fun t ht => ?_⟩
  beta_reduce
  obtain ⟨s, ⟨h1, h2, h3, h4, h5⟩, hs2⟩ := hu.2 t ht
  refine ⟨-s, ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [h5 (by linarith)]
  · have := h4 (by linarith); constructor <;> linarith
  · rw [h3 ⟨by linarith [h.2], by linarith [h.1]⟩]; ring
  · have := h2 (by linarith); constructor <;> linarith
  · rw [h1 (by linarith)]; ring
  · have := hs2.const_sub 1
    refine this.congr_deriv ?_; ring

lemma middle {β p₀ : ℝ} (hβ : 0 < β) {u : ℝ → ℝ}
    (hu : IsSolution β p₀ u) (h0 : p₀ < u 0) (h1 : u 0 < 1 - p₀) :
    ∀ t ≥ 0, |u t - 1 / 2| ≤ |u 0 - 1 / 2| * Real.exp (-(2 * β) * t) := by
  have hlt0 : (u 0 - 1 / 2) ^ 2 < (1 / 2 - p₀) ^ 2 := by nlinarith
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt0
  have hb0 : 0 < b := (sq_nonneg _).trans_lt hb1
  have hpp : p₀ < 1 / 2 := by linarith
  have reg : ∀ x : ℝ, (x - 1 / 2) ^ 2 ≤ b → p₀ < x ∧ x < 1 - p₀ := fun x hx => by
    have := abs_lt_of_sq_lt_sq (hx.trans_lt hb2) (by linarith)
    rw [abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hlt : ∀ t ≥ 0, (u t - 1 / 2) ^ 2 ≤ b := by
    refine barrier (w := fun t => (u t - 1 / 2) ^ 2) ((hu.1.sub continuousOn_const).pow 2) hb1.le fun t ht => ?_
    obtain ⟨s, hs1, hs2⟩ := hu.2 t ht
    refine ⟨_, (hs2.sub_const (1 / 2)).pow 2, fun e => ?_⟩
    have := hs1.2.2.1 (reg _ (le_of_eq e))
    rw [this]
    have h3 : 0 < β * b := by positivity
    norm_num
    nlinarith
  refine decay hu.1 fun t ht => ?_
  obtain ⟨s, hs1, hs2⟩ := hu.2 t ht
  refine ⟨_, hs2, ?_⟩
  rw [hs1.2.2.1 (reg _ (hlt t ht))]
  apply le_of_eq; ring

lemma mixed {β p₀ : ℝ} (hp : 0 < p₀) (hp2 : p₀ < 1 / 2) (h : p₀ < β * (1 - 2 * p₀)) :
    ∃ c > 0, ∀ u, IsSolution β p₀ u → ∀ t ≥ 0, |u t - 1 / 2| ≤ |u 0 - 1 / 2| * Real.exp (-c * t) := by
  have h12 : 0 < 1 - 2 * p₀ := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = p₀ / (1 - 2 * p₀) := ⟨_, rfl⟩
  have hd1 : d * (1 - 2 * p₀) = p₀ := by rw [hd]; exact div_mul_cancel₀ _ h12.ne'
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdβ : d < β := by rw [hd, div_lt_iff₀ h12]; exact h
  refine ⟨2 * (β - d), by linarith, fun u hu => decay hu.1 fun t ht => ?_⟩
  obtain ⟨s, ⟨h1, h2, h3, h4, h5⟩, hs2⟩ := hu.2 t ht
  refine ⟨_, hs2, ?_⟩
  generalize u t = x at *
  suffices (x - 1 / 2) * s ≤ 2 * d * (x - 1 / 2) ^ 2 by nlinarith
  rcases lt_trichotomy x p₀ with hx | hx | hx
  · rw [h1 hx]
    have : x ≤ d * (1 - 2 * x) := by nlinarith
    nlinarith
  · have := (h2 hx).1
    have : -s ≤ d * (1 - 2 * x) := by rw [hx]; linarith
    nlinarith
  rcases lt_trichotomy x (1 - p₀) with hy | hy | hy
  · rw [h3 ⟨hx, hy⟩, mul_zero]; positivity
  · have := (h4 hy).2
    have : s ≤ d * (2 * x - 1) := by rw [hy]; linarith
    nlinarith
  · rw [h5 hy]
    have : 1 - x ≤ d * (2 * x - 1) := by nlinarith
    nlinarith

end SchellingPhase

open SchellingPhase OMA.S_arxiv_2302_09866_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866_c2.main := by
  intro β p₀ hβ hp hp2
  have hb : 0 < 1 + 2 * β := by linarith
  have hq : pSeg β * (1 + 2 * β) = β := by unfold pSeg; field_simp
  have hq0 : 0 < pSeg β := by unfold pSeg; positivity
  have hq2 : pSeg β < 1 / 2 := by nlinarith
  have hm0 : 0 ≤ pMeta β := Real.sqrt_nonneg _
  have hm : pMeta β ^ 2 = pSeg β / 2 := by
    unfold pMeta pSeg; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hqm : pSeg β < pMeta β := by
    refine lt_of_pow_lt_pow_left₀ 2 hm0 ?_
    rw [hm]; nlinarith
  have hid : ∀ x : ℝ, β * (x - 1 / 2) ^ 2 + x ^ 2 / 2 = (β + 1 / 2) * (x - pSeg β) ^ 2 + pMeta β ^ 2 / 2 := by
    intro x; rw [hm]; linear_combination (x - pSeg β / 2 - 1 / 4) * hq
  have hhalf : potential β p₀ (1 / 2) = 0 := by
    unfold potential; rw [if_neg (by linarith), if_pos (by linarith)]; ring
  refine ⟨fun h => mixed hp hp2 ?_, fun h u hu => ⟨low hβ h hu, fun h0 => middle hβ hu h0.1 h0.2, ?_⟩, ?_, ?_⟩
  · nlinarith
  · intro h0 t ht
    have := low hβ h (mirror hu) (by linarith) t ht
    rw [show (1 - u t) - pSeg β = -(u t - (1 - pSeg β)) by ring, abs_neg,
      show (1 - u 0) - pSeg β = -(u 0 - (1 - pSeg β)) by ring, abs_neg] at this
    exact this
  · intro h p _ hne
    rw [hhalf]
    have hlt : p₀ ^ 2 < pMeta β ^ 2 := by nlinarith
    have hsq : 0 < (p - 1 / 2) ^ 2 := by
      have : p - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
      positivity
    unfold potential
    split_ifs
    · have := hid p; have : 0 ≤ (β + 1 / 2) * (p - pSeg β) ^ 2 := by positivity
      linarith
    · positivity
    · have := hid (1 - p); have : 0 ≤ (β + 1 / 2) * (1 - p - pSeg β) ^ 2 := by positivity
      nlinarith
  · intro h
    have hlt : pMeta β ^ 2 < p₀ ^ 2 := by nlinarith
    have e1 : potential β p₀ (pSeg β) = (pMeta β ^ 2 - p₀ ^ 2) / 2 := by
      unfold potential; rw [if_pos (by linarith)]; have := hid (pSeg β); simp at this; linarith
    have e2 : potential β p₀ (1 - pSeg β) = (pMeta β ^ 2 - p₀ ^ 2) / 2 := by
      unfold potential; rw [if_neg (by linarith), if_neg (by linarith)]
      have := hid (pSeg β); simp at this; nlinarith
    refine ⟨e1.trans e2.symm, fun p _ h1 h2 => ?_⟩
    rw [e1]
    unfold potential
    split_ifs
    · have := hid p
      have h3 : p - pSeg β ≠ 0 := sub_ne_zero.2 h1
      have : 0 < (β + 1 / 2) * (p - pSeg β) ^ 2 := by positivity
      linarith
    · have : 0 ≤ β * (p - 1 / 2) ^ 2 := by positivity
      linarith
    · have := hid (1 - p)
      have h3 : 1 - p - pSeg β ≠ 0 := fun e => h2 (by linarith)
      have : 0 < (β + 1 / 2) * (1 - p - pSeg β) ^ 2 := by positivity
      nlinarith
