import OMAStatements.S_ctln_proper_sources_die
import Mathlib

namespace OMA_H_Src
open OMA.S_ctln_proper_sources_die Filter Topology

/-- A function on `[a, ∞)` whose right derivative is nonpositive is antitone there. -/
lemma anti_of (f f' : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Set.Ici a) t)
    (h : ∀ t, a ≤ t → f' t ≤ 0) : AntitoneOn f (Set.Ici a) := by
  have hc : ContinuousOn f (Set.Ici a) := fun t ht => (hf t ht).continuousWithinAt
  have hd : ∀ t, a < t → HasDerivAt f (f' t) t := fun t ht =>
    (hf t ht.le).hasDerivAt (Ici_mem_nhds ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) hc ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact h t (le_of_lt ht)

/-- A function on `[a, ∞)` whose right derivative is nonnegative is monotone there. -/
lemma mono_of (f f' : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Set.Ici a) t)
    (h : ∀ t, a ≤ t → 0 ≤ f' t) : MonotoneOn f (Set.Ici a) := by
  have hc : ContinuousOn f (Set.Ici a) := fun t ht => (hf t ht).continuousWithinAt
  have hd : ∀ t, a < t → HasDerivAt f (f' t) t := fun t ht =>
    (hf t ht.le).hasDerivAt (Ici_mem_nhds ht)
  refine monotoneOn_of_deriv_nonneg (convex_Ici a) hc ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact h t (le_of_lt ht)

section weights
variable {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ : ℝ)

lemma w_le (hδ : 0 < δ) (hε1 : ε ≤ 1) (i j : Fin n) : weight G ε δ i j ≤ 0 := by
  unfold weight
  split_ifs <;> linarith

lemma w_ge (hδ : 0 < δ) (hε : 0 < ε) (i j : Fin n) : -(1 + δ) ≤ weight G ε δ i j := by
  unfold weight
  split_ifs <;> linarith

/-- All inputs are inhibitory. -/
lemma sum_le (hδ : 0 < δ) (hε1 : ε ≤ 1) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    ∑ j, weight G ε δ i j * v j ≤ 0 :=
  Finset.sum_nonpos (fun j _ => mul_nonpos_iff.mpr (Or.inr ⟨w_le G ε δ hδ hε1 i j, hv j⟩))

/-- No input is more inhibitory than the full off-edge inhibition by all other neurons. -/
lemma sum_ge (hδ : 0 < δ) (hε : 0 < ε) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    -(1 + δ) * (∑ j, v j) + (1 + δ) * v i ≤ ∑ j, weight G ε δ i j * v j := by
  have h1 : ∀ j ∈ Finset.univ,
      -(1 + δ) * v j + (if j = i then (1 + δ) * v j else 0) ≤ weight G ε δ i j * v j := by
    intro j _
    by_cases hji : j = i
    · rw [hji, if_pos rfl, weight, if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg hji]
      have := w_ge G ε δ hδ hε i j
      nlinarith [hv j]
  have h2 : ∑ j, (-(1 + δ) * v j + (if j = i then (1 + δ) * v j else 0))
      = -(1 + δ) * (∑ j, v j) + (1 + δ) * v i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
  rw [← h2]
  exact Finset.sum_le_sum h1

/-- The input of a source is exactly the full off-edge inhibition. -/
lemma sum_src (s : Fin n) (hs : ∀ i, ¬ G i s) (v : Fin n → ℝ) :
    ∑ j, weight G ε δ s j * v j = -(1 + δ) * (∑ j, v j) + (1 + δ) * v s := by
  have h1 : ∀ j ∈ Finset.univ,
      weight G ε δ s j * v j = -(1 + δ) * v j + (if j = s then (1 + δ) * v j else 0) := by
    intro j _
    by_cases hjs : j = s
    · rw [hjs, if_pos rfl, weight, if_pos rfl]
      ring
    · rw [if_neg hjs, weight, if_neg (fun h => hjs h.symm), if_neg (hs j)]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp

/-- The input of an out-neighbour `k` of `s` gets a bonus `(δ + ε) * v s`. -/
lemma sum_k (hδ : 0 < δ) (hε : 0 < ε) (s k : Fin n) (hks : k ≠ s) (hsk : G s k)
    (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) :
    -(1 + δ) * (∑ j, v j) + (1 + δ) * v k + (δ + ε) * v s ≤ ∑ j, weight G ε δ k j * v j := by
  have h1 : ∀ j ∈ Finset.univ,
      -(1 + δ) * v j + (if j = k then (1 + δ) * v j else 0) + (if j = s then (δ + ε) * v j else 0)
        ≤ weight G ε δ k j * v j := by
    intro j _
    by_cases hjk : j = k
    · rw [hjk, if_pos rfl, if_neg hks, weight, if_pos rfl]
      exact le_of_eq (by ring)
    · by_cases hjs : j = s
      · rw [hjs, if_neg (Ne.symm hks), if_pos rfl, weight, if_neg hks, if_pos hsk]
        exact le_of_eq (by ring)
      · rw [if_neg hjk, if_neg hjs]
        have := w_ge G ε δ hδ hε k j
        nlinarith [hv j]
  have h2 : ∑ j, (-(1 + δ) * v j + (if j = k then (1 + δ) * v j else 0)
        + (if j = s then (δ + ε) * v j else 0))
      = -(1 + δ) * (∑ j, v j) + (1 + δ) * v k + (δ + ε) * v s := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  rw [← h2]
  exact Finset.sum_le_sum h1

end weights

/-- The pointwise inequality behind the Lyapunov function `log a - b / a + ε t`. -/
lemma key_ineq (ε δ a b ms mk ys : ℝ) (hε1 : ε < 1) (ha : 0 < a) (hb : 0 ≤ b)
    (hms : ms = max 0 ys) (hmk0 : 0 ≤ mk) (hmk : ys + (1 + δ) * b - (1 - ε) * a ≤ mk)
    (hys : ys ≤ (1 + δ) * a) :
    (-a + ms) / a - ((-b + mk) * a - b * (-a + ms)) / a ^ 2 + ε ≤ 0 := by
  have key : (-a + ms) * a - ((-b + mk) * a - b * (-a + ms)) + ε * a ^ 2 ≤ 0 := by
    rcases le_total ys 0 with h | h
    · rw [max_eq_left h] at hms
      subst hms
      nlinarith [mul_nonneg hmk0 ha.le, mul_nonneg (sub_nonneg.mpr hε1.le) (mul_pos ha ha).le]
    · rw [max_eq_right h] at hms
      subst hms
      nlinarith [mul_le_mul_of_nonneg_left hmk ha.le, mul_nonneg hb (sub_nonneg.mpr hys)]
  have e : (-a + ms) / a - ((-b + mk) * a - b * (-a + ms)) / a ^ 2 + ε
      = ((-a + ms) * a - ((-b + mk) * a - b * (-a + ms)) + ε * a ^ 2) / a ^ 2 := by
    field_simp
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg key (sq_nonneg a)

theorem main' :
    ∀ {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ θ : ℝ),
      0 < δ → 0 < ε → ε < δ / (δ + 1) → 0 < θ →
      ∀ (s : Fin n), ProperSource G s →
      ∀ (x : ℝ → Fin n → ℝ), (∀ i, 0 ≤ x 0 i) →
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (field G ε δ θ (x t)) (Set.Ici 0) t) →
      Tendsto (fun t => x t s) atTop (𝓝 0) := by
  intro n G _ ε δ θ hδ hε hεδ hθ s hs x hx0 hx
  obtain ⟨hs1, k, hks, hsk⟩ := hs
  have hε1 : ε < 1 := by
    have h1 : δ / (δ + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  -- the rectified inputs
  obtain ⟨m, hm⟩ : ∃ m : ℝ → Fin n → ℝ,
      ∀ t i, m t i = max 0 ((∑ j, weight G ε δ i j * x t j) + θ) := ⟨_, fun _ _ => rfl⟩
  have hm0 : ∀ t i, 0 ≤ m t i := fun t i => by
    rw [hm t i]
    exact le_max_left _ _
  have hco : ∀ i t, 0 ≤ t →
      HasDerivWithinAt (fun t => x t i) (-x t i + m t i) (Set.Ici 0) t := by
    intro i t ht
    have h1 := hasDerivWithinAt_pi.mp (hx t ht) i
    rw [hm t i]
    exact h1
  have hE : ∀ (c : ℝ) i t, 0 ≤ t →
      HasDerivWithinAt (fun t => Real.exp t * (x t i - c)) (Real.exp t * (m t i - c))
        (Set.Ici 0) t := by
    intro c i t ht
    have h1 := ((Real.hasDerivAt_exp t).hasDerivWithinAt (s := Set.Ici 0)).mul
      ((hco i t ht).sub_const c)
    exact h1.congr_deriv (by ring)
  -- `exp t * x t i` is monotone, hence all coordinates stay nonnegative
  have hmonoE : ∀ i, MonotoneOn (fun t => Real.exp t * (x t i - 0)) (Set.Ici 0) := fun i =>
    mono_of _ (fun t => Real.exp t * (m t i - 0)) 0 (hE 0 i) (fun t _ => by
      simp only [sub_zero]
      exact mul_nonneg (Real.exp_pos t).le (hm0 t i))
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := by
    intro t ht i
    have h1 := hmonoE i (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [Real.exp_zero, sub_zero, one_mul] at h1
    have h2 := hx0 i
    have h3 := Real.exp_pos t
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_pos h3 (neg_pos.mpr hneg)]
  -- the out-neighbour stays bounded
  have hbd : ∀ t, 0 ≤ t → x t k ≤ θ + x 0 k := by
    intro t ht
    have hanti := anti_of (fun t => Real.exp t * (x t k - θ))
      (fun t => Real.exp t * (m t k - θ)) 0 (hE θ k) (fun t ht' => by
        have h1 : m t k ≤ θ := by
          rw [hm t k]
          have h2 := sum_le G ε δ hδ hε1.le (x t) (hnn t ht') k
          exact max_le hθ.le (by linarith)
        exact mul_nonpos_iff.mpr (Or.inl ⟨(Real.exp_pos t).le, by linarith⟩))
    have h1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [Real.exp_zero, one_mul] at h1
    have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have h2 := hx0 k
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0:ℝ) ≤ x t k - θ)]
  -- the total activity is eventually at least `θ / (1 + δ)`
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast s.pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (n:ℝ) * (1 + δ) - δ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    nlinarith
  have hSd : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => ∑ i, x t i) (∑ i, (-x t i + m t i)) (Set.Ici 0) t := by
    intro t ht
    exact HasDerivWithinAt.fun_sum (fun i _ => hco i t ht)
  have hSlow : ∀ t, 0 ≤ t → (n:ℝ) * θ - a * (∑ i, x t i) ≤ ∑ i, (-x t i + m t i) := by
    intro t ht
    have h1 : ∀ i ∈ Finset.univ,
        δ * x t i + (θ - (1 + δ) * (∑ j, x t j)) ≤ -x t i + m t i := by
      intro i _
      have h2 := sum_ge G ε δ hδ hε (x t) (hnn t ht) i
      have h3 : (∑ j, weight G ε δ i j * x t j) + θ ≤ m t i := by
        rw [hm t i]
        exact le_max_right _ _
      linarith
    have h4 : ∑ i : Fin n, (δ * x t i + (θ - (1 + δ) * (∑ j, x t j)))
        = (n:ℝ) * θ - a * (∑ i, x t i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ha]
      ring
    rw [← h4]
    exact Finset.sum_le_sum h1
  have hg : MonotoneOn (fun t => Real.exp (a * t) * (a * (∑ i, x t i) - (n:ℝ) * θ))
      (Set.Ici 0) := by
    apply mono_of _ (fun t => Real.exp (a * t) * a * (a * (∑ i, x t i) - (n:ℝ) * θ)
      + Real.exp (a * t) * (a * ∑ i, (-x t i + m t i))) 0
    · intro t ht
      have h0 : HasDerivAt (fun t : ℝ => a * t) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have h1 := (h0.exp.hasDerivWithinAt (s := Set.Ici 0)).mul
        (((hSd t ht).const_mul a).sub_const ((n:ℝ) * θ))
      exact h1
    · intro t ht
      have h1 := hSlow t ht
      have h2 : Real.exp (a * t) * a * (a * (∑ i, x t i) - (n:ℝ) * θ)
          + Real.exp (a * t) * (a * ∑ i, (-x t i + m t i))
          = Real.exp (a * t) * a * ((a * (∑ i, x t i) - (n:ℝ) * θ)
            + ∑ i, (-x t i + m t i)) := by ring
      rw [h2]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le ha0.le) (by linarith)
  have hev : ∃ t0, 0 ≤ t0 ∧ ∀ t, t0 ≤ t → θ ≤ (1 + δ) * (∑ i, x t i) := by
    have hden : 0 < δ * θ * a := mul_pos (mul_pos hδ hθ) ha0
    refine ⟨|(1 + δ) * (a * (∑ i, x 0 i) - (n:ℝ) * θ)| / (δ * θ * a),
      div_nonneg (abs_nonneg _) hden.le, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := le_trans (div_nonneg (abs_nonneg _) hden.le) ht
    have h1 := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    by_contra hneg
    push_neg at hneg
    have h2 : (1 + δ) * (a * (∑ i, x t i) - (n:ℝ) * θ) < -(δ * θ) := by
      have h2a : a * ((1 + δ) * (∑ i, x t i)) < a * θ := mul_lt_mul_of_pos_left hneg ha0
      have h2b : a * θ - (n:ℝ) * (1 + δ) * θ = -(δ * θ) := by
        rw [ha]
        ring
      nlinarith
    have h3 : a * t + 1 ≤ Real.exp (a * t) := Real.add_one_le_exp _
    have h4 : |(1 + δ) * (a * (∑ i, x 0 i) - (n:ℝ) * θ)| ≤ t * (δ * θ * a) :=
      (div_le_iff₀ hden).mp ht
    have h5 := neg_abs_le ((1 + δ) * (a * (∑ i, x 0 i) - (n:ℝ) * θ))
    have he := Real.exp_pos (a * t)
    have h6 : (1 + δ) * (a * (∑ i, x 0 i) - (n:ℝ) * θ)
        ≤ Real.exp (a * t) * ((1 + δ) * (a * (∑ i, x t i) - (n:ℝ) * θ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 + δ)
      nlinarith
    have h7 : Real.exp (a * t) * ((1 + δ) * (a * (∑ i, x t i) - (n:ℝ) * θ))
        < Real.exp (a * t) * (-(δ * θ)) := mul_lt_mul_of_pos_left h2 he
    have h8 : Real.exp (a * t) * (-(δ * θ)) ≤ (a * t + 1) * (-(δ * θ)) := by
      nlinarith [mul_pos hδ hθ]
    nlinarith
  obtain ⟨t0, ht0, hS0⟩ := hev
  -- either the source is silent for ever, or it is positive from some time on
  by_cases hpos : ∃ t1, 0 ≤ t1 ∧ 0 < x t1 s
  swap
  · push_neg at hpos
    have h0 : ∀ t, 0 ≤ t → x t s = 0 := fun t ht => le_antisymm (hpos t ht) (hnn t ht s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (h0 t ht).symm
  obtain ⟨t1, ht1, hx1⟩ := hpos
  have hposs : ∀ t, t1 ≤ t → 0 < x t s := by
    intro t ht
    have h1 := hmonoE s (Set.mem_Ici.mpr ht1) (Set.mem_Ici.mpr (le_trans ht1 ht)) ht
    simp only [sub_zero] at h1
    have h3 := Real.exp_pos t
    have h4 := Real.exp_pos t1
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_pos h4 hx1, mul_nonneg h3.le (neg_nonneg.mpr hneg)]
  -- the Lyapunov function `log (x_s) - x_k / x_s + ε t` is antitone from `t2` on
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = max t0 t1 := ⟨_, rfl⟩
  have h02 : t0 ≤ t2 := by
    rw [ht2]
    exact le_max_left _ _
  have h12 : t1 ≤ t2 := by
    rw [ht2]
    exact le_max_right _ _
  have h0t2 : 0 ≤ t2 := le_trans ht0 h02
  have hanti : AntitoneOn (fun t => Real.log (x t s) - x t k / x t s + ε * t) (Set.Ici t2) := by
    apply anti_of _ (fun t => (-x t s + m t s) / x t s
      - ((-x t k + m t k) * x t s - x t k * (-x t s + m t s)) / x t s ^ 2 + ε) t2
    · intro t ht
      have ht' : 0 ≤ t := le_trans h0t2 ht
      have hp : x t s ≠ 0 := ne_of_gt (hposs t (le_trans h12 ht))
      have hs' := hco s t ht'
      have hk' := hco k t ht'
      have hlog := hs'.log hp
      have hdiv := hk'.div hs' hp
      have hlin : HasDerivWithinAt (fun t : ℝ => ε * t) ε (Set.Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt (s := Set.Ici 0)
      exact ((hlog.sub hdiv).add hlin).mono (Set.Ici_subset_Ici.mpr h0t2)
    · intro t ht
      have ht' : 0 ≤ t := le_trans h0t2 ht
      have e1 := sum_src G ε δ s hs1 (x t)
      have e2 := sum_k G ε δ hδ hε s k hks hsk (x t) (hnn t ht')
      have e3 := hS0 t (le_trans h02 ht)
      have e4 : (∑ j, weight G ε δ k j * x t j) + θ ≤ m t k := by
        rw [hm t k]
        exact le_max_right _ _
      exact key_ineq ε δ (x t s) (x t k) (m t s) (m t k)
        ((∑ j, weight G ε δ s j * x t j) + θ) hε1 (hposs t (le_trans h12 ht)) (hnn t ht' k)
        (hm t s) (hm0 t k) (by linarith) (by linarith)
  -- conclusion
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.log (x t2 s) - x t2 k / x t2 s + ε * t2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = θ + x 0 k := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    linarith [hx0 k]
  refine ⟨max t2 ((C + M / η - Real.log η) / ε + 1), fun t ht => ?_⟩
  have h2t : t2 ≤ t := le_trans (le_max_left _ _) ht
  have h3t : (C + M / η - Real.log η) / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht' : 0 ≤ t := le_trans h0t2 h2t
  have hp := hposs t (le_trans h12 h2t)
  rw [Real.dist_eq, sub_zero, abs_of_pos hp]
  by_contra hneg
  push_neg at hneg
  have hV := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h2t) h2t
  simp only [] at hV
  rw [← hC] at hV
  have h1 : Real.log η ≤ Real.log (x t s) := Real.log_le_log hη hneg
  have h2 : x t k / x t s ≤ M / η := by
    rw [div_le_div_iff₀ hp hη]
    have hk1 : x t k ≤ M := by
      rw [hM]
      exact hbd t ht'
    nlinarith [hnn t ht' k]
  have h3 : (C + M / η - Real.log η) / ε < t := by linarith
  rw [div_lt_iff₀ hε] at h3
  linarith

end OMA_H_Src

theorem OMA.solution : type_of% @OMA.S_ctln_proper_sources_die.main := @OMA_H_Src.main'
