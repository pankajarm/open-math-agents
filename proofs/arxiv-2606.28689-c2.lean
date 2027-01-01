import OMAStatements.S_arxiv_2606_28689_c2
import Mathlib

namespace K0AdS

open Filter Topology OMA.S_arxiv_2606_28689_c2

variable {n : ℕ}

lemma amb_comm (x y : Fin (n + 2) → ℝ) : amb x y = amb y x := by
  unfold amb; congr 1; ext i; ring

lemma amb_add_right (x y z : Fin (n + 2) → ℝ) : amb x (y + z) = amb x y + amb x z := by
  unfold amb; rw [← Finset.sum_add_distrib]; congr 1; ext i; simp only [Pi.add_apply]; ring

lemma amb_smul_right (x y : Fin (n + 2) → ℝ) (c : ℝ) : amb x (c • y) = c * amb x y := by
  unfold amb; rw [Finset.mul_sum]; congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma amb_neg_neg (x : Fin (n + 2) → ℝ) : amb (-x) (-x) = amb x x := by
  unfold amb; congr 1; ext i; simp only [Pi.neg_apply]; ring

lemma amb_zero_left (w : Fin (n + 2) → ℝ) : amb 0 w = 0 := by
  simp [amb]

lemma amb_line (p q : Fin (n + 2) → ℝ) (s : ℝ) :
    amb (p - s • q) (p - s • q) = amb p p - 2 * s * amb p q + s ^ 2 * amb q q := by
  unfold amb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1; ext i; ring

lemma sgn_ne_zero (i : Fin (n + 2)) : sgn i ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

lemma amb_nondeg (z : Fin (n + 2) → ℝ) (h : ∀ w, amb z w = 0) : z = 0 := by
  ext i
  have := h (Pi.single i 1)
  unfold amb at this
  rw [Finset.sum_eq_single i] at this
  · simp only [Pi.single_eq_same, mul_one] at this
    simpa [sgn_ne_zero i] using this
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma amb_hasDerivAt {γ δ : ℝ → Fin (n + 2) → ℝ} {a b : Fin (n + 2) → ℝ} {s : ℝ}
    (h1 : HasDerivAt γ a s) (h2 : HasDerivAt δ b s) :
    HasDerivAt (fun t => amb (γ t) (δ t)) (amb a (δ s) + amb (γ s) b) s := by
  unfold amb
  have key : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))),
      HasDerivAt (fun t => sgn i * (γ t i * δ t i)) (sgn i * (a i * δ s i + γ s i * b i)) s := by
    intro i _
    exact (((hasDerivAt_pi.1 h1 i).mul (hasDerivAt_pi.1 h2 i))).const_mul (sgn i)
  refine (HasDerivAt.fun_sum key).congr_deriv ?_
  rw [← Finset.sum_add_distrib]; congr 1; ext i; ring

lemma dir_smul_pos (x : Fin (n + 2) → ℝ) {c : ℝ} (hc : 0 < c) : dir (c • x) = dir x := by
  unfold dir
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · congr 1; field_simp

lemma dir_neg (x : Fin (n + 2) → ℝ) : dir (-x) = -dir x := by
  unfold dir; rw [norm_neg, smul_neg]

lemma line_returns (p v : Fin (n + 2) → ℝ) (hv : v ≠ 0) :
    Tendsto (fun s : ℝ => ‖p + s • v‖) atTop atTop ∧
      Tendsto (fun s : ℝ => dir (p + s • v)) atTop (𝓝 (dir v)) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  constructor
  · have hlow : ∀ s : ℝ, 0 ≤ s → s * ‖v‖ - ‖p‖ ≤ ‖p + s • v‖ := by
      intro s hs
      have h1 : ‖s • v‖ ≤ ‖p + s • v‖ + ‖p‖ := by
        have := norm_sub_le (p + s • v) p
        simpa using this
      rw [norm_smul, Real.norm_of_nonneg hs] at h1
      linarith
    have ht : Tendsto (fun s : ℝ => s * ‖v‖ - ‖p‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hnv)
    exact tendsto_atTop_mono' atTop
      (Filter.eventually_atTop.2 ⟨0, fun s hs => hlow s hs⟩) ht
  · have hc : ContinuousAt (fun x : Fin (n + 2) → ℝ => ‖x‖⁻¹ • x) v :=
      ContinuousAt.smul (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv))
        (continuousAt_id : ContinuousAt (fun x : Fin (n + 2) → ℝ => x) v)
    have hlim : Tendsto (fun s : ℝ => s⁻¹ • p + v) atTop (𝓝 v) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const p).add_const v
      simpa using this
    have h2 := hc.tendsto.comp hlim
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Function.comp]
    have : p + s • v = s • (s⁻¹ • p + v) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [this, dir_smul_pos _ hs]
    rfl

lemma line_ends (p v : Fin (n + 2) → ℝ) (hv : v ≠ 0) :
    Leaves (fun s => p + s • v) (-v) ∧ Returns (fun s => p + s • v) v := by
  obtain ⟨h1, h2⟩ := line_returns p v hv
  obtain ⟨h3, h4⟩ := line_returns p (-v) (neg_ne_zero.2 hv)
  have e : (fun s : ℝ => p + s • v) = (fun t : ℝ => p + t • (-v)) ∘ (fun s => -s) := by
    ext s i; simp
  refine ⟨⟨?_, ?_⟩, ⟨h1, h2⟩⟩
  · rw [e]; exact h3.comp tendsto_neg_atBot_atTop
  · rw [e]; exact h4.comp tendsto_neg_atBot_atTop

lemma geodesic_line {γ γ' γ'' : ℝ → Fin (n + 2) → ℝ} (h : IsNullGeodesic γ γ' γ'') :
    ∀ s, γ s = γ 0 + s • γ' 0 := by
  obtain ⟨hd1, hd2, hQ, hN, _, hG⟩ := h
  -- ⟪γ, γ'⟫ = 0
  have h1 : ∀ s, amb (γ s) (γ' s) = 0 := by
    intro s
    have hd := amb_hasDerivAt (hd1 s) (hd1 s)
    have hfun : (fun t => amb (γ t) (γ t)) = fun _ => (-1 : ℝ) := funext hQ
    rw [hfun] at hd
    have := hd.unique (hasDerivAt_const s (-1 : ℝ))
    rw [amb_comm (γ' s)] at this
    linarith
  -- ⟪γ, γ''⟫ = 0
  have h2 : ∀ s, amb (γ s) (γ'' s) = 0 := by
    intro s
    have hd := amb_hasDerivAt (hd1 s) (hd2 s)
    have hfun : (fun t => amb (γ t) (γ' t)) = fun _ => (0 : ℝ) := funext h1
    rw [hfun] at hd
    have := hd.unique (hasDerivAt_const s (0 : ℝ))
    rw [hN s] at this
    linarith
  -- γ'' = 0
  have h3 : ∀ s, γ'' s = 0 := by
    intro s
    apply amb_nondeg
    intro w
    set c := amb (γ s) w
    have hw : amb (γ s) (w + c • γ s) = 0 := by
      rw [amb_add_right, amb_smul_right, hQ s]; ring
    have e1 := hG s _ hw
    rw [amb_add_right, amb_smul_right, amb_comm (γ'' s) (γ s), h2 s] at e1
    linarith
  -- γ' is constant
  have h4 : ∀ s, γ' s = γ' 0 := by
    intro s
    have hdiff : Differentiable ℝ γ' := fun t => (hd2 t).differentiableAt
    have hder : ∀ t, deriv γ' t = 0 := fun t => by rw [(hd2 t).deriv, h3 t]
    exact is_const_of_deriv_eq_zero hdiff hder s 0
  -- γ is affine
  intro s
  let g : ℝ → Fin (n + 2) → ℝ := fun t => γ t - t • γ' 0
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have := (hd1 t).sub ((hasDerivAt_id' t).smul_const (γ' 0))
    rw [h4 t, one_smul, sub_self] at this
    exact this
  have hgc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) s 0
  simp only [g, zero_smul, sub_zero] at hgc
  rw [← hgc]; abel

lemma sum_fin2 (f : Fin (n + 2) → ℝ) (hf : ∀ i : Fin n, f i.succ.succ = 0) :
    ∑ i, f i = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hf]

end K0AdS

open K0AdS in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689_c2.main := by
  intro n
  have part1 : ∀ γ γ' γ'' : ℝ → Fin (n + 2) → ℝ, OMA.S_arxiv_2606_28689_c2.IsNullGeodesic γ γ' γ'' →
      (∀ s, γ s = γ 0 + s • γ' 0) ∧ OMA.S_arxiv_2606_28689_c2.amb (γ' 0) (γ' 0) = 0 ∧
        γ' 0 ≠ 0 ∧ OMA.S_arxiv_2606_28689_c2.Leaves γ (-γ' 0) ∧
        OMA.S_arxiv_2606_28689_c2.Returns γ (γ' 0) := by
    intro γ γ' γ'' h
    have hl := geodesic_line h
    have hfun : γ = fun s => γ 0 + s • γ' 0 := funext hl
    obtain ⟨hL, hR⟩ := line_ends (γ 0) (γ' 0) (h.2.2.2.2.1 0)
    refine ⟨hl, h.2.2.2.1 0, h.2.2.2.2.1 0, ?_, ?_⟩
    · rw [hfun]; exact hL
    · rw [hfun]; exact hR
  refine ⟨part1, ?_, ?_⟩
  · intro q _ _ γ γ' γ'' h hq
    obtain ⟨_, _, _, hL, hR⟩ := part1 γ γ' γ'' h
    refine ⟨hR.1, ?_⟩
    have e : OMA.S_arxiv_2606_28689_c2.dir (-γ' 0) = OMA.S_arxiv_2606_28689_c2.dir q :=
      tendsto_nhds_unique hL.2 hq.2
    have : OMA.S_arxiv_2606_28689_c2.dir (γ' 0) = OMA.S_arxiv_2606_28689_c2.dir (-q) := by
      rw [dir_neg q, ← e, dir_neg, neg_neg]
    rw [← this]; exact hR.2
  · intro q hq0 hqq
    -- the timelike part of `q` is nonzero
    have hr : 0 < q 0 ^ 2 + q 1 ^ 2 := by
      by_contra hneg
      have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      apply hq0
      have hsq : ∑ i, q i ^ 2 = 0 := by
        rw [← hqq]; unfold OMA.S_arxiv_2606_28689_c2.amb
        congr 1; ext i
        by_cases hi : (i : ℕ) < 2
        · have : q i = 0 := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · have : i = 0 := Fin.ext (by simpa using h)
              rw [this, h0]
            · have : i = 1 := Fin.ext (by simpa using h)
              rw [this, h1]
          rw [this]; ring
        · simp [OMA.S_arxiv_2606_28689_c2.sgn, hi]; ring
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (q j))).1 hsq i
        (Finset.mem_univ i)
      simpa using this
    set r := q 0 ^ 2 + q 1 ^ 2
    set k := (Real.sqrt r)⁻¹
    have hk : k ^ 2 * r = 1 := by
      simp only [k, inv_pow, Real.sq_sqrt hr.le]; field_simp
    let p : Fin (n + 2) → ℝ := fun i => if i = 0 then -(k * q 1) else if i = 1 then k * q 0 else 0
    have hp0 : p 0 = -(k * q 1) := by simp [p]
    have hp1 : p 1 = k * q 0 := by simp [p]
    have hps : ∀ i : Fin n, p i.succ.succ = 0 := by
      intro i; simp [p, Fin.succ_ne_zero, Fin.succ_succ_ne_one]
    have hs0 : OMA.S_arxiv_2606_28689_c2.sgn (0 : Fin (n + 2)) = -1 := by
      simp [OMA.S_arxiv_2606_28689_c2.sgn]
    have hs1 : OMA.S_arxiv_2606_28689_c2.sgn (1 : Fin (n + 2)) = -1 := by
      simp [OMA.S_arxiv_2606_28689_c2.sgn]
    have hpq : OMA.S_arxiv_2606_28689_c2.amb p q = 0 := by
      unfold OMA.S_arxiv_2606_28689_c2.amb
      rw [sum_fin2 _ (fun i => by rw [hps i]; ring), hp0, hp1, hs0, hs1]; ring
    have hpp : OMA.S_arxiv_2606_28689_c2.amb p p = -1 := by
      unfold OMA.S_arxiv_2606_28689_c2.amb
      rw [sum_fin2 _ (fun i => by rw [hps i]; ring), hp0, hp1, hs0, hs1]
      have : k ^ 2 * r = 1 := hk
      simp only [r] at this
      nlinarith [this]
    refine ⟨fun s => p - s • q, fun _ => -q, fun _ => 0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s
      have := ((hasDerivAt_id' s).smul_const q).const_sub p
      simpa using this
    · intro s; exact hasDerivAt_const s (-q)
    · intro s; simp only; rw [amb_line, hpp, hpq, hqq]; ring
    · intro s; simp only; rw [amb_neg_neg, hqq]
    · intro s; exact neg_ne_zero.2 hq0
    · intro s w _; exact amb_zero_left w
    · obtain ⟨hL, _⟩ := line_ends p (-q) (neg_ne_zero.2 hq0)
      have e : (fun s : ℝ => p - s • q) = fun s => p + s • (-q) := by
        ext s i; simp [sub_eq_add_neg]
      rw [e]; simpa using hL
