import OMAStatements.S_arxiv_2610_36841_c2
import Mathlib

namespace Ke0Spray

open OMA.S_arxiv_2610_36841_c2 Set

lemma const_on {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a b, f' x = 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x = f y := by
    intro x hx y hy hxy
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => hd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hc0 := h0 c ⟨lt_of_le_of_lt hx.1 hc1.1, lt_of_lt_of_le hc1.2 hy.2⟩
    rw [hc0, eq_comm, div_eq_zero_iff] at hc2
    rcases hc2 with h | h
    · linarith
    · exact absurd h (by linarith)
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact key x hx y hy h
  · rw [h]
  · exact (key y hy x hx h).symm

lemma eq_near {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h : ∀ x ∈ U, f x = g x) :
    ∀ k : ℕ, ∀ x ∈ U, iteratedDeriv k f x = iteratedDeriv k g x := by
  intro k
  induction k with
  | zero => intro x hx; simpa using h x hx
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds hx] with y hy using ih y hy

lemma quad_derivs (a b : ℝ) :
    iteratedDeriv 1 (fun s : ℝ => a * s ^ 2 + b) = (fun s => 2 * a * s) ∧
    iteratedDeriv 2 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 2 * a) ∧
    iteratedDeriv 3 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 0) ∧
    iteratedDeriv 4 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 0) := by
  have e1 : iteratedDeriv 1 (fun s : ℝ => a * s ^ 2 + b) = (fun s => 2 * a * s) := by
    rw [iteratedDeriv_one]; funext s
    rw [(((hasDerivAt_pow 2 s).const_mul a).add_const b).deriv]; push_cast; ring
  have e2 : iteratedDeriv 2 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 2 * a) := by
    rw [iteratedDeriv_succ, e1]; funext s
    rw [((hasDerivAt_id' s).const_mul (2 * a)).deriv]; ring
  have e3 : iteratedDeriv 3 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 0) := by
    rw [iteratedDeriv_succ, e2]; funext s; simp
  have e4 : iteratedDeriv 4 (fun s : ℝ => a * s ^ 2 + b) = (fun _ => 0) := by
    rw [iteratedDeriv_succ, e3]; funext s; simp
  exact ⟨e1, e2, e3, e4⟩

lemma forward (n : ℕ) (r : ℝ) (g : ℝ → ℝ) (hr : 0 < r) (hg : ContDiff ℝ 4 g)
    (h : ∀ s ∈ Ioo (-Real.sqrt r) (Real.sqrt r), lhs n r g s = 0) :
    ∃ a b : ℝ, ∀ s ∈ Icc (-Real.sqrt r) (Real.sqrt r), g s = a * s ^ 2 + b := by
  set q := Real.sqrt r with hqdef
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr.le
  have hq0 : 0 < q := Real.sqrt_pos.2 hr
  have pos : ∀ s ∈ Ioo (-q) q, 0 < r - s ^ 2 := by
    intro s hs; nlinarith [hs.1, hs.2]
  set D : ℕ → ℝ → ℝ := fun k => iteratedDeriv k g with hD
  have hdiff : ∀ k : ℕ, k < 4 → Differentiable ℝ (D k) := by
    intro k hk
    exact hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hder : ∀ k : ℕ, k < 4 → ∀ s, HasDerivAt (D k) (D (k + 1) s) s := by
    intro k hk s
    have := ((hdiff k hk) s).hasDerivAt
    simpa [hD, iteratedDeriv_succ] using this
  have hcont : ∀ k : ℕ, k < 4 → Continuous (D k) := fun k hk => (hdiff k hk).continuous
  have hD0 : D 0 = g := by simp [hD]
  -- the first integration: F = (r - s²) D3 + 3 (D1 - s D2)
  set F : ℝ → ℝ := fun s => (r - s ^ 2) * D 3 s + 3 * (D 1 s - s * D 2 s) with hF
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => r - s ^ 2) (-(2 * s)) s := by
    intro s
    have := (hasDerivAt_pow 2 s).const_sub r
    refine this.congr_deriv ?_; push_cast; ring
  have hFd : ∀ s, HasDerivAt F ((r - s ^ 2) * D 4 s - 5 * s * D 3 s) s := by
    intro s
    have := ((h1 s).mul (hder 3 (by norm_num) s)).add
      (((hder 1 (by norm_num) s).sub ((hasDerivAt_id' s).mul (hder 2 (by norm_num) s))).const_mul 3)
    refine this.congr_deriv ?_; ring
  have hFc : Continuous F := by
    have := hcont 3 (by norm_num); have := hcont 1 (by norm_num); have := hcont 2 (by norm_num)
    simp only [hF]; fun_prop
  set ψ : ℝ → ℝ := fun s => F s ^ 2 * (r - s ^ 2) ^ (n + 3) with hψ
  have hψd : ∀ s, HasDerivAt ψ (2 * F s * (r - s ^ 2) ^ (n + 2) * lhs n r g s) s := by
    intro s
    have := ((hFd s).pow 2).mul ((h1 s).pow (n + 3))
    refine this.congr_deriv ?_
    have e : n + 3 - 1 = n + 2 := by omega
    rw [e]; simp only [lhs, hF, hD, Pi.pow_apply]; push_cast; ring
  have hψ0 : ∀ s ∈ Icc (-q) q, ψ s = ψ q := by
    intro s hs
    refine const_on (f' := fun s => 2 * F s * (r - s ^ 2) ^ (n + 2) * lhs n r g s)
      (by simp only [hψ]; fun_prop) (fun x _ => hψd x) (fun x hx => by simp [h x hx]) s hs q
      ⟨by linarith, le_rfl⟩
  have hψq : ψ q = 0 := by simp [hψ, hq2]
  have hF0 : ∀ s ∈ Ioo (-q) q, F s = 0 := by
    intro s hs
    have := hψ0 s (Ioo_subset_Icc_self hs)
    rw [hψq] at this
    simp only [hψ] at this
    have hp := pow_pos (pos s hs) (n + 3)
    have : F s ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' hp.ne'
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  -- the second integration: K = D1 - s D2
  set K : ℝ → ℝ := fun s => D 1 s - s * D 2 s with hK
  have hKd : ∀ s, HasDerivAt K (-(s * D 3 s)) s := by
    intro s
    have := (hder 1 (by norm_num) s).sub ((hasDerivAt_id' s).mul (hder 2 (by norm_num) s))
    refine this.congr_deriv ?_; ring
  set χ : ℝ → ℝ := fun s => K s ^ 2 * (r - s ^ 2) ^ 3 with hχ
  have hχd : ∀ s, HasDerivAt χ (-(2 * s * K s * (r - s ^ 2) ^ 2 * F s)) s := by
    intro s
    have := ((hKd s).pow 2).mul ((h1 s).pow 3)
    refine this.congr_deriv ?_
    simp only [hF, hK, Pi.pow_apply]; push_cast; ring
  have hKc : Continuous K := by
    have := hcont 1 (by norm_num); have := hcont 2 (by norm_num)
    simp only [hK]; fun_prop
  have hχ0 : ∀ s ∈ Icc (-q) q, χ s = χ q := by
    intro s hs
    refine const_on (f' := fun s => -(2 * s * K s * (r - s ^ 2) ^ 2 * F s))
      (by simp only [hχ]; fun_prop) (fun x _ => hχd x) (fun x hx => by simp [hF0 x hx]) s hs q
      ⟨by linarith, le_rfl⟩
  have hK0 : ∀ s ∈ Ioo (-q) q, K s = 0 := by
    intro s hs
    have := hχ0 s (Ioo_subset_Icc_self hs)
    simp only [hχ, hq2, sub_self] at this
    have hp := pos s hs
    have h2 : K s = 0 ∨ r - s ^ 2 = 0 := by simpa using this
    rcases h2 with h' | h'
    · exact h'
    · exact absurd h' hp.ne'
  have hD3 : ∀ s ∈ Ioo (-q) q, D 3 s = 0 := by
    intro s hs
    have e1 := hF0 s hs; have e2 := hK0 s hs
    simp only [hF, hK] at e1 e2
    have : (r - s ^ 2) * D 3 s = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (pos s hs).ne'
    · exact h'
  have h0mem : (0 : ℝ) ∈ Icc (-q) q := ⟨by linarith, hq0.le⟩
  have hD2 : ∀ s ∈ Icc (-q) q, D 2 s = D 2 0 := fun s hs =>
    const_on (f' := D 3) ((hcont 2 (by norm_num)).continuousOn)
      (fun x _ => hder 2 (by norm_num) x) hD3 s hs 0 h0mem
  set c := D 2 0
  set H : ℝ → ℝ := fun s => g s - c / 2 * s ^ 2 with hH
  have hHd : ∀ s, HasDerivAt H (D 1 s - c * s) s := by
    intro s
    have h0 := hder 0 (by norm_num) s
    rw [hD0] at h0
    have := h0.sub ((hasDerivAt_pow 2 s).const_mul (c / 2))
    refine this.congr_deriv ?_; push_cast; ring
  have hH0 : ∀ s ∈ Icc (-q) q, H s = H 0 := by
    intro s hs
    refine const_on (f' := fun s => D 1 s - c * s) ?_ (fun x _ => hHd x) ?_ s hs 0 h0mem
    · have := hcont 0 (by norm_num); rw [hD0] at this
      simp only [hH]; fun_prop
    · intro x hx
      have e := hK0 x hx
      simp only [hK] at e
      rw [hD2 x (Ioo_subset_Icc_self hx)] at e
      linarith
  refine ⟨c / 2, g 0, fun s hs => ?_⟩
  have := hH0 s hs
  simp only [hH] at this
  linarith

lemma backward (n : ℕ) (r : ℝ) (g : ℝ → ℝ) (a b : ℝ)
    (h : ∀ s ∈ Icc (-Real.sqrt r) (Real.sqrt r), g s = a * s ^ 2 + b) :
    ∀ s ∈ Ioo (-Real.sqrt r) (Real.sqrt r), lhs n r g s = 0 := by
  intro s hs
  have hU := eq_near (f := g) (g := fun s : ℝ => a * s ^ 2 + b) isOpen_Ioo
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  obtain ⟨e1, e2, e3, e4⟩ := quad_derivs a b
  simp only [lhs]
  rw [hU 1 s hs, hU 2 s hs, hU 3 s hs, hU 4 s hs, e1, e2, e3, e4]
  ring

end Ke0Spray

open OMA.S_arxiv_2610_36841_c2 Ke0Spray in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36841_c2.main := by
  intro n r g hr hg
  constructor
  · exact forward n r g hr hg
  · rintro ⟨a, b, h⟩
    exact backward n r g a b h
