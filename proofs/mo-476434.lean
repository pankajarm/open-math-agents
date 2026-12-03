import OMAStatements.S_mo_476434
import Mathlib

namespace OMA.P476434

theorem chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {f : X → ℝ}
    (hs : Convex ℝ s) {δ B : ℝ} (h : OMA.S_mo_476434.scaleBound s f δ B)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) (hn : dist x y ≤ (n + 1 : ℝ) * δ) :
    dist (f x) (f y) ≤ (n + 1 : ℝ) * B := by
  set m : ℝ := (n + 1 : ℝ) with hm
  have hm0 : 0 < m := by positivity
  let p : ℕ → X := fun i => x + ((i : ℝ) / m) • (y - x)
  have hp : ∀ i : ℕ, i ≤ n + 1 → p i ∈ s := by
    intro i hi
    have h1 : (0 : ℝ) ≤ (i : ℝ) / m := by positivity
    have h2 : (i : ℝ) / m ≤ 1 := by
      rw [div_le_one hm0]; rw [hm]; exact_mod_cast hi
    have := hs.add_smul_sub_mem hx hy ⟨h1, h2⟩
    simpa [p] using this
  have hstep : ∀ i : ℕ, dist (p i) (p (i + 1)) ≤ δ := by
    intro i
    have : p i - p (i + 1) = -((1 / m) • (y - x)) := by
      simp only [p]; push_cast
      rw [add_div, add_smul]; simp [one_div]
    rw [dist_eq_norm, this, norm_neg, norm_smul, ← dist_eq_norm, dist_comm y x,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_le_iff₀ hm0]; linarith
  have key : ∀ i : ℕ, i ≤ n + 1 → dist (f x) (f (p i)) ≤ (i : ℝ) * B := by
    intro i
    induction i with
    | zero => intro _; simp [p]
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have h3 := h (p i) (hp i (by omega)) (p (i + 1)) (hp (i+1) hi) (hstep i)
      calc dist (f x) (f (p (i+1))) ≤ dist (f x) (f (p i)) + dist (f (p i)) (f (p (i+1))) :=
            dist_triangle _ _ _
        _ ≤ (i : ℝ) * B + B := by linarith
        _ = ((i + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have := key (n + 1) le_rfl
  have hpn : p (n + 1) = y := by
    simp only [p]; rw [show ((n + 1 : ℕ) : ℝ) / m = 1 by rw [hm]; push_cast; field_simp]
    simp
  rw [hpn] at this; rw [hm]; push_cast at this; exact this

theorem lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {f : X → ℝ}
    (hs : Convex ℝ s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε > (0 : ℝ), ∃ δ, 0 < δ ∧ δ < ε ∧ OMA.S_mo_476434.scaleBound s f δ (K * δ))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : dist (f x) (f y) ≤ K * dist x y := by
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨δ, hδ0, hδη, hδ⟩ := h (η / (2 * (K + 1))) (by positivity)
  set d := dist x y
  set n : ℕ := ⌈d / δ⌉₊
  have hn1 : d / δ ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < d / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd : d ≤ (n + 1 : ℝ) * δ := by
    rw [div_le_iff₀ hδ0] at hn1; nlinarith
  have := chain hs hδ hx hy n hd
  have h4 : (n + 1 : ℝ) * δ ≤ d + 2 * δ := by
    have : (n : ℝ) * δ < d + δ := by
      have := mul_lt_mul_of_pos_right hn2 hδ0
      rwa [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at this
    nlinarith
  have h5 : K * (2 * δ) ≤ η := by
    have : 2 * δ * (K + 1) ≤ η := by
      rw [lt_div_iff₀ (by positivity)] at hδη; nlinarith
    nlinarith
  calc dist (f x) (f y) ≤ (n + 1 : ℝ) * (K * δ) := this
    _ = K * ((n + 1 : ℝ) * δ) := by ring
    _ ≤ K * (d + 2 * δ) := mul_le_mul_of_nonneg_left h4 hK
    _ ≤ K * d + η := by nlinarith

end OMA.P476434

open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro h x hx y hy
      have hle : ∀ K > (0 : ℝ), dist (f x) (f y) ≤ K * dist x y := by
        intro K hK
        apply OMA.P476434.lip hs hK.le _ hx hy
        intro ε hε
        obtain ⟨ε', hε', h'⟩ := h K hK
        refine ⟨min ε ε' / 2, by positivity, by
          have := min_le_left ε ε'; linarith [lt_min hε hε'], h' _ (by positivity) ?_⟩
        have := min_le_right ε ε'; linarith [lt_min hε hε']
      have h0 : dist (f x) (f y) ≤ 0 := by
        by_cases hd : dist x y = 0
        · simpa [hd] using hle 1 one_pos
        · have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
          apply le_of_forall_pos_le_add
          intro η hη
          have := hle (η / dist x y) (by positivity)
          rw [div_mul_cancel₀ _ hd] at this; linarith
      have := dist_le_zero.mp h0
      exact this
    · intro h K hK
      refine ⟨1, one_pos, fun δ hδ _ x hx y hy _ => ?_⟩
      rw [h x hx y hy, dist_self]; positivity
  · constructor
    · rintro h ⟨K0, hK0⟩
      obtain ⟨ε, hε, h'⟩ := h ((K0 : ℝ) + 1) (by positivity)
      apply h' (ε / 2) (by positivity) (by linarith)
      intro x hx y hy hxy
      have := hK0.dist_le_mul x hx y hy
      have hK : (0 : ℝ) ≤ K0 := K0.2
      nlinarith [dist_nonneg (x := x) (y := y)]
    · intro h
      by_contra hc
      simp only [not_forall, not_exists, exists_prop] at hc
      obtain ⟨K, hK, hc⟩ := hc
      apply h
      refine ⟨⟨K, hK.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      apply OMA.P476434.lip hs hK.le _ hx hy
      intro ε hε
      by_contra hn
      apply hc ε
      refine ⟨hε, fun δ hδ0 hδε hδ => hn ⟨δ, hδ0, hδε, hδ⟩⟩


