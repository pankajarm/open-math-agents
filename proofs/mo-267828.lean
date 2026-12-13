import OMAStatements.S_mo_267828
import Mathlib

-- Credit: @pankajarm

theorem x213w8_part1 (E : Type) [AddCommGroup E] [Module ℝ E] (Ω : Set E) (K : E → ℝ)
    (hΩ : Convex ℝ Ω) (hK : ∀ x ∈ Ω, 0 < K x)
    (hc : ConcaveOn ℝ Ω (fun x => Real.log (K x))) (c : ℝ) : Convex ℝ {x ∈ Ω | c ≤ K x} := by
  rcases le_or_gt c 0 with h | h
  · have : {x ∈ Ω | c ≤ K x} = Ω := by
      ext x; constructor
      · exact fun hx => hx.1
      · exact fun hx => ⟨hx, h.trans (hK x hx).le⟩
    rw [this]; exact hΩ
  · have : {x ∈ Ω | c ≤ K x} = {x ∈ Ω | Real.log c ≤ Real.log (K x)} := by
      ext x; constructor
      · rintro ⟨hx, hcx⟩; exact ⟨hx, Real.log_le_log h hcx⟩
      · rintro ⟨hx, hcx⟩; exact ⟨hx, (Real.log_le_log_iff h (hK x hx)).1 hcx⟩
    rw [this]; exact hc.convex_ge _

theorem x213w8_part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) (t : ℝ)
    (ht : 0 < t) :
    let H : E × E → ℝ := fun p =>
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (4 * t))
    ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) ∧
      (∀ c : ℝ, Convex ℝ {p : E × E | c ≤ H p}) ∧
      (∀ (y : E) (c : ℝ), Convex ℝ {x : E | c ≤ H (x, y)}) := by
  intro H
  have hA : 0 < (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hHpos : ∀ p, 0 < H p := fun p => mul_pos hA (Real.exp_pos _)
  have hsq : ConvexOn ℝ Set.univ (fun v : E => ‖v‖ ^ 2) := by
    have := (convexOn_norm (E := E) convex_univ).pow (fun _ _ => norm_nonneg _) 2
    simpa [Pi.pow_def] using this
  have hsq2 : ConvexOn ℝ Set.univ (fun p : E × E => ‖p.1 - p.2‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := hsq.2 (Set.mem_univ (x.1 - x.2)) (Set.mem_univ (y.1 - y.2)) ha hb hab
    have e : (a • x + b • y).1 - (a • x + b • y).2 = a • (x.1 - x.2) + b • (y.1 - y.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]; abel
    simpa only [e] using this
  have hsq3 : ConvexOn ℝ Set.univ (fun p : E × E => (1 / (4 * t)) • ‖p.1 - p.2‖ ^ 2) :=
    hsq2.smul (by positivity)
  have hcc : ConcaveOn ℝ Set.univ
      (fun p : E × E => Real.log ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) +
        -((1 / (4 * t)) • ‖p.1 - p.2‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := hsq3.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have hab' : b = 1 - a := by linarith
    subst hab'
    nlinarith
  have hlog : (fun p => Real.log (H p)) = (fun p : E × E => Real.log ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) +
        -((1 / (4 * t)) • ‖p.1 - p.2‖ ^ 2)) := by
    funext p
    simp only [H]
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, smul_eq_mul]
    ring
  have h1 : ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) := by rw [hlog]; exact hcc
  have h2 : ∀ c : ℝ, Convex ℝ {p : E × E | c ≤ H p} := by
    intro c
    have := x213w8_part1 (E × E) Set.univ H convex_univ (fun p _ => hHpos p) h1 c
    simpa using this
  refine ⟨h1, h2, ?_⟩
  intro y c x hx z hz a b ha hb hab
  have := h2 c (x := (x, y)) hx (y := (z, y)) hz ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at this ⊢
  rwa [Convex.combo_self hab] at this

theorem OMA.solution : type_of% @OMA.S_mo_267828.main :=
  ⟨fun E _ _ Ω K hΩ hK hc c => x213w8_part1 E Ω K hΩ hK hc c,
   fun E _ _ d t ht => x213w8_part2 E d t ht⟩
