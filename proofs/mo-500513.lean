import OMAStatements.S_mo_500513
import Mathlib
-- Credit: @pankajarm

open Topology

namespace OMA.X500513

open OMA.S_mo_500513

lemma nu_inj (t s : ℂ) (ht : t ≠ 1) (hs : s ≠ 1) (h : nu t = nu s) : t = s := by
  simp only [nu, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  by_cases h0 : t * (t - 1) = 0
  · have ht0 : t = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) ht
    have h0' : s * (s - 1) = 0 := h1 ▸ h0
    have hs0 : s = 0 := by
      rcases mul_eq_zero.mp h0' with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hs
    rw [ht0, hs0]
  · rw [h1] at h2
    have h0' : s * (s - 1) ≠ 0 := h1 ▸ h0
    exact mul_right_cancel₀ h0' h2

lemma sat_eq (Z : Set Y) :
    saturation Z = {p | p.1 ∈ nu '' (Subtype.val '' Z)} := by
  ext p
  simp only [saturation, shift, graph, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨t, ht, a, rfl⟩
    exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    refine ⟨t, ht, p.2 - t, ?_⟩
    ext <;> simp [h]

lemma range_eq : nu '' (Subtype.val '' (Set.univ : Set Y)) = Set.range nu := by
  ext x
  simp only [Set.image_univ, Set.mem_image, Set.mem_range, Subtype.range_coe_subtype,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    by_cases ht : t = 1
    · refine ⟨0, by norm_num, ?_⟩
      subst ht; simp [nu]
    · exact ⟨t, ht, rfl⟩

lemma flip_sign (ε : ℂ) (W : Set Y) (f : Y → ℂ) (h : along ε W f) : along (-ε) W f := by
  intro t ht
  obtain ⟨U, hU, h01, htU, g, ⟨hgl, hgg⟩, hf⟩ := h t ht
  by_cases t0 : (t : ℂ) = 0
  · have h0U : (0 : ℂ) ∈ U := t0 ▸ htU
    have h1U : (1 : ℂ) ∈ U := h01.mp h0U
    let B0 := Metric.ball (0 : ℂ) (1 / 2)
    let B1 := Metric.ball (1 : ℂ) (1 / 2)
    have hdisj : ∀ s, s ∈ B0 → s ∉ B1 := by
      intro s h0 h1
      simp only [B0, B1, Metric.mem_ball] at h0 h1
      have := dist_triangle (0 : ℂ) s 1
      rw [dist_comm] at h0
      have h01 : dist (0 : ℂ) 1 = 1 := by simp [Complex.dist_eq]
      linarith
    have h0B0 : (0 : ℂ) ∈ B0 := Metric.mem_ball_self (by norm_num)
    have h1B1 : (1 : ℂ) ∈ B1 := Metric.mem_ball_self (by norm_num)
    classical
    refine ⟨U ∩ (B0 ∪ B1), hU.inter (Metric.isOpen_ball.union Metric.isOpen_ball),
      ⟨fun _ => ⟨h1U, Or.inr h1B1⟩, fun _ => ⟨h0U, Or.inl h0B0⟩⟩, ⟨htU, Or.inl (by rw [t0]; exact h0B0)⟩,
      fun s => if s ∈ B1 then -g s else g s, ⟨?_, ?_⟩, ?_⟩
    · intro s ⟨hsU, hsB⟩
      by_cases hs1 : s ∈ B1
      · filter_upwards [hgl s hsU, Metric.isOpen_ball.mem_nhds hs1] with s' h1 h2
        have h2' : s' ∈ B1 := h2
        simp [h1, h2', hs1]
      · have hs0 : s ∈ B0 := hsB.resolve_right hs1
        filter_upwards [hgl s hsU, Metric.isOpen_ball.mem_nhds hs0] with s' h1 h2
        simp [h1, hdisj s' h2, hs1]
    · intro _
      simp [hdisj 0 h0B0, h1B1, hgg h0U]
    · have hev : ∀ᶠ s in 𝓝 (t : ℂ), s ∈ B0 := Metric.isOpen_ball.mem_nhds (by rw [t0]; exact h0B0)
      filter_upwards [hf, (continuous_subtype_val.tendsto t).eventually hev] with s h1 h2
      simp [h1, hdisj _ h2]
  · refine ⟨U ∩ {0, 1}ᶜ, hU.inter (Set.Finite.isClosed (by simp)).isOpen_compl,
      ⟨fun h => absurd h.2 (by simp), fun h => absurd h.2 (by simp)⟩,
      ⟨htU, by simp [t0, t.2]⟩, g, ⟨fun s hs => hgl s hs.1, fun h => absurd h.2 (by simp)⟩, hf⟩

end OMA.X500513

open OMA.S_mo_500513 OMA.X500513 in
theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    have := congrArg Prod.snd h
    simpa [shift] using this
  · rintro p ⟨s, hs⟩
    have key : ∃ t : Y, nu t = p.1 := by
      by_cases h1 : s = 1
      · refine ⟨⟨0, by norm_num⟩, ?_⟩
        rw [← hs, h1]; simp [nu]
      · exact ⟨⟨s, h1⟩, hs⟩
    obtain ⟨t, ht⟩ := key
    refine ⟨t, ⟨p.2 - t, ?_⟩, ?_⟩
    · ext <;> simp [shift, graph, ht]
    · rintro t' ⟨a, ha⟩
      have := congrArg Prod.fst ha
      simp only [shift, graph] at this
      exact Subtype.ext (nu_inj _ _ t'.2 t.2 (this.trans ht.symm))
  · intro Z hZ
    rcases hZ with hZ | rfl
    · left
      exact ⟨nu '' (Subtype.val '' Z), (hZ.image _).image _, sat_eq Z⟩
    · right
      rw [sat_eq, range_eq]
  · refine ⟨fun _ => 1, ⟨fun t _ => Filter.Eventually.of_forall (fun _ => rfl), fun _ => by simp⟩,
      fun h => by simpa using congrFun h 0⟩
  · rintro g ⟨hl, hg⟩
    have hlc : IsLocallyConstant g :=
      (IsLocallyConstant.iff_eventually_eq g).mpr (fun x => hl x (Set.mem_univ x))
    have h10 : g 1 = g 0 := hlc.apply_eq_of_preconnectedSpace 1 0
    have h1 := hg (Set.mem_univ 0)
    have g0 : g 0 = 0 := by linear_combination (h1 - h10) / 2
    funext x
    rw [hlc.apply_eq_of_preconnectedSpace x 0, g0]; rfl
  · intro W _ f
    constructor
    · exact flip_sign 1 W f
    · intro h
      have := flip_sign (-1) W f h
      rwa [neg_neg] at this
