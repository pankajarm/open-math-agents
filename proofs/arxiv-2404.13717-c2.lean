import OMAStatements.S_arxiv_2404_13717_c2
import Mathlib

namespace Bifocus
open OMA.S_arxiv_2404_13717_c2 Filter Topology

private lemma comps {η : ℝ} {x : ℝ → Fin 4 → ℝ} (h : IsSolution η x) (t : ℝ) :
    HasDerivAt (fun s => x s 0) (x t 1) t ∧ HasDerivAt (fun s => x s 1) (x t 2) t ∧
    HasDerivAt (fun s => x s 2) (x t 3) t ∧
    HasDerivAt (fun s => x s 3) (-x t 0 + η * x t 2 + x t 0 ^ 2) t := by
  have := hasDerivAt_pi.1 (h t)
  exact ⟨by simpa [F] using this 0, by simpa [F] using this 1, by simpa [F] using this 2,
    by simpa [F] using this 3⟩

private lemma contH (η : ℝ) : Continuous (H η) := by unfold H; fun_prop

private lemma Hconst {η : ℝ} {x : ℝ → Fin 4 → ℝ} (h : IsSolution η x) (s t : ℝ) :
    H η (x s) = H η (x t) := by
  have hd : ∀ t, HasDerivAt (fun s => H η (x s)) 0 t := by
    intro t
    obtain ⟨h0, h1, h2, h3⟩ := comps h t
    unfold H
    refine ((((((h0.pow 2).const_mul (1 / 2)).sub ((h0.pow 3).const_mul (1 / 3))).sub
      ((h1.pow 2).const_mul (η / 2))).add (h1.mul h3)).sub ((h2.pow 2).const_mul (1 / 2))).congr_deriv ?_
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

private lemma solCont {η : ℝ} {x : ℝ → Fin 4 → ℝ} (h : IsSolution η x) : Continuous x :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

private lemma cpt {η : ℝ} {p : ℝ → Fin 4 → ℝ} (h : IsPeriodicSolution η p) : IsCompact (Set.range p) := by
  obtain ⟨hs, ⟨T, hT, hp⟩, -⟩ := h
  exact Function.Periodic.compact_of_continuous (f := p) (c := T) hp hT.ne' (solCont hs)

private lemma Hx {η : ℝ} {p x : ℝ → Fin 4 → ℝ} (h : FromOrigin η p x) (t : ℝ) : H η (x t) = 0 := by
  have h1 : Tendsto (fun s => H η (x s)) atBot (𝓝 (H η 0)) := ((contH η).tendsto 0).comp h.2.1
  have h2 : (fun s => H η (x s)) = fun _ => H η (x t) := funext fun s => Hconst h.1 s t
  rw [h2] at h1
  rw [tendsto_nhds_unique tendsto_const_nhds h1]
  simp [H]

private lemma Hp {η : ℝ} {p x : ℝ → Fin 4 → ℝ} (hp : IsPeriodicSolution η p) (h : FromOrigin η p x)
    (t : ℝ) : H η (p t) = 0 := by
  have hc := cpt hp
  have hne : (Set.range p).Nonempty := Set.range_nonempty p
  choose q hq hqd using fun n : ℕ => hc.exists_infDist_eq_dist hne (x n)
  obtain ⟨a, ⟨s, rfl⟩, φ, hφ, hlim⟩ := hc.tendsto_subseq hq
  have hd : Tendsto (fun n : ℕ => dist (x (φ n)) (q (φ n))) atTop (𝓝 0) := by
    have := (h.2.2.comp tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
    refine this.congr fun n => ?_
    simp only [Function.comp]
    exact hqd (φ n)
  have hx : Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 (p s)) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h3 := hd.add (tendsto_iff_dist_tendsto_zero.1 hlim)
    rw [add_zero] at h3
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ _ _) h3
  have h4 : Tendsto (fun n : ℕ => H η (x (φ n))) atTop (𝓝 (H η (p s))) := ((contH η).tendsto _).comp hx
  simp only [Hx h] at h4
  rw [Hconst hp.1 t s]
  exact (tendsto_nhds_unique tendsto_const_nhds h4).symm

private lemma bound {η : ℝ} {p x : ℝ → Fin 4 → ℝ} (hp : IsPeriodicSolution η p) (h : FromOrigin η p x)
    (t : ℝ) : p t 0 ≤ 3 / 2 := by
  obtain ⟨a, ⟨s, rfl⟩, hmax⟩ := (cpt hp).exists_isMaxOn (Set.range_nonempty p)
    (continuous_apply (0 : Fin 4)).continuousOn
  have hm : ∀ r, p r 0 ≤ p s 0 := fun r => hmax ⟨r, rfl⟩
  have hl : IsLocalMax (fun r => p r 0) s := Filter.Eventually.of_forall hm
  have h1 : p s 1 = 0 := hl.hasDerivAt_eq_zero (comps hp.1 s).1
  have h0 := Hp hp h s
  unfold H at h0
  rw [h1] at h0
  refine (hm t).trans ?_
  by_contra hc
  rw [not_le] at hc
  have h5 : 0 < p s 0 ^ 2 * (p s 0 - 3 / 2) := mul_pos (by positivity) (by linarith)
  nlinarith [sq_nonneg (p s 2)]

private lemma RR (x : Fin 4 → ℝ) : R (R x) = x := by
  ext i; fin_cases i <;> simp [R]

private lemma contR : Continuous R := by
  unfold R
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private lemma isoR (x y : Fin 4 → ℝ) : dist (R x) (R y) = dist x y := by
  simp only [dist_pi_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  fin_cases i <;> simp [R, nndist_neg_neg]

private lemma mirror {η : ℝ} {x : ℝ → Fin 4 → ℝ} (h : IsSolution η x) :
    IsSolution η (fun t => R (x (-t))) := by
  intro t
  obtain ⟨h0, h1, h2, h3⟩ := comps h (-t)
  have n := hasDerivAt_neg t
  have k0 := HasDerivAt.comp t h0 n
  have k1 := (HasDerivAt.comp t h1 n).neg
  have k2 := HasDerivAt.comp t h2 n
  have k3 := (HasDerivAt.comp t h3 n).neg
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [F, R, Function.comp_def] using k0
  · refine (show HasDerivAt (fun s => -x (-s) 1) _ t from k1).congr_deriv ?_
    simp [F, R]
  · simpa [F, R, Function.comp_def] using k2
  · refine (show HasDerivAt (fun s => -x (-s) 3) _ t from k3).congr_deriv ?_
    simp [F, R]

private lemma toOrigin {η : ℝ} {p x : ℝ → Fin 4 → ℝ} (hs : R '' Set.range p = Set.range p)
    (h : FromOrigin η p x) : ToOrigin η p (fun t => R (x (-t))) := by
  refine ⟨mirror h.1, ?_, ?_⟩
  · refine (h.2.2.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    simp only [Function.comp]
    conv_rhs => rw [← hs]
    exact (Metric.infDist_image (Isometry.of_dist_eq isoR)).symm
  · have h1 := (contR.tendsto 0).comp (h.2.1.comp tendsto_neg_atTop_atBot)
    have h2 : R 0 = 0 := by ext i; fin_cases i <;> simp [R]
    rw [h2] at h1
    exact h1

end Bifocus

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717_c2.main := by
  intro η p hp
  refine ⟨fun x hx => ⟨Bifocus.Hx hx, fun t => ⟨Bifocus.Hp hp hx t, Bifocus.bound hp hx t⟩⟩, fun hs => ?_⟩
  exact ⟨fun h => h.1, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩, ⟨_, Bifocus.toOrigin hs hx⟩⟩⟩
