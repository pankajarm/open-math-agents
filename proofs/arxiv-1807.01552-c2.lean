import OMAStatements.S_arxiv_1807_01552_c2
import Mathlib

/-
Route. For a, b in S_p with norm of a - b below every root gap, the segment a + t (b - a) consists
of self-adjoint elements whose spectra stay within half that norm of the roots (resolvent bound by
the continuous functional calculus and Units.ofNearby). A continuous function equal to each root
near that root, applied by the continuous functional calculus, maps the segment to a path in S_p
from a to b, so b lies in the connected component of a.
-/

namespace OMA.P_arxiv_1807_01552_c2

open Polynomial

variable {A : Type} [CStarAlgebra A]
noncomputable def P (L : List ℝ) : ℝ[X] := (L.map fun c => X - C c).prod

lemma eval_P_eq_zero (L : List ℝ) (x : ℝ) : (P L).eval x = 0 ↔ x ∈ L := by
  simp [P, eval_list_prod, List.map_map, Function.comp_def, List.prod_eq_zero_iff, sub_eq_zero]

lemma aeval_P (L : List ℝ) (a : A) :
    aeval a (P L) = (L.map fun c => a - algebraMap ℝ A c).prod := by
  simp [P, map_list_prod, List.map_map, Function.comp_def]

lemma spec_sub (L : List ℝ) (a : A) (h : aeval a (P L) = 0) :
    ∀ μ ∈ spectrum ℝ a, μ ∈ L := by
  intro μ hμ
  obtain h' | h' := subsingleton_or_nontrivial A
  · simp [spectrum.of_subsingleton] at hμ
  have := spectrum.subset_polynomial_aeval a (P L) ⟨μ, hμ, rfl⟩
  rw [h, spectrum.zero_eq] at this
  exact (eval_P_eq_zero L μ).1 this

lemma not_mem_spec_of_near {a x : A} (ha : IsSelfAdjoint a) {μ c : ℝ}
    (hc : ∀ z ∈ spectrum ℝ a, c ≤ |z - μ|) (h : ‖x - a‖ < c) : μ ∉ spectrum ℝ x := by
  obtain h' | h' := subsingleton_or_nontrivial A
  · simp [spectrum.of_subsingleton]
  have c0 : 0 < c := lt_of_le_of_lt (norm_nonneg _) h
  have hne : ∀ z ∈ spectrum ℝ a, μ - z ≠ 0 := fun z hz => by
    have := hc z hz
    intro h0
    rw [abs_sub_comm, h0, abs_zero] at this
    linarith
  let u := cfcUnits (fun z => μ - z) a hne
  have hu : (u : A) = algebraMap ℝ A μ - a := by
    simp only [u, val_cfcUnits]
    rw [cfc_sub (fun _ => μ) (fun z => z) a, cfc_const μ a, cfc_id' ℝ a]
  have hinv : ‖(↑u⁻¹ : A)‖ ≤ c⁻¹ := by
    simp only [u, val_inv_cfcUnits]
    apply norm_cfc_le (inv_nonneg.2 c0.le)
    intro z hz
    rw [norm_inv, Real.norm_eq_abs, abs_sub_comm]
    exact inv_anti₀ c0 (hc z hz)
  have hpos : 0 < ‖(↑u⁻¹ : A)‖ := Units.norm_pos u⁻¹
  have key : ‖(algebraMap ℝ A μ - x) - u‖ < ‖(↑u⁻¹ : A)‖⁻¹ := by
    rw [hu]
    have e : algebraMap ℝ A μ - x - (algebraMap ℝ A μ - a) = -(x - a) := by abel
    rw [e, norm_neg]
    calc ‖x - a‖ < c := h
      _ ≤ ‖(↑u⁻¹ : A)‖⁻¹ := (le_inv_comm₀ c0 hpos).2 hinv
  intro hμ
  exact (spectrum.mem_iff.1 hμ) (u.ofNearby _ key).isUnit

lemma near_root (L : List ℝ) {a x : A} (ha : IsSelfAdjoint a) (hL : ∀ z ∈ spectrum ℝ a, z ∈ L)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ x) : ∃ z ∈ L, |z - μ| ≤ ‖x - a‖ := by
  classical
  by_contra hcon
  push Not at hcon
  let s := L.toFinset.filter (fun z => z ∈ spectrum ℝ a)
  obtain hs | hs := s.eq_empty_or_nonempty
  · apply not_mem_spec_of_near ha (c := ‖x - a‖ + 1) _ (by linarith) hμ
    intro z hz
    have : z ∈ s := by simp [s, hL z hz, hz]
    simp [hs] at this
  · obtain ⟨z0, hz0, hmin⟩ := s.exists_min_image (fun z => |z - μ|) hs
    have hz0' : z0 ∈ L := by simpa [s] using (Finset.mem_filter.1 hz0).1
    apply not_mem_spec_of_near ha (c := |z0 - μ|) _ (hcon z0 hz0') hμ
    intro z hz
    exact hmin z (by simp [s, hL z hz, hz])

lemma exists_gap (L : List ℝ) (c : ℝ) (hsep : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → c < |u - v|) :
    ∃ d, c < d ∧ ∀ u ∈ L, ∀ v ∈ L, u ≠ v → d ≤ |u - v| := by
  classical
  let S := ((L.toFinset ×ˢ L.toFinset).filter (fun q => q.1 ≠ q.2)).image (fun q => |q.1 - q.2|)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, ?_⟩
    · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 (S.min'_mem hS)
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hq
      rw [← hq']
      exact hsep _ hq.1.1 _ hq.1.2 hq.2
    · intro u hu v hv huv
      apply S.min'_le
      exact Finset.mem_image.2 ⟨(u, v), by simp [hu, hv, huv], rfl⟩
  · refine ⟨c + 1, by linarith, ?_⟩
    intro u hu v hv huv
    exact absurd ⟨_, Finset.mem_image.2 ⟨(u, v), by simp [hu, hv, huv], rfl⟩⟩ hS


noncomputable def ramp (c d : ℝ) (y : ℝ) : ℝ := min 1 (max 0 ((d - c / 2 - |y|) / (d - c)))

lemma continuous_ramp (c d : ℝ) : Continuous (ramp c d) := by
  unfold ramp
  exact continuous_const.min (continuous_const.max
    ((continuous_const.sub continuous_abs).div_const _))

lemma ramp_one {c d y : ℝ} (hcd : c < d) (hy : |y| ≤ c / 2) : ramp c d y = 1 := by
  unfold ramp
  have h1 : 1 ≤ (d - c / 2 - |y|) / (d - c) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left]
  exact h1.trans (le_max_right _ _)

lemma ramp_zero {c d y : ℝ} (hcd : c < d) (hy : d - c / 2 ≤ |y|) : ramp c d y = 0 := by
  unfold ramp
  have h1 : (d - c / 2 - |y|) / (d - c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h1, min_eq_right zero_le_one]

noncomputable def snap (L : List ℝ) (c d : ℝ) (y : ℝ) : ℝ :=
  ∑ u ∈ L.toFinset, u * ramp c d (y - u)

lemma continuous_snap (L : List ℝ) (c d : ℝ) : Continuous (snap L c d) := by
  unfold snap
  exact continuous_finsetSum _ fun u _ =>
    continuous_const.mul ((continuous_ramp c d).comp (continuous_id.sub continuous_const))

lemma snap_eq (L : List ℝ) {c d : ℝ} (hcd : c < d)
    (hd : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → d ≤ |u - v|) {v y : ℝ} (hv : v ∈ L)
    (hy : |y - v| ≤ c / 2) : snap L c d y = v := by
  unfold snap
  rw [Finset.sum_eq_single v]
  · rw [ramp_one hcd hy, mul_one]
  · intro u hu huv
    rw [List.mem_toFinset] at hu
    have h1 := hd u hu v hv huv
    have h2 : |u - v| ≤ |y - u| + |y - v| := by
      calc |u - v| = |(y - v) - (y - u)| := by ring_nf
        _ ≤ |y - v| + |y - u| := abs_sub _ _
        _ = |y - u| + |y - v| := add_comm _ _
    rw [ramp_zero hcd (by linarith), mul_zero]
  · intro h; exact absurd (List.mem_toFinset.2 hv) h

theorem real_case (L : List ℝ) (a b : A) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hPa : aeval a (P L) = 0) (hPb : aeval b (P L) = 0)
    (hsep : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ‖a - b‖ < |u - v|) :
    JoinedIn {x : A | aeval x (P L) = 0 ∧ IsSelfAdjoint x} a b := by
  set c := ‖a - b‖ with hcdef
  have hc0 : 0 ≤ c := norm_nonneg _
  obtain ⟨d, hcd, hd⟩ := exists_gap L c hsep
  let f := snap L c d
  have hf : Continuous f := continuous_snap L c d
  let K : Set ℝ := ⋃ v ∈ {v | v ∈ L}, Metric.closedBall v (c / 2)
  have hK : IsCompact K :=
    (L.finite_toSet).isCompact_biUnion (fun v _ => isCompact_closedBall v _)
  have hfK : ∀ y ∈ K, f y ∈ L := by
    intro y hy
    simp only [K, Set.mem_iUnion, Metric.mem_closedBall, Real.dist_eq] at hy
    obtain ⟨v, hv, hyv⟩ := hy
    rw [show f y = v from snap_eq L hcd hd hv hyv]
    exact hv
  have hfL : ∀ v ∈ L, f v = v := fun v hv => snap_eq L hcd hd hv (by simpa using by linarith)
  let x : ℝ → A := fun t => a + t • (b - a)
  have hxc : Continuous x := by fun_prop
  have hxs : ∀ t, IsSelfAdjoint (x t) := fun t =>
    ha.add ((IsSelfAdjoint.all t).smul (hb.sub ha))
  have hLa := spec_sub L a hPa
  have hLb := spec_sub L b hPb
  have hxK : ∀ t ∈ unitInterval, spectrum ℝ (x t) ⊆ K := by
    intro t ht μ hμ
    obtain ⟨t0, t1⟩ := ht
    obtain ⟨z, hz, hz'⟩ := near_root L ha hLa hμ
    obtain ⟨w, hw, hw'⟩ := near_root L hb hLb hμ
    have ea : ‖x t - a‖ = t * c := by
      simp only [x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t0, hcdef,
        norm_sub_rev b a]
    have eb : ‖x t - b‖ = (1 - t) * c := by
      have : x t - b = (1 - t) • (a - b) := by
        simp only [x, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [ea] at hz'
    rw [eb] at hw'
    have hzw : z = w := by
      by_contra hne
      have h1 := hsep z hz w hw hne
      have h2 : |z - w| ≤ |z - μ| + |w - μ| := by
        calc |z - w| = |(z - μ) - (w - μ)| := by ring_nf
          _ ≤ |z - μ| + |w - μ| := abs_sub _ _
      nlinarith
    subst hzw
    simp only [K, Set.mem_iUnion, Metric.mem_closedBall, Real.dist_eq]
    refine ⟨z, hz, ?_⟩
    rw [abs_sub_comm]
    nlinarith
  let γ : ℝ → A := fun t => cfc f (x t)
  refine JoinedIn.ofLine (f := γ) ?_ ?_ ?_ ?_
  · refine (continuousOn_cfc A hK f hf.continuousOn).comp hxc.continuousOn ?_
    intro t ht
    exact ⟨hxs t, hxK t ht⟩
  · simp only [γ, x, zero_smul, add_zero]
    rw [cfc_congr (g := fun y => y) (fun y hy => hfL y (hLa y hy)), cfc_id' ℝ a]
  · simp only [γ, x, one_smul, add_sub_cancel]
    rw [cfc_congr (g := fun y => y) (fun y hy => hfL y (hLb y hy)), cfc_id' ℝ b]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, cfc_predicate _ _⟩
    simp only [γ]
    rw [← cfc_polynomial (P L) (cfc f (x t)), ← cfc_comp (fun y => (P L).eval y) f (x t) (hxs t)]
    rw [cfc_congr (g := 0) ?_, cfc_zero]
    intro y hy
    simp only [Function.comp_apply, Pi.zero_apply]
    exact (eval_P_eq_zero L _).2 (hfK y (hxK t ht hy))


open OMA.S_arxiv_1807_01552_c2

theorem sp_case : ∀ r : List ℂ, r.Nodup → 2 ≤ r.length →
    ((∀ z ∈ r, z.im = 0) → ∀ (A : Type) [CStarAlgebra A],
      separated r {a : A | a ∈ zeros r A ∧ IsSelfAdjoint a}) := by
  intro r _ _ hre A _
  set L := r.map Complex.re with hLdef
  have hr : r = L.map (fun x : ℝ => (x : ℂ)) := by
    rw [hLdef, List.map_map]
    conv_lhs => rw [← List.map_id r]
    refine List.map_congr_left fun z hz => ?_
    apply Complex.ext <;> simp [hre z hz]
  have hz : ∀ a : A, (r.map fun z => a - algebraMap ℂ A z).prod = aeval a (P L) := by
    intro a
    rw [aeval_P, hr, List.map_map]
    congr 1
  have hS : {a : A | a ∈ zeros r A ∧ IsSelfAdjoint a} =
      {x : A | aeval x (P L) = 0 ∧ IsSelfAdjoint x} := by
    ext a
    simp only [zeros, Set.mem_ofPred_eq, hz]
  rintro ⟨a, haS⟩ ⟨b, hbS⟩ hab
  by_contra hcon
  push Not at hcon
  have haS' := haS
  have hbS' := hbS
  rw [hS] at haS' hbS'
  have hsep : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ‖a - b‖ < |u - v| := by
    intro u hu v hv huv
    have hu' : (u : ℂ) ∈ r := by rw [hr]; exact List.mem_map_of_mem hu
    have hv' : (v : ℂ) ∈ r := by rw [hr]; exact List.mem_map_of_mem hv
    have h := hcon (u : ℂ) hu' (v : ℂ) hv' (fun e => huv (Complex.ofReal_injective e))
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hj := real_case L a b haS'.2 hbS'.2 haS'.1 hbS'.1 hsep
  rw [← hS] at hj
  exact hab (pathComponent_subset_component _ (hj.joined_subtype.mem_pathComponent (mem_pathComponent_self _)))

end OMA.P_arxiv_1807_01552_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_01552_c2.main :=
  OMA.P_arxiv_1807_01552_c2.sp_case
