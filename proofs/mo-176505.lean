import OMAStatements.S_mo_176505
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_176505 MeasureTheory

theorem part1 (N : ℕ) (K : Finset (Finset (Fin N))) : ∃ S : Finset (MvPolynomial (Fin N) ℂ),
      Nonempty (ContinuousMap.HomotopyEquiv (realization K) (variety S)) := by
  classical
  let S : Finset (MvPolynomial (Fin N) ℂ) := insert (∑ i, X i - 1)
    ((Finset.univ.filter fun t : Finset (Fin N) => ¬ ∃ s ∈ K, t ⊆ s).image fun t => ∏ i ∈ t, X i)
  have hv : ∀ z, z ∈ variety S ↔ (∑ i, z i = 1 ∧ ∃ s ∈ K, ∀ i, i ∉ s → z i = 0) := by
    intro z
    constructor
    · intro h
      constructor
      · have := h _ (Finset.mem_insert_self _ _)
        simpa [sub_eq_zero] using this
      · by_contra hc
        have ht : ¬ ∃ s ∈ K, (Finset.univ.filter fun i => z i ≠ 0) ⊆ s := by
          rintro ⟨s, hs, hsub⟩
          apply hc
          refine ⟨s, hs, fun i hi => ?_⟩
          by_contra h0
          exact hi (hsub (by simpa using h0))
        have := h (∏ i ∈ Finset.univ.filter (fun i => z i ≠ 0), X i)
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, by simpa using ht, rfl⟩))
        rw [map_prod, Finset.prod_eq_zero_iff] at this
        obtain ⟨i, hi, h0⟩ := this
        simp at hi h0
        exact hi h0
    · rintro ⟨h1, s, hs, h2⟩ f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · simp [h1]
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hf
        have : ¬ t ⊆ s := fun h => (Finset.mem_filter.1 ht).2 ⟨s, hs, h⟩
        obtain ⟨i, hit, his⟩ := Finset.not_subset.1 this
        rw [map_prod]
        exact Finset.prod_eq_zero hit (by simp [h2 i his])
  have hpos : ∀ z : variety S, 1 ≤ ∑ i, ‖z.1 i‖ := by
    intro z
    have := norm_sum_le Finset.univ z.1
    rwa [((hv _).1 z.2).1, norm_one] at this
  have hden : ∀ (t : unitInterval) (z : variety S), 0 < (1 - (t:ℝ)) + t * ∑ i, ‖z.1 i‖ := by
    intro t z
    have h1 := t.2.1
    have h2 := hpos z
    nlinarith
  have hi : ∀ x : realization K, (fun i => (x.1 i : ℂ)) ∈ variety S := by
    intro x
    obtain ⟨_, h1, s, hs, h2⟩ := x.2
    refine (hv _).2 ⟨by exact_mod_cast h1, s, hs, fun i hi => by simp [h2 i hi]⟩
  have hr : ∀ z : variety S, (fun i => ‖z.1 i‖ / ∑ j, ‖z.1 j‖) ∈ realization K := by
    intro z
    have h0 : 0 < ∑ j, ‖z.1 j‖ := lt_of_lt_of_le one_pos (hpos z)
    obtain ⟨_, s, hs, h2⟩ := (hv _).1 z.2
    refine ⟨fun i => by positivity, ?_, s, hs, fun i hi => by simp [h2 i hi]⟩
    rw [← Finset.sum_div, div_self h0.ne']
  let i : C(realization K, variety S) := ⟨fun x => ⟨_, hi x⟩, by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_subtype_val)⟩
  have hc : ∀ j, Continuous fun z : variety S => z.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  let r : C(variety S, realization K) := ⟨fun z => ⟨_, hr z⟩, by
    apply Continuous.subtype_mk
    refine continuous_pi fun j => (hc j).norm.div (continuous_finset_sum _ fun k _ => (hc k).norm) ?_
    intro z
    exact (lt_of_lt_of_le one_pos (hpos z)).ne'⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x j
    obtain ⟨h0, h1, _⟩ := x.2
    change ‖(x.1 j : ℂ)‖ / ∑ k, ‖(x.1 k : ℂ)‖ = x.1 j
    simp only [Complex.norm_real, Real.norm_of_nonneg (h0 _), h1, div_one]
  let H : unitInterval × variety S → (Fin N → ℂ) := fun p j =>
    ((1 - (p.1:ℝ) : ℝ) * p.2.1 j + ((p.1:ℝ) : ℂ) * (‖p.2.1 j‖ : ℂ)) /
      (((1 - (p.1:ℝ)) + p.1 * ∑ k, ‖p.2.1 k‖ : ℝ) : ℂ)
  have hH : ∀ p, H p ∈ variety S := by
    rintro ⟨t, z⟩
    obtain ⟨h1, s, hs, h2⟩ := (hv _).1 z.2
    refine (hv _).2 ⟨?_, s, hs, fun j hj => by simp [H, h2 j hj]⟩
    simp only [H]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
    have : (((1 - (t:ℝ)) + t * ∑ k, ‖z.1 k‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hden t z).ne'
    rw [div_eq_one_iff_eq this]
    push_cast
    ring
  have hHc : Continuous H := by
    have ht : Continuous fun p : unitInterval × variety S => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hz : ∀ j, Continuous fun p : unitInterval × variety S => p.2.1 j := fun j =>
      (hc j).comp continuous_snd
    refine continuous_pi fun j => Continuous.div ?_ ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul (hz j)).add
        ((Complex.continuous_ofReal.comp ht).mul (Complex.continuous_ofReal.comp (hz j).norm))
    · exact Complex.continuous_ofReal.comp ((continuous_const.sub ht).add
        (ht.mul (continuous_finset_sum _ fun k _ => (hz k).norm)))
    · intro p
      exact_mod_cast (hden p.1 p.2).ne'
  have hir : (ContinuousMap.id (variety S)).Homotopic (i.comp r) := by
    refine ⟨{ toFun := fun p => ⟨H p, hH p⟩, continuous_toFun := hHc.subtype_mk _,
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro z
      ext j
      simp [H]
    · intro z
      ext j
      change H (1, z) j = ((‖z.1 j‖ / ∑ k, ‖z.1 k‖ : ℝ) : ℂ)
      simp [H]
  refine ⟨S, ⟨{ toFun := i, invFun := r, left_inv := ?_, right_inv := hir.symm }⟩⟩
  rw [hri]

theorem sep {n : ℕ} (T : Finset (Fin n → ℤ)) (s : PointedCone ℝ (Fin n → ℝ))
    (hs : s = Submodule.span _ ((fun (g : Fin n → ℤ) (i : Fin n) => (g i : ℝ)) '' (T : Set (Fin n → ℤ))))
    (sal : ∀ v ∈ s, -v ∈ s → v = 0) :
    ∃ a : Fin n → ℝ, ∃ G : Finset (Fin n → ℝ), s = Submodule.span _ (G : Set (Fin n → ℝ)) ∧
      ∀ g ∈ G, 0 < ∑ j, a j * g j := by
  classical
  let G := (T.image (fun (g : Fin n → ℤ) (i : Fin n) => (g i : ℝ))).erase 0
  have hG : s = Submodule.span _ (G : Set (Fin n → ℝ)) := by
    rw [hs, Finset.coe_erase, Submodule.span_sdiff_singleton_zero, Finset.coe_image]
  have hmem : ∀ g ∈ G, g ∈ s := fun g hg => by
    rw [hG]; exact Submodule.subset_span hg
  have h0 : (0 : Fin n → ℝ) ∉ convexHull ℝ (G : Set (Fin n → ℝ)) := by
    intro h
    rw [Finset.mem_convexHull'] at h
    obtain ⟨w, hw, hw1, hw0⟩ := h
    obtain ⟨g, hg, hgw⟩ : ∃ g ∈ G, w g ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero
      rw [hw1]; exact one_ne_zero
    have hgpos : 0 < w g := lt_of_le_of_ne (hw g hg) (Ne.symm hgw)
    have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ s, c • x ∈ s := fun c hc x hx =>
      PointedCone.smul_mem s hc hx
    have hneg : -(w g • g) ∈ s := by
      rw [← Finset.add_sum_erase _ _ hg] at hw0
      rw [neg_eq_of_add_eq_zero_right hw0]
      exact Submodule.sum_mem _ fun y hy =>
        hsm _ (hw y (Finset.mem_of_mem_erase hy)) _ (hmem y (Finset.mem_of_mem_erase hy))
    have := sal _ (hsm _ hgpos.le _ (hmem g hg)) hneg
    rcases smul_eq_zero.1 this with h | h
    · exact hgw h
    · exact (Finset.mem_erase.1 hg).1 h
  obtain ⟨f, u, hfu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (G.finite_toSet.isClosed_convexHull ℝ) h0
  refine ⟨fun j => f (Pi.single j 1), G, hG, fun g hg => ?_⟩
  have e : f g = ∑ j, f (Pi.single j 1) * g j := by
    conv_lhs => rw [pi_eq_sum_univ' g]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [← e]
  have := hf g (subset_convexHull ℝ _ hg)
  rw [map_zero] at hfu
  linarith

theorem part2 (n : ℕ) (F : Finset (PointedCone ℝ (Fin n → ℝ))) (hF : IsCompleteFan F) :
    (n : ℤ) + 1 ≤ toricEuler F := by
  classical
  let d : PointedCone ℝ (Fin n → ℝ) → ℕ := fun s =>
    Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin n → ℝ)))
  let M := F.filter fun s => n - d s = 0
  have he : toricEuler F = M.card := by
    unfold toricEuler
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun s _ => by rw [zero_pow_eq]
  rw [he]
  suffices n < M.card by exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have hsep : ∀ s : M, ∃ a : Fin n → ℝ, ∃ G : Finset (Fin n → ℝ),
      s.1 = Submodule.span _ (G : Set (Fin n → ℝ)) ∧ ∀ g ∈ G, 0 < ∑ j, a j * g j := by
    intro s
    have hs := (Finset.mem_filter.1 s.2).1
    obtain ⟨T, hT⟩ := hF.rational _ hs
    exact sep T _ hT (hF.salient _ hs)
  choose a G hG hpos using hsep
  obtain ⟨e⟩ : Nonempty (M ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hcon)
  let A : Matrix (Fin n) (Fin n) ℝ := fun k j => Function.extend e a 0 k j
  have hA : ∀ s j, A (e s) j = a s j := fun s j => by
    simp only [A, e.injective.extend_apply]
  have hev : ∀ᶠ t : ℝ in nhds 0, ∀ s : M, ∀ g ∈ G s, 0 < ∑ j, (A + Matrix.scalar (Fin n) t) (e s) j * g j := by
    rw [Filter.eventually_all]
    intro s
    rw [Filter.eventually_all_finset]
    intro g hg
    have hc : Continuous fun t : ℝ => ∑ j, (A + Matrix.scalar (Fin n) t) (e s) j * g j := by
      refine continuous_finset_sum _ fun j _ => Continuous.mul ?_ continuous_const
      simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    simpa [hA] using hpos s g hg
  have hdet : ∃ t : ℝ, (∀ s : M, ∀ g ∈ G s, 0 < ∑ j, (A + Matrix.scalar (Fin n) t) (e s) j * g j) ∧
      (A + Matrix.scalar (Fin n) t).det ≠ 0 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
    have hinf : (Set.Ioo 0 ε \ {t | (-A).charpoly.IsRoot t}).Nonempty :=
      ((Set.Ioo_infinite hε).diff
        (Polynomial.finite_setOf_isRoot (-A).charpoly_monic.ne_zero)).nonempty
    obtain ⟨t, ht, hr⟩ := hinf
    refine ⟨t, h (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2), ?_⟩
    intro h0
    apply hr
    change (-A).charpoly.eval t = 0
    rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
    exact h0
  obtain ⟨t, hp, hd⟩ := hdet
  set B := A + Matrix.scalar (Fin n) t with hB
  let U : Set (Fin n → ℝ) := {v | ∀ k, B.mulVec v k < 0}
  have hUo : IsOpen U := by
    have : U = ⋂ k, {v | B.mulVec v k < 0} := by ext; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
    exact (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hUn : U.Nonempty := by
    refine ⟨B⁻¹.mulVec (fun _ => -1), fun k => ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
    norm_num
  let L := F.filter fun s => ¬ n - d s = 0
  have hnull : volume (⋃ s ∈ L, (Submodule.span ℝ (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) = 0 := by
    refine (measure_biUnion_null_iff L.countable_toSet).2 fun s hs => ?_
    apply Measure.addHaar_submodule
    intro htop
    apply (Finset.mem_filter.1 hs).2
    change n - Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin n → ℝ))) = 0
    rw [htop, finrank_top, Module.finrank_fin_fun, Nat.sub_self]
  have : ¬ U ⊆ ⋃ s ∈ L, (Submodule.span ℝ (s : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := fun h =>
    (hUo.measure_pos volume hUn).ne' (measure_mono_null h hnull)
  obtain ⟨v, hvU, hvL⟩ := Set.not_subset.1 this
  obtain ⟨s, hs, hvs⟩ := hF.complete v
  by_cases h : n - d s = 0
  · have hsM : s ∈ M := Finset.mem_filter.2 ⟨hs, h⟩
    let s' : M := ⟨s, hsM⟩
    let f : (Fin n → ℝ) → ℝ := fun w => ∑ j, B (e s') j * w j
    have key : ∀ w ∈ Submodule.span {c : ℝ // 0 ≤ c} (G s' : Set (Fin n → ℝ)), 0 ≤ f w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx => exact (hp s' x hx).le
      | zero => simp [f]
      | add x y _ _ hx hy =>
        have : f (x + y) = f x + f y := by
          simp only [f, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [this]; exact add_nonneg hx hy
      | smul c x _ hx =>
        have : f (c • x) = c.1 * f x := by
          simp only [f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change B (e s') j * (c.1 * x j) = _
          ring
        rw [this]; exact mul_nonneg c.2 hx
    have h1 := key v (by rw [← hG s']; exact hvs)
    have h2 : f v < 0 := hvU (e s')
    linarith
  · apply hvL
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hs, h⟩) (Submodule.subset_span hvs)

theorem euler (k : ℕ) : simplicialEuler (evenSphere k) = 2 := by
  classical
  unfold simplicialEuler evenSphere
  rw [Finset.sum_filter]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin (2*k+2))))
    (fun s => if s.Nonempty then (-1 : ℤ) ^ (s.card + 1) else 0) (Finset.mem_univ Finset.univ)
  have htot : ∑ s : Finset (Fin (2*k+2)), (if s.Nonempty then (-1 : ℤ) ^ (s.card + 1) else 0) = 1 := by
    have h0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.univ_nonempty (α := Fin (2*k+2)))
    rw [Finset.powerset_univ] at h0
    have : ∀ s : Finset (Fin (2*k+2)), (if s.Nonempty then (-1 : ℤ) ^ (s.card + 1) else 0)
        = -(-1) ^ s.card + (if s = ∅ then 1 else 0) := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · simp [hs, hs.ne_empty, pow_succ]
    simp only [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, h0]
    simp
  have hu : (if (Finset.univ : Finset (Fin (2*k+2))).Nonempty then
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin (2*k+2))).card + 1) else 0) = -1 := by
    rw [if_pos Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]
    exact Odd.neg_one_pow ⟨k+1, by ring⟩
  rw [htot, hu] at h
  omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_176505.main := by
  refine ⟨OMA_H_S.part1, fun n F hF => ?_⟩
  have h := OMA_H_S.part2 n F hF
  refine ⟨h, fun hn k => ⟨OMA_H_S.euler k, ?_⟩⟩
  rw [OMA_H_S.euler k]
  omega
