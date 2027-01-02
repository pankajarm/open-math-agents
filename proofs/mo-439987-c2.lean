import OMAStatements.S_mo_439987_c2
import Mathlib

namespace OMA.P_mo_439987_c2


open OMA.S_mo_439987_c2

lemma sum_pos {n : ℕ} {z : Coord n} (hz : z ≠ 0) : 0 < ∑ j, ‖z j‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have hi : z i ≠ 0 := hi
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

lemma moment_zero {n : ℕ} {z : Coord n} (hz : z ≠ 0) (i) : moment z i = 0 ↔ z i = 0 := by
  have := (sum_pos hz).ne'
  simp [moment, this]

lemma moment_mem {n : ℕ} {z : Coord n} (hz : z ≠ 0) :
    moment z ∈ stdSimplex ℝ (Fin (n + 2)) := by
  have h := sum_pos hz
  refine ⟨fun i => by unfold moment; positivity, ?_⟩
  simp only [moment]
  rw [← Finset.sum_div, div_self h.ne']

lemma surj {n : ℕ} {p : Fin (n + 2) → ℝ} (hp : p ∈ stdSimplex ℝ (Fin (n + 2))) :
    ∃ z : Coord n, z ≠ 0 ∧ moment z = p := by
  have e : ∀ i, ‖((√(p i) : ℝ) : ℂ)‖ ^ 2 = p i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp.1 i)]
  refine ⟨fun i => ((√(p i) : ℝ) : ℂ), ?_, ?_⟩
  · intro h
    have h0 : ∀ i, p i = 0 := fun i => by
      rw [← e i, show ((√(p i) : ℝ) : ℂ) = 0 from congrFun h i]; simp
    have := hp.2
    simp [h0] at this
  · funext i
    simp only [moment, e]
    rw [hp.2, div_one]

lemma fibre {n : ℕ} {z w : Coord n} (hz : z ≠ 0) (hw : w ≠ 0) :
    moment z = moment w ↔
      ∃ (c : ℂ) (u : Fin (n + 2) → ℂ), c ≠ 0 ∧ (∀ i, ‖u i‖ = 1) ∧ ∀ i, w i = c * (u i * z i) := by
  have pz := sum_pos hz
  have pw := sum_pos hw
  constructor
  · intro h
    set A := ∑ j, ‖z j‖ ^ 2
    set B := ∑ j, ‖w j‖ ^ 2
    have hr : 0 < √(B / A) := Real.sqrt_pos.2 (by positivity)
    have hn : ∀ i, ‖w i‖ = √(B / A) * ‖z i‖ := by
      intro i
      have h1 : ‖z i‖ ^ 2 / A = ‖w i‖ ^ 2 / B := congrFun h i
      have h2 : ‖w i‖ ^ 2 = B / A * ‖z i‖ ^ 2 := by field_simp at h1 ⊢; linarith
      rw [← Real.sqrt_sq (norm_nonneg (w i)), h2, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)]
    refine ⟨(√(B / A) : ℝ), fun i => if z i = 0 then 1 else w i / ((√(B / A) : ℝ) * z i),
      by exact_mod_cast hr.ne', fun i => ?_, fun i => ?_⟩
    · by_cases h0 : z i = 0
      · simp [h0]
      · have : ‖z i‖ ≠ 0 := norm_ne_zero_iff.2 h0
        simp only [h0, if_false]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hn i]
        field_simp
    · by_cases h0 : z i = 0
      · have := hn i
        rw [h0, norm_zero, mul_zero, norm_eq_zero] at this
        simp [h0, this]
      · simp only [h0, if_false]
        have : ((√(B / A) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        field_simp
  · rintro ⟨c, u, hc, hu, h⟩
    have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    have hn : ∀ i, ‖w i‖ ^ 2 = ‖c‖ ^ 2 * ‖z i‖ ^ 2 := fun i => by
      rw [h i, norm_mul, norm_mul, hu i, one_mul, mul_pow]
    funext i
    simp only [moment, hn]
    rw [← Finset.mul_sum]
    field_simp

/-- the solid simplex in `ℝ^(n+1)` -/
def body (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

lemma body_closed (n : ℕ) : IsClosed (body n) := by
  have : body n = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by ext; simp [body]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma body_convex (n : ℕ) : Convex ℝ (body n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have := hx.1 i
    have := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

lemma body_bdd (n : ℕ) : Bornology.IsBounded (body n) := by
  have h : Bornology.IsBounded ((WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → _) '' body n) := by
    refine (Metric.isBounded_Icc (0 : Fin (n + 1) → ℝ) 1).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  have h2 := (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin (n + 1) => ℝ)).isBounded_preimage h
  exact h2.subset (Set.subset_preimage_image _ _)

lemma body_int (n : ℕ) : interior (body n) = {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
  apply subset_antisymm
  · intro x hx
    constructor
    · intro i
      let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
        { toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hf : IsOpenMap f := LinearMap.isOpenMap_of_finiteDimensional f fun r =>
        ⟨WithLp.toLp 2 fun _ => r, rfl⟩
      have h1 : body n ⊆ f ⁻¹' Set.Ici 0 := fun y hy => hy.1 i
      have h2 := interior_mono h1 hx
      rw [← hf.preimage_interior_eq_interior_preimage f.continuous_of_finiteDimensional,
        interior_Ici] at h2
      exact h2
    · let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ i, x i
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      have hf : IsOpenMap f := LinearMap.isOpenMap_of_finiteDimensional f fun r =>
        ⟨WithLp.toLp 2 (Pi.single 0 r), by simp [f]⟩
      have h1 : body n ⊆ f ⁻¹' Set.Iic 1 := fun y hy => hy.2
      have h2 := interior_mono h1 hx
      rw [← hf.preimage_interior_eq_interior_preimage f.continuous_of_finiteDimensional,
        interior_Iic] at h2
      exact h2
  · apply interior_maximal
    · exact fun x hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩
    · have : {x : EuclideanSpace ℝ (Fin (n + 1)) | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} =
          (⋂ i, {x | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by ext; simp
      rw [this]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by fun_prop) continuous_const)

lemma body_front (n : ℕ) (x) : x ∈ frontier (body n) ↔
    x ∈ body n ∧ (∑ i, x i = 1 ∨ ∃ i, x i = 0) := by
  rw [(body_closed n).frontier_eq, body_int]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    by_contra hc
    push Not at hc
    exact h' ⟨fun i => lt_of_le_of_ne (h.1 i) (hc.2 i).symm, lt_of_le_of_ne h.2 hc.1⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hc => ?_⟩
    rcases h' with h' | ⟨i, hi⟩
    · exact hc.2.ne h'
    · exact (hc.1 i).ne' hi

lemma mem_ic {n : ℕ} {p} : p ∈ interComplex n ↔
    p ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ i, p i = 0 := by
  simp [interComplex, facet]

noncomputable def toFront (n : ℕ) : interComplex n ≃ₜ frontier (body n) where
  toFun p := ⟨WithLp.toLp 2 fun i => p.1 i.succ, by
    obtain ⟨h, i, hi⟩ := mem_ic.1 p.2
    have hs := h.2
    rw [Fin.sum_univ_succ] at hs
    rw [body_front]
    refine ⟨⟨fun i => h.1 _, ?_⟩, ?_⟩
    · change ∑ i : Fin (n + 1), p.1 i.succ ≤ 1
      linarith [h.1 0]
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · left
        change ∑ i : Fin (n + 1), p.1 i.succ = 1
        linarith
      · exact Or.inr ⟨j, hi⟩⟩
  invFun x := ⟨Fin.cons (1 - ∑ i, x.1 i) fun i => x.1 i, by
    obtain ⟨h, h'⟩ := (body_front n _).1 x.2
    refine mem_ic.2 ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [Fin.cons_zero]; linarith [h.2]
      · rw [Fin.cons_succ]; exact h.1 j
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
    · rcases h' with h' | ⟨i, hi⟩
      · exact ⟨0, by rw [Fin.cons_zero, h', sub_self]⟩
      · exact ⟨i.succ, by rw [Fin.cons_succ, hi]⟩⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    obtain ⟨h, _⟩ := mem_ic.1 p.2
    have hs := h.2
    rw [Fin.sum_univ_succ] at hs
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · change 1 - ∑ i : Fin (n + 1), p.1 i.succ = p.1 0
      linarith
    · rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    have hc : Continuous fun (p : interComplex n) (i : Fin (n + 1)) => p.1 i.succ :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
    exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp hc) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop

lemma front_sphere (n : ℕ) :
    Nonempty (frontier (body n) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hne : (interior (body n)).Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ => 1 / ((n : ℝ) + 2), ?_⟩
    rw [body_int]
    refine ⟨fun i => by change (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity, ?_⟩
    change ∑ _i : Fin (n + 1), 1 / ((n : ℝ) + 2) < 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  obtain ⟨h, _, _, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (body_convex n) hne (body_bdd n)
  exact ⟨(h.image _).trans (Homeomorph.setCongr h3)⟩

theorem result :
    ∀ n : ℕ,
      (∀ S : Set (Fin (n + 2)),
        moment '' {z : Coord n | z ≠ 0 ∧ ∀ i ∈ S, z i = 0} =
          {p | p ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∀ i ∈ S, p i = 0}) ∧
      moment '' {z : Coord n | z ≠ 0 ∧ ∏ i, z i = 0} = interComplex n ∧
      (∀ z w : Coord n, z ≠ 0 → w ≠ 0 → (moment z = moment w ↔
        ∃ (c : ℂ) (u : Fin (n + 2) → ℂ), c ≠ 0 ∧ (∀ i, ‖u i‖ = 1) ∧
          ∀ i, w i = c * (u i * z i))) ∧
      Nonempty (interComplex n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro n
  refine ⟨fun S => ?_, ?_, fun z w => fibre, ?_⟩
  · ext p
    constructor
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨moment_mem hz, fun i hi => (moment_zero hz i).2 (h i hi)⟩
    · rintro ⟨hp, h⟩
      obtain ⟨z, hz, rfl⟩ := surj hp
      exact ⟨z, ⟨hz, fun i hi => (moment_zero hz i).1 (h i hi)⟩, rfl⟩
  · ext p
    rw [mem_ic]
    constructor
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 h
      exact ⟨moment_mem hz, i, (moment_zero hz i).2 hi⟩
    · rintro ⟨hp, i, h⟩
      obtain ⟨z, hz, rfl⟩ := surj hp
      exact ⟨z, ⟨hz, Finset.prod_eq_zero (Finset.mem_univ i) ((moment_zero hz i).1 h)⟩, rfl⟩
  · obtain ⟨h⟩ := front_sphere n
    exact ⟨(toFront n).trans h⟩

end OMA.P_mo_439987_c2

theorem OMA.solution : type_of% @OMA.S_mo_439987_c2.main := @OMA.P_mo_439987_c2.result
