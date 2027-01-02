import OMAStatements.S_mo_23793_c2
import Mathlib

namespace MO23793
open MeasureTheory OMA.S_mo_23793_c2

/-- the circle functions -/
lemma circ (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c β : C(UnitAddCircle, ℝ), ∀ r : ℝ, 0 ≤ r → r < 1 →
      c (r : UnitAddCircle) = min (r / ε) 1 - r ∧
      β (r : UnitAddCircle) = Real.sqrt (min (r / ε) 1 * (1 - min (r / ε) 1)) := by
  have e1 : min ((0 + 1) / ε) 1 = 1 := by
    rw [zero_add]; exact min_eq_right ((one_le_div h0).2 h1)
  have e0 : min ((0:ℝ) / ε) 1 = 0 := by simp
  refine ⟨⟨AddCircle.liftIco 1 0 (fun r => min (r / ε) 1 - r), ?_⟩,
    ⟨AddCircle.liftIco 1 0 (fun r => Real.sqrt (min (r / ε) 1 * (1 - min (r / ε) 1))), ?_⟩, ?_⟩
  · apply AddCircle.liftIco_continuous
    · rw [e1, e0]; norm_num
    · fun_prop
  · apply AddCircle.liftIco_continuous
    · rw [e1, e0]; norm_num
    · fun_prop
  · intro r hr0 hr1
    have hr : r ∈ Set.Ico (0:ℝ) (0 + 1) := ⟨hr0, by linarith⟩
    constructor
    · exact AddCircle.liftIco_coe_apply (f := fun r => min (r / ε) 1 - r) hr
    · exact AddCircle.liftIco_coe_apply (f := fun r => Real.sqrt (min (r / ε) 1 * (1 - min (r / ε) 1))) hr

/-- the data when `h` itself has values in `(0,1)` -/
lemma data {M : Type} [TopologicalSpace M] [CompactSpace M] (D : M ≃ₜ M)
    (φ : C(M, UnitAddCircle)) (h : C(M, ℝ)) (hφ : ∀ x, φ (D x) = φ x + (h x : UnitAddCircle))
    (hh : ∀ x, 0 < h x ∧ h x < 1) :
    ∃ f g C : C(M, ℝ), (∀ x, f x - f x ^ 2 = g x ^ 2 + g (D x) ^ 2) ∧ (∀ x, g x * g (D.symm x) = 0) ∧
      (∀ x, g x * (f x + f (D.symm x)) = g x) ∧ ∀ x, f (D x) = h x + C (D x) - C x := by
  obtain ⟨ε, h0, h1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x, ε ≤ h x ∧ h x ≤ 1 - ε := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨1, one_pos, le_rfl, fun x => hM.elim x⟩
    · obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMinOn (f := fun x => min (h x) (1 - h x))
        Set.univ_nonempty (by fun_prop)
      refine ⟨min (h x0) (1 - h x0), lt_min (hh x0).1 (by linarith [(hh x0).2]), ?_, fun x => ?_⟩
      · exact (min_le_left _ _).trans (hh x0).2.le
      · have := hx0 (Set.mem_univ x)
        simp only [Set.mem_ofPred_eq] at this
        have a := this.trans (min_le_left _ _)
        have b := this.trans (min_le_right _ _)
        exact ⟨a, by linarith⟩
  obtain ⟨c, β, hc⟩ := circ ε h0 h1
  have rep : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (r : UnitAddCircle) = φ x := fun x => by
    obtain ⟨r, hr, e⟩ := AddCircle.coe_image_Ico_eq (1:ℝ) 0 ▸ Set.mem_univ (φ x)
    exact ⟨r, hr.1, by simpa using hr.2, e⟩
  let f0 : C(M, ℝ) := h + (c.comp φ).comp (D : C(M, M)) - c.comp φ
  -- key alternative
  have key : ∀ x, ∃ b b' : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ b' ∧ b' ≤ 1 ∧ β (φ x) = Real.sqrt (b * (1 - b)) ∧
      β (φ (D x)) = Real.sqrt (b' * (1 - b')) ∧ c (φ x) = b - Classical.choose (rep x) ∧
      c (φ (D x)) = b' - Classical.choose (rep (D x)) ∧
      b = min (Classical.choose (rep x) / ε) 1 ∧ b' = min (Classical.choose (rep (D x)) / ε) 1 ∧
      ((b = 1 ∧ f0 x = b') ∨ (b' = 1 ∧ f0 x = 1 - b)) := by
    intro x
    obtain ⟨r0, r1, re⟩ := Classical.choose_spec (rep x)
    obtain ⟨s0, s1, se⟩ := Classical.choose_spec (rep (D x))
    set r := Classical.choose (rep x)
    set s := Classical.choose (rep (D x))
    obtain ⟨c1, β1⟩ := hc r r0 r1
    obtain ⟨c2, β2⟩ := hc s s0 s1
    rw [re] at c1 β1
    rw [se] at c2 β2
    have f0e : f0 x = h x + c (φ (D x)) - c (φ x) := rfl
    have hs : s = r + h x ∨ s = r + h x - 1 := by
      have e : (s : UnitAddCircle) = ((r + h x : ℝ) : UnitAddCircle) := by
        rw [se, hφ, ← re]; rfl
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at e
      obtain ⟨k, hk⟩ := e
      have hk' : (k : ℝ) = s - (r + h x) := by simpa using hk
      have a1 : (-2 : ℝ) < k := by rw [hk']; linarith [(hh x).2]
      have a2 : (k : ℝ) < 1 := by rw [hk']; linarith [(hh x).1]
      have a3 : -2 < k := by exact_mod_cast a1
      have a4 : k < 1 := by exact_mod_cast a2
      have a5 : k = 0 ∨ k = -1 := by omega
      rcases a5 with rfl | rfl
      · left; push_cast at hk'; linarith
      · right; push_cast at hk'; linarith
    refine ⟨_, _, le_min (by positivity) zero_le_one, min_le_right _ _, le_min (by positivity) zero_le_one,
      min_le_right _ _, β1, β2, c1, c2, rfl, rfl, ?_⟩
    have hx := hε x
    rcases hs with hs | hs
    · right
      have : min (s / ε) 1 = 1 := min_eq_right ((one_le_div h0).2 (by linarith))
      refine ⟨this, ?_⟩
      rw [f0e, c1, c2, this, hs]; ring
    · left
      have : min (r / ε) 1 = 1 := min_eq_right ((one_le_div h0).2 (by linarith))
      refine ⟨this, ?_⟩
      rw [f0e, c1, c2, this, hs]; ring
  have key2 : ∀ x, (β (φ x) ≠ 0 → f0 x + f0 (D.symm x) = 1) ∧ β (φ (D x)) * β (φ x) = 0 ∧
      f0 x - f0 x ^ 2 = β (φ x) ^ 2 + β (φ (D x)) ^ 2 := by
    intro x
    obtain ⟨b, b', b0, b1, b0', b1', e1, e2, -, -, e5, e6, e7⟩ := key x
    obtain ⟨d, d', -, -, -, -, -, -, -, -, -, e6', e7'⟩ := key (D.symm x)
    rw [D.apply_symm_apply] at e6'
    have db : d' = b := by rw [e6', e5]
    have sq1 : β (φ x) ^ 2 = b * (1 - b) := by
      rw [e1, Real.sq_sqrt (mul_nonneg b0 (by linarith))]
    have sq2 : β (φ (D x)) ^ 2 = b' * (1 - b') := by
      rw [e2, Real.sq_sqrt (mul_nonneg b0' (by linarith))]
    refine ⟨fun hne => ?_, ?_, ?_⟩
    · have hb : b ≠ 1 := by rintro rfl; apply hne; rw [e1]; simp
      rcases e7 with e7 | e7
      · exact absurd e7.1 hb
      rcases e7' with e7' | e7'
      · rw [e7.2, e7'.2, db]; ring
      · exact absurd (db ▸ e7'.1) hb
    · rcases e7 with e7 | e7
      · rw [e1, e7.1]; simp
      · rw [e2, e7.1]; simp
    · rw [sq1, sq2]
      rcases e7 with e7 | e7
      · rw [e7.2, e7.1]; ring
      · rw [e7.2, e7.1]; ring
  refine ⟨f0.comp (D.symm : C(M, M)), (β.comp φ).comp (D.symm : C(M, M)), c.comp φ, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have := (key2 (D.symm x)).2.2
    rw [D.apply_symm_apply] at this
    simpa using this
  · have := (key2 (D.symm (D.symm x))).2.1
    rw [D.apply_symm_apply] at this
    simpa using this
  · have := (key2 (D.symm x)).1
    by_cases hb : β (φ (D.symm x)) = 0
    · simp [hb]
    · have := this hb
      change β (φ (D.symm x)) * (f0 (D.symm x) + f0 (D.symm (D.symm x))) = β (φ (D.symm x))
      rw [this, mul_one]
  · change f0 (D.symm (D x)) = _
    rw [D.symm_apply_apply]; rfl

lemma proj {M : Type} [TopologicalSpace M] (D : M ≃ₜ M) (f g : C(M, ℝ))
    (h1 : ∀ x, f x - f x ^ 2 = g x ^ 2 + g (D x) ^ 2) (h2 : ∀ x, g x * g (D.symm x) = 0)
    (h3 : ∀ x, g x * (f x + f (D.symm x)) = g x)
    {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (π : C(M, ℂ) →⋆ₐ[ℂ] A) (u : A) (hu : IsCovariant D π u) :
    star (rieffel π u f g) = rieffel π u f g ∧ rieffel π u f g * rieffel π u f g = rieffel π u f g := by
  obtain ⟨u1, u2, u3⟩ := hu
  have st : ∀ k : C(M, ℝ), star (π (toC k)) = π (toC k) := fun k => by
    rw [← map_star]; congr 1; ext x; simp [toC]
  have s1 : star (rieffel π u f g) = rieffel π u f g := by
    simp only [rieffel, star_add, star_mul, star_star, st]; abel
  refine ⟨s1, ?_⟩
  let R := fun a : C(M, ℂ) => a.comp (D.symm : C(M, M))
  have c1 : ∀ a, u * π a = π (R a) * u := fun a => by
    rw [← u3 a, mul_assoc, u1, mul_one]
  have c2 : ∀ a, π a * star u = star u * π (R a) := fun a => by
    rw [← u3 a, ← mul_assoc, ← mul_assoc, u1, one_mul]
  have z1 : π (toC g) * π (R (toC g)) = 0 := by
    rw [← map_mul, show toC g * R (toC g) = 0 from ?_, map_zero]
    ext x; change (g x : ℂ) * (g (D.symm x) : ℂ) = 0; exact_mod_cast h2 x
  have z2 : π (R (toC g)) * π (toC g) = 0 := by rw [← map_mul, mul_comm, map_mul, z1]
  have z3 : π (toC g) * π (toC f) + π (toC g) * π (R (toC f)) = π (toC g) := by
    rw [← map_mul, ← map_mul, ← map_add]; congr 1
    ext x; change (g x : ℂ) * (f x : ℂ) + (g x : ℂ) * (f (D.symm x) : ℂ) = g x
    have := h3 x; rw [mul_add] at this; exact_mod_cast this
  let G : C(M, ℝ) := g.comp (D : C(M, M))
  have z4 : star u * (π (toC g) * π (toC g)) * u = π (toC G) * π (toC G) := by
    have e : R (toC G * toC G) = toC g * toC g := by
      ext x; change ((g (D (D.symm x)) : ℝ) : ℂ) * ((g (D (D.symm x)) : ℝ) : ℂ) = (g x : ℂ) * (g x : ℂ); simp
    rw [← map_mul, ← map_mul, ← e, mul_assoc, ← c1, ← mul_assoc, u1, one_mul]
  have z5 : π (toC g) * π (toC g) + π (toC f) * π (toC f) + π (toC G) * π (toC G) = π (toC f) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]; congr 1
    ext x
    change (g x : ℂ) * (g x : ℂ) + (f x : ℂ) * (f x : ℂ) + (g (D x) : ℂ) * (g (D x) : ℂ) = f x
    have := h1 x
    have t : g x * g x + f x * f x + g (D x) * g (D x) = f x := by linarith [h1 x]
    exact_mod_cast t
  have cm : π (toC f) * π (toC g) = π (toC g) * π (toC f) := by rw [← map_mul, mul_comm, map_mul]
  have cm' : π (R (toC f)) * π (toC g) = π (toC g) * π (R (toC f)) := by rw [← map_mul, mul_comm, map_mul]
  unfold rieffel
  set g' := π (toC g); set f' := π (toC f)
  have t1 : g' * u * (g' * u) = 0 := by
    rw [mul_assoc, ← mul_assoc u, c1, ← mul_assoc, ← mul_assoc, z1]; simp
  have t2 : g' * u * f' + f' * (g' * u) = g' * u := by
    rw [mul_assoc, c1, ← mul_assoc, ← mul_assoc, cm, ← add_mul, add_comm, z3]
  have t3 : g' * u * (star u * g') = g' * g' := by
    rw [mul_assoc, ← mul_assoc u, u2, one_mul]
  have t4 : f' * (star u * g') + star u * g' * f' = star u * g' := by
    rw [← mul_assoc, c2, mul_assoc, mul_assoc, cm', ← mul_add, add_comm, z3]
  have t5 : star u * g' * (star u * g') = 0 := by
    rw [mul_assoc, ← mul_assoc g', c2, mul_assoc, z2]; simp
  have t6 : star u * g' * (g' * u) = π (toC G) * π (toC G) := by
    rw [← z4]; noncomm_ring
  calc (g' * u + f' + star u * g') * (g' * u + f' + star u * g')
      = g' * u * (g' * u) + (g' * u * f' + f' * (g' * u)) + g' * u * (star u * g') + f' * f' +
        (f' * (star u * g') + star u * g' * f') + star u * g' * (star u * g') + star u * g' * (g' * u) := by
        noncomm_ring
    _ = g' * u + (g' * g' + f' * f' + π (toC G) * π (toC G)) + star u * g' := by
        rw [t1, t2, t3, t4, t5, t6]; abel
    _ = _ := by rw [z5]

lemma avg {M : Type} [TopologicalSpace M] (D : M ≃ₜ M) (h : C(M, ℝ)) (n : ℕ) (hn : 0 < n) :
    ∃ ψ H : C(M, ℝ), (∀ x, H x = (∑ k ∈ Finset.range n, h (D^[k] x)) / n) ∧ ∀ x, H x = h x + ψ (D x) - ψ x := by
  have hc : ∀ k : ℕ, Continuous fun x => h (D^[k] x) := fun k => h.continuous.comp (D.continuous.iterate k)
  refine ⟨⟨fun x => (∑ k ∈ Finset.range n, ((n:ℝ) - 1 - k) * h (D^[k] x)) / n, ?_⟩,
    ⟨fun x => (∑ k ∈ Finset.range n, h (D^[k] x)) / n, ?_⟩, fun x => rfl, fun x => ?_⟩
  · exact (continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)).div_const _
  · exact (continuous_finsetSum _ fun k _ => hc k).div_const _
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have : ∀ N : ℕ, ∑ k ∈ Finset.range N, h (D^[k] x) =
        N * h x + (∑ k ∈ Finset.range N, ((N:ℝ) - 1 - k) * h (D^[k] (D x))) -
          ∑ k ∈ Finset.range N, ((N:ℝ) - 1 - k) * h (D^[k] x) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have e1 : ∑ k ∈ Finset.range N, h (D^[k] (D x)) = ∑ k ∈ Finset.range N, h (D^[k] x) + h (D^[N] x) - h x := by
          have a := Finset.sum_range_succ (fun k => h (D^[k] x)) N
          have b := Finset.sum_range_succ' (fun k => h (D^[k] x)) N
          simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at b
          linarith
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        push_cast
        have e2 : ∀ z, ∑ k ∈ Finset.range N, ((N:ℝ) + 1 - 1 - k) * h (D^[k] z) =
            ∑ k ∈ Finset.range N, ((N:ℝ) - 1 - k) * h (D^[k] z) + ∑ k ∈ Finset.range N, h (D^[k] z) := fun z => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e2, e2, e1]
        linarith
    have := this n
    change (∑ k ∈ Finset.range n, h (D^[k] x)) / n = h x +
      (∑ k ∈ Finset.range n, ((n:ℝ) - 1 - k) * h (D^[k] (D x))) / n -
      (∑ k ∈ Finset.range n, ((n:ℝ) - 1 - k) * h (D^[k] x)) / n
    rw [this]; field_simp

end MO23793

open MO23793 MeasureTheory OMA.S_mo_23793_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_23793_c2.main := by
  intro M _ _ _ D φ h hφ n m hn hm
  obtain ⟨ψ, H, hH, hH2⟩ := avg D h n hn
  let H' : C(M, ℝ) := H - ContinuousMap.const M (m : ℝ)
  let φ' : C(M, UnitAddCircle) := ⟨fun x => φ x + (ψ x : UnitAddCircle),
    φ.continuous.add ((AddCircle.continuous_mk' _).comp ψ.continuous)⟩
  have b : ∀ x, 0 < H' x ∧ H' x < 1 := fun x => by
    have := hm x
    rw [← hH] at this
    change 0 < H x - m ∧ H x - m < 1
    constructor <;> linarith [this.1, this.2]
  have e' : ∀ x, H' x = h x + ψ (D x) - ψ x - m := fun x => by
    change H x - m = _; rw [hH2]
  obtain ⟨f, g, C, h1, h2, h3, h4⟩ := data D φ' H' (fun x => by
    change φ (D x) + (ψ (D x) : UnitAddCircle) = φ x + (ψ x : UnitAddCircle) + (H' x : UnitAddCircle)
    have zm : ((m : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩
    rw [e', hφ, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add, zm]; abel) b
  refine ⟨f, g, ?_⟩
  intro A _ _ _ _ π u hu
  obtain ⟨p1, p2⟩ := proj D f g h1 h2 h3 π u hu
  refine ⟨p1, p2, ?_⟩
  intro _ _ μ _ hμ t t1 t2 t3
  have int : ∀ k : C(M, ℝ), Integrable k μ := fun k =>
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inv : ∀ k : C(M, ℝ), ∫ x, k (D x) ∂μ = ∫ x, k x ∂μ := fun k =>
    hμ.integral_comp D.measurableEmbedding k
  have intD : ∀ k : C(M, ℝ), Integrable (fun x => k (D x)) μ := fun k => int (k.comp (D : C(M, M)))
  have i1 : ∫ x, f x ∂μ = ∫ x, H' x ∂μ := by
    rw [← inv f]
    simp_rw [h4]
    rw [integral_sub (f := fun x => H' x + C (D x)) ((int H').add (intD C)) (int C), integral_add (int H') (intD C), inv C]; ring
  have i2 : ∫ x, H' x ∂μ = (∫ x, h x ∂μ) - m := by
    simp_rw [e']
    rw [integral_sub (f := fun x => h x + ψ (D x) - ψ x) (((int h).add (intD ψ)).sub (int ψ)) (integrable_const _),
      integral_sub (f := fun x => h x + ψ (D x)) ((int h).add (intD ψ)) (int ψ), integral_add (int h) (intD ψ), inv ψ]; simp
  have tp : t (rieffel π u f g) = ((∫ x, h x ∂μ) - m : ℝ) := by
    unfold rieffel
    rw [map_add, map_add, t2, t3, t1, zero_add, add_zero, ← i2, ← i1]
    exact integral_ofReal
  have pos : ∀ k : C(M, ℝ), (∀ x, 0 < k x) → 0 < ∫ x, k x ∂μ := fun k hk => by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hk x).le) (int k)]
    have : Function.support k = Set.univ := Set.eq_univ_of_forall fun x => (hk x).ne'
    rw [this]; simp
  have q1 : 0 < (∫ x, h x ∂μ) - m := i2 ▸ pos H' fun x => (b x).1
  have q2 : (∫ x, h x ∂μ) - m < 1 := by
    have := pos (ContinuousMap.const M 1 - H') fun x => sub_pos.2 (b x).2
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at this
    rw [integral_sub (integrable_const _) (int H'), i2] at this
    simp at this; linarith
  refine ⟨tp, q1, q2, fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0, map_zero] at tp
    have : (0:ℝ) = (∫ x, h x ∂μ) - m := by exact_mod_cast tp
    linarith
  · have t11 : t 1 = 1 := by
      rw [← map_one π, t1]; simp
    rw [h0, t11] at tp
    have : (1:ℝ) = (∫ x, h x ∂μ) - m := by exact_mod_cast tp
    linarith
