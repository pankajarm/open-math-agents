import OMAStatements.S_mo_457329_c2
import Mathlib

namespace W12a
open OMA.S_mo_457329_c2 MeasureTheory

/-- jointly continuous paths defined for all real times -/
def J (f g : ℝ × ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ → ℝ, Continuous (fun q : ℝ × (ℝ × ℝ) => γ q.1 q.2) ∧ γ 0 = f ∧ γ 1 = g ∧ ∀ s, γ s ∈ E

lemma disc_compact : IsCompact disc := by
  have hc : IsClosed disc := by
    unfold disc; exact isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := ((1 : ℝ), (1 : ℝ)))).of_isClosed_subset hc ?_
  rintro ⟨x, y⟩ h
  simp only [disc, Set.mem_ofPred_eq] at h
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma J.joined {f g} (h : J f g) : JoinedBy E f g := by
  obtain ⟨γ, hc, h0, h1, hE⟩ := h
  refine ⟨γ, h0, h1, fun s _ => hE s, fun s _ => ?_⟩
  have hcont : Continuous (fun t => dist1 (γ t) (γ s)) := by
    unfold dist1
    apply continuous_parametric_integral_of_continuous (μ := volume) (s := disc) _ disc_compact
    have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => γ s q.2) :=
      hc.comp (continuous_const.prodMk continuous_snd)
    exact (hc.sub h2).abs
  have := (hcont.tendsto s).mono_left (nhdsWithin_le_nhds (s := Set.Icc (0:ℝ) 1))
  simpa [dist1] using this

lemma J.trans {f g h} (h1 : J f g) (h2 : J g h) : J f h := by
  obtain ⟨a, ac, a0, a1, aE⟩ := h1
  obtain ⟨b, bc, b0, b1, bE⟩ := h2
  refine ⟨fun s p => if s ≤ 1/2 then a (2*s) p else b (2*s-1) p, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
    · exact ac.comp (f := fun q : ℝ × (ℝ × ℝ) => (2*q.1, q.2)) (by fun_prop)
    · exact bc.comp (f := fun q : ℝ × (ℝ × ℝ) => (2*q.1-1, q.2)) (by fun_prop)
    · rintro ⟨s, p⟩ hs
      simp only at hs ⊢
      subst hs; norm_num [a1, b0]
  · funext p; norm_num [a0]
  · funext p; norm_num [b1]
  · intro s
    by_cases hs : s ≤ 1/2
    · simpa only [hs, if_true] using aE (2*s)
    · simpa only [hs, if_false] using bE (2*s-1)

/-- translating an idempotent to zero -/
lemma J_translate {f} (hf : f ∈ A) {e : ℝ} (he : f (e, e) = e) :
    J f (fun p => f (p.1 + e, p.2 + e) - e) := by
  have fc : Continuous f := continuousOn_univ.1 hf.1.continuousOn
  refine ⟨fun s p => f (p.1 + s*e, p.2 + s*e) - s*e, by fun_prop, by simp, by simp, fun s => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro p _
    have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1 + s*e, p.2 + s*e)) p :=
      (analyticAt_fst.add analyticAt_const).prod (analyticAt_snd.add analyticAt_const)
    have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ => f (p.1 + s*e, p.2 + s*e)) p :=
      AnalyticAt.fun_comp (g := f) (f := fun p : ℝ × ℝ => (p.1 + s*e, p.2 + s*e)) (hf.1 _ (Set.mem_univ _)) h1
    exact h2.sub analyticAt_const
  · intro x y z
    simp only [sub_add_cancel, hf.2]
  · exact ⟨e - s*e, by simp [he]⟩

/-- the scaling path towards the linear part -/
noncomputable def sc (f : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ := ∫ u in (0:ℝ)..1, fderiv ℝ f ((u*s) • p) p

lemma sc_eq {f} (hf : f ∈ A) (h0 : f (0, 0) = 0) (s : ℝ) (p : ℝ × ℝ) : s * sc f s p = f (s • p) := by
  have fd : ∀ p, DifferentiableAt ℝ f p := fun p => (hf.1 p (Set.mem_univ p)).differentiableAt
  have dc : Continuous (fderiv ℝ f) := continuousOn_univ.1 hf.1.fderiv.continuousOn
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => f ((u*s) • p)) (s * fderiv ℝ f ((u*s) • p) p) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (u*s) • p) ((1*s) • p) u := ((hasDerivAt_id u).mul_const s).smul_const p
    have := (fd ((u*s) • p)).hasFDerivAt.comp_hasDerivAt u h1
    simpa [Function.comp_def] using this
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  unfold sc; rw [hi]
  simp [show (0 : ℝ × ℝ) = (0, 0) from rfl, h0]

lemma sc_cont {f} (hf : f ∈ A) : Continuous (fun q : ℝ × (ℝ × ℝ) => sc f q.1 q.2) := by
  have dc : Continuous (fderiv ℝ f) := continuousOn_univ.1 hf.1.fderiv.continuousOn
  unfold sc
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
  simp only [Function.uncurry_def]
  exact (dc.comp (by fun_prop)).clm_apply (by fun_prop)

lemma sc_zero (f) (p : ℝ × ℝ) : sc f 0 p = fderiv ℝ f 0 p := by simp [sc]

lemma sc_assoc {f} (hf : f ∈ A) (h0 : f (0, 0) = 0) (s x y z : ℝ) :
    sc f s (sc f s (x, y), z) = sc f s (x, sc f s (y, z)) := by
  have hc := sc_cont hf
  have key : ∀ s : ℝ, s ∈ ({0}ᶜ : Set ℝ) → sc f s (sc f s (x, y), z) = sc f s (x, sc f s (y, z)) := by
    intro s hs
    have hs : s ≠ 0 := by simpa using hs
    apply mul_left_cancel₀ hs
    rw [sc_eq hf h0, sc_eq hf h0]
    simp only [Prod.smul_mk, smul_eq_mul, sc_eq hf h0]
    exact hf.2 _ _ _
  have c1 : ∀ a b : ℝ, Continuous (fun s => sc f s (a, b)) := fun a b => hc.comp (f := fun s : ℝ => (s, (a, b))) (by fun_prop)
  have c2 : Continuous (fun s => sc f s (sc f s (x, y), z)) :=
    hc.comp (f := fun s : ℝ => (s, (sc f s (x, y), z))) (continuous_id.prodMk ((c1 x y).prodMk continuous_const))
  have c3 : Continuous (fun s => sc f s (x, sc f s (y, z))) :=
    hc.comp (f := fun s : ℝ => (s, (x, sc f s (y, z)))) (continuous_id.prodMk (continuous_const.prodMk (c1 y z)))
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) c2 c3 key) s

lemma sc_mem {f} (hf : f ∈ A) (h0 : f (0, 0) = 0) (s : ℝ) : sc f s ∈ E := by
  refine ⟨⟨?_, sc_assoc hf h0 s⟩, 0, ?_⟩
  · by_cases hs : s = 0
    · subst hs
      have : sc f 0 = fun p => fderiv ℝ f 0 p := funext (sc_zero f)
      rw [this]; exact fun p _ => (fderiv ℝ f 0).analyticAt p
    · have : sc f s = fun p => s⁻¹ * f (s • p) := by
        funext p; rw [← sc_eq hf h0 s p]; field_simp
      rw [this]; intro p _
      have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ => s • p) p := ((s • ContinuousLinearMap.id ℝ (ℝ × ℝ))).analyticAt p
      exact analyticAt_const.mul (AnalyticAt.fun_comp (g := f) (f := fun p : ℝ × ℝ => s • p) (hf.1 _ (Set.mem_univ _)) h1)
  · have : ((0:ℝ), (0:ℝ)) = (0 : ℝ × ℝ) := rfl
    simp [sc, this]

lemma J.symm {f g} (h : J f g) : J g f := by
  obtain ⟨a, ac, a0, a1, aE⟩ := h
  exact ⟨fun s => a (1 - s), ac.comp (f := fun q : ℝ × (ℝ × ℝ) => (1-q.1, q.2)) (by fun_prop), by simp [a1], by simp [a0], fun s => aE _⟩

lemma J_scale {f} (hf : f ∈ A) (h0 : f (0, 0) = 0) : J f (fun p => fderiv ℝ f 0 p) := by
  refine J.symm ⟨sc f, sc_cont hf, funext (sc_zero f), ?_, sc_mem hf h0⟩
  funext p; simpa using sc_eq hf h0 1 p

/-- bilinear families -/
lemma J_mul : J (fun _ => 0) (fun p => p.1 * p.2) :=
  ⟨fun t p => t * (p.1 * p.2), by fun_prop, by simp, by simp, fun t =>
    ⟨⟨fun p _ => by fun_prop, fun x y z => by ring⟩, 0, by simp⟩⟩

lemma J_add : J (fun p => p.1 + p.2) (fun p => (p.1 + 1) * (p.2 + 1) - 1) :=
  ⟨fun t p => p.1 + p.2 + t * (p.1 * p.2), by fun_prop, by simp, by funext p; ring, fun t =>
    ⟨⟨fun p _ => (analyticAt_fst.add analyticAt_snd).add (analyticAt_const.mul (analyticAt_fst.mul analyticAt_snd)), fun x y z => by ring⟩, 0, by simp⟩⟩

lemma J_zero_add : J (fun _ => 0) (fun p => p.1 + p.2) := by
  have hm : (fun p : ℝ × ℝ => p.1 * p.2) ∈ A := ⟨fun p _ => by fun_prop, fun x y z => by ring⟩
  exact (J_mul.trans (J_translate hm (e := 1) (by norm_num))).trans J_add.symm

end W12a

open OMA.S_mo_457329_c2 W12a in
theorem OMA.solution : type_of% @OMA.S_mo_457329_c2.main := by
  rintro f ⟨hf, e, he⟩
  have h1 := J_translate hf he
  set g : ℝ × ℝ → ℝ := fun p => f (p.1 + e, p.2 + e) - e with hg
  have gA : g ∈ A := by
    obtain ⟨a, _, _, a1, aE⟩ := h1
    rw [← a1]; exact (aE 1).1
  have g0 : g (0, 0) = 0 := by simp [hg, he]
  have h2 := h1.trans (J_scale gA g0)
  set L := fderiv ℝ g 0
  have hL : ∀ x y : ℝ, L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1:ℝ), (0:ℝ)) + y • ((0:ℝ), (1:ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul]; simp
  have ha : ∀ x y z : ℝ, L (L (x, y), z) = L (x, L (y, z)) := by
    intro x y z
    have := sc_assoc gA g0 0 x y z
    simpa only [sc_zero] using this
  set a := L (1, 0)
  set b := L (0, 1)
  have a2 : a * a = a := by
    have := ha 1 0 0
    rw [hL (L (1,0)) 0, hL 1 (L (0,0)), hL 0 0] at this
    simpa using this
  have b2 : b * b = b := by
    have := ha 0 0 1
    rw [hL (L (0,0)) 1, hL 0 (L (0,1)), hL 0 0] at this
    simpa using this.symm
  have hfun : (fun p : ℝ × ℝ => L p) = fun p => p.1 * a + p.2 * b := by
    funext p; exact hL p.1 p.2
  rw [hfun] at h2
  have a3 : a = 0 ∨ a = 1 := by
    rcases eq_or_ne a 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by simpa using a2))
  have b3 : b = 0 ∨ b = 1 := by
    rcases eq_or_ne b 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by simpa using b2))
  rcases a3 with h | h <;> rcases b3 with h' | h' <;> simp only [h, h', mul_zero, mul_one, add_zero, zero_add] at h2
  · exact Or.inl (h2.trans J_zero_add).joined
  · exact Or.inr (Or.inr h2.joined)
  · exact Or.inr (Or.inl h2.joined)
  · exact Or.inl h2.joined
