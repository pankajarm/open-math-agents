import OMAStatements.S_mo_395376
import Mathlib

namespace OMA_H_O
open OMA.S_mo_395376 Set Filter Topology
open scoped ContDiff

/-- Differentiation under the integral keeps `C^n`. -/
lemma cd_int {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] :
    ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : H × ℝ → E), ContDiff ℝ n F → ContDiff ℝ n (fun x => ∫ t in (0:ℝ)..1, F (x, t)) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ F hF
    have hc : Continuous F := hF.continuous
    refine contDiff_zero.mpr ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => F (x, t)) hc 0 1
  | succ n ih =>
    intro E _ _ _ F hF
    have : ProperSpace H := FiniteDimensional.proper ℝ H
    have hc : Continuous F := hF.continuous
    let F' : H × ℝ → H →L[ℝ] E := fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hF' : ContDiff ℝ n F' :=
      (hF.fderiv_right (m := (n : ℕ∞ω)) (by push_cast; exact le_rfl)).clm_comp contDiff_const
    have hF'c : Continuous F' := hF'.continuous
    have hd : ∀ x, HasFDerivAt (fun x => ∫ t in (0:ℝ)..1, F (x, t))
        (∫ t in (0:ℝ)..1, F' (x, t)) x := by
      intro x
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
        (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hF'c.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x t => F (x, t)) (F' := fun x t => F' (x, t)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun y =>
          (hc.comp (Continuous.prodMk_right y)).aestronglyMeasurable
      · exact (hc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
      · exact (hF'c.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      · exact Eventually.of_forall fun t ht y hy => hC (y, t) ⟨hy, uIoc_subset_uIcc ht⟩
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun t _ y _ => ?_
        have h1 : HasFDerivAt F (fderiv ℝ F (y, t)) (y, t) :=
          (hF.differentiable (by simp) (y, t)).hasFDerivAt
        exact h1.comp y (hasFDerivAt_prodMk_left y t)
    have hs : ContDiff ℝ ((n : ℕ∞ω) + 1) (fun x => ∫ t in (0:ℝ)..1, F (x, t)) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
      have : fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, F (x, t)) = fun x => ∫ t in (0:ℝ)..1, F' (x, t) :=
        funext fun x => (hd x).fderiv
      rw [this]
      exact ih F' hF'
    exact_mod_cast hs

/-- First order Taylor formula with integral remainder. -/
lemma taylor {d : ℕ} {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (a v : Point d) :
    f (a + v) - f a = ∫ t in (0:ℝ)..1, fderiv ℝ f (a + t • v) v := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f (a + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add a
    exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
  have hc : Continuous fun t : ℝ => fderiv ℝ f (a + t • v) v :=
    ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _)]
  simp

/-- Polynomials of degree at most `m` in `x` with coefficients continuous in the parameter. -/
inductive P (T : Type) [TopologicalSpace T] (d : ℕ) : ℕ → (T → Point d → ℝ) → Prop
  | const (m : ℕ) (c : T → ℝ) (hc : Continuous c) : P T d m (fun t _ => c t)
  | add {m : ℕ} {F G : T → Point d → ℝ} : P T d m F → P T d m G →
      P T d m (fun t x => F t x + G t x)
  | smul {m : ℕ} {F : T → Point d → ℝ} (c : T → ℝ) (hc : Continuous c) : P T d m F →
      P T d m (fun t x => c t * F t x)
  | coord {m : ℕ} {F : T → Point d → ℝ} (i : Fin d) : P T d m F →
      P T d (m+1) (fun t x => x i * F t x)

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

lemma P.up {d m : ℕ} {F : T → Point d → ℝ} (h : P T d m F) : P T d (m+1) F := by
  induction h with
  | const m c hc => exact .const _ c hc
  | add _ _ h1 h2 => exact .add h1 h2
  | smul c hc _ h => exact .smul c hc h
  | coord i _ h => exact .coord i h

lemma P.comp {d m : ℕ} {F : T → Point d → ℝ} (h : P T d m F) {φ : S → T} (hφ : Continuous φ) :
    P S d m (fun s => F (φ s)) := by
  induction h with
  | const m c hc => exact .const _ _ (hc.comp hφ)
  | add _ _ h1 h2 => exact .add h1 h2
  | smul c hc _ h => exact .smul (fun s => c (φ s)) (hc.comp hφ) h
  | coord i _ h => exact .coord i h

lemma P.subst {d m : ℕ} {F : T → Point (d+d) → ℝ} (h : P T (d+d) m F) {c : T → Point d}
    (hc : Continuous c) : P T d m (fun t x => F t (Fin.append (c t) x)) := by
  induction h with
  | const m c hc => exact .const _ _ hc
  | add _ _ h1 h2 => exact .add h1 h2
  | smul c hc _ h => exact .smul c hc h
  | coord i _ h =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (P.smul (fun t => c t i) (by fun_prop) h).up
    · simp only [Fin.append_right]
      exact .coord i h

lemma P.sum {d m : ℕ} {ι : Type} (s : Finset ι) (F : ι → T → Point d → ℝ)
    (h : ∀ i, P T d m (F i)) : P T d m (fun t x => ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.const (T := T) (d := d) m (fun _ => 0) continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a) ih

/-- Averaged partial derivative on the segment between the two halves of `z`. -/
noncomputable def avg {d : ℕ} (f : Point d → ℝ) (i : Fin d) (z : Point (d+d)) : ℝ :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f ((fun j => z (Fin.castAdd d j)) +
    t • fun j => z (Fin.natAdd d j) - z (Fin.castAdd d j)) (Pi.single i 1)

lemma avg_cd {d k : ℕ} {f : Point d → ℝ} (hf : ContDiff ℝ ((k+1 : ℕ) : ℕ∞ω) f) (i : Fin d) :
    ContDiff ℝ k (avg f i) := by
  refine cd_int k (fun q : Point (d+d) × ℝ => fderiv ℝ f ((fun j => q.1 (Fin.castAdd d j)) +
    q.2 • fun j => q.1 (Fin.natAdd d j) - q.1 (Fin.castAdd d j)) (Pi.single i 1)) ?_
  have h1 : ContDiff ℝ k (fderiv ℝ f) :=
    hf.fderiv_right (m := (k : ℕ∞ω)) (by push_cast; exact le_rfl)
  refine (h1.comp ?_).clm_apply contDiff_const
  fun_prop

lemma avg_eq {d : ℕ} {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (a x : Point d) :
    f x = f a + ∑ i, (x i - a i) * avg f i (Fin.append a x) := by
  have h := taylor hf a (x - a)
  rw [add_sub_cancel] at h
  have h2 : ∀ t : ℝ, fderiv ℝ f (a + t • (x - a)) (x - a) =
      ∑ i, (x i - a i) * fderiv ℝ f (a + t • (x - a)) (Pi.single i 1) := by
    intro t
    refine (congrArg (fderiv ℝ f (a + t • (x - a))) (pi_eq_sum_univ' (x - a))).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Pi.sub_apply]
  simp only [h2] at h
  rw [intervalIntegral.integral_finset_sum] at h
  · simp only [intervalIntegral.integral_const_mul] at h
    simp only [avg, Fin.append_left, Fin.append_right]
    have : (fun j => x j - a j) = x - a := rfl
    simp only [this]
    linarith
  · intro i _
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
      continuous_const)

/-- Interpolation at `k+1` nodes, possibly repeated, with continuous coefficients. -/
lemma interp : ∀ (k d : ℕ) (f : Point d → ℝ), ContDiff ℝ k f →
    ∃ F, P (Fin (k+1) → Point d) d k F ∧ ∀ p j, f (p j) = F p (p j) := by
  intro k
  induction k with
  | zero =>
    intro d f hf
    have hc : Continuous f := hf.continuous
    have hc0 : Continuous fun p : Fin (0+1) → Point d => f (p 0) := hc.comp (continuous_apply 0)
    refine ⟨fun p _ => f (p 0), .const 0 _ hc0, ?_⟩
    intro p j
    rw [show j = 0 from Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)]
  | succ k ih =>
    intro d f hf
    choose G hG hG2 using fun i => ih (d+d) (avg f i) (avg_cd hf i)
    let φ : (Fin (k+1+1) → Point d) → Fin (k+1) → Point (d+d) :=
      fun p j => Fin.append (p 0) (p j.succ)
    have hφ : Continuous φ := by
      refine continuous_pi fun j => continuous_pi fun l => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [φ, Fin.append_left]; fun_prop
      · simp only [φ, Fin.append_right]; fun_prop
    have hQ : ∀ i, P (Fin (k+1+1) → Point d) d k (fun p x => G i (φ p) (Fin.append (p 0) x)) :=
      fun i => ((hG i).comp hφ).subst (continuous_apply 0)
    refine ⟨fun p x => f (p 0) + ∑ i, (x i * G i (φ p) (Fin.append (p 0) x) +
      (- p 0 i) * G i (φ p) (Fin.append (p 0) x)), ?_, ?_⟩
    · refine .add (.const _ _ (hf.continuous.comp (continuous_apply (A := fun _ => Point d) 0))) (P.sum _ _ fun i => ?_)
      exact .add (.coord i (hQ i)) (P.smul (fun p => - p 0 i) (by fun_prop) (hQ i)).up
    · intro p j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only
        rw [Finset.sum_eq_zero fun i _ => by ring, add_zero]
      · have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        rw [avg_eq h1 (p 0) (p j.succ)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hG2 i (φ p) j
        change avg f i (Fin.append (p 0) (p j.succ)) = G i (φ p) (Fin.append (p 0) (p j.succ)) at this
        rw [this]; ring

lemma ext_of_P {I J : Type} [TopologicalSpace J] {k d : ℕ} {e : I → J}
    {p : J → Fin (k+1) → Point d} {w : I → Fin (k+1) → ℝ} (hm : Moments e p w)
    {τ : J → T} (hτ : Continuous τ) {m : ℕ} {F : T → Point d → ℝ} (h : P T d m F) :
    ∀ (m' : ℕ) (a : Fin m' → Fin d), m + m' ≤ k →
      Extends e (fun i => ∑ j, w i j * (mono a (p (e i) j) * F (τ (e i)) (p (e i) j))) := by
  induction h with
  | const m c hc =>
    intro m' a hk
    obtain ⟨b, hb, hb2⟩ := hm m' (by omega) a
    refine ⟨fun x => c (τ x) * b x, (hc.comp hτ).mul hb, fun i => ?_⟩
    simp only [hb2, stencil, Finset.mul_sum, Function.comp]
    exact Finset.sum_congr rfl fun j _ => by ring
  | add _ _ h1 h2 =>
    intro m' a hk
    obtain ⟨b, hb, hb2⟩ := h1 m' a hk
    obtain ⟨c, hc, hc2⟩ := h2 m' a hk
    refine ⟨fun x => b x + c x, hb.add hc, fun i => ?_⟩
    simp only [hb2, hc2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | smul c hc _ h =>
    intro m' a hk
    obtain ⟨b, hb, hb2⟩ := h m' a hk
    refine ⟨fun x => c (τ x) * b x, (hc.comp hτ).mul hb, fun i => ?_⟩
    simp only [hb2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  | coord l _ h =>
    intro m' a hk
    obtain ⟨b, hb, hb2⟩ := h (m'+1) (Fin.cons l a) (by omega)
    refine ⟨b, hb, fun i => ?_⟩
    rw [hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mono, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

lemma part2 (k d : ℕ) (I J : Type) [TopologicalSpace J] (e : I → J)
    (p : J → Fin (k+1) → Point d) (hp : Continuous p) (w : I → Fin (k+1) → ℝ) :
    (∀ f : Point d → ℝ, ContDiff ℝ k f → Extends e (stencil (p ∘ e) w f)) ↔ Moments e p w := by
  constructor
  · intro h m _ a
    refine h _ ?_
    unfold mono
    fun_prop
  · intro hm f hf
    obtain ⟨F, hF, hF2⟩ := interp k d f hf
    obtain ⟨b, hb, hb2⟩ := ext_of_P hm hp hF 0 Fin.elim0 (by omega)
    refine ⟨b, hb, fun i => ?_⟩
    rw [hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mono, hF2 (p (e i)) j]

lemma part1 (n d : ℕ) (ι : Type) (A : Config n d → ι → ℝ) (hA : Continuous A) :
      IsEmbedding (graphMap A) ∧ IsComplete (closure (range (graphMap A))) ∧
      ∀ (J : Type) [TopologicalSpace J] (e : Config n d → J), DenseRange e →
        ∀ p : J → Fin n → Point d, Continuous p → (∀ i, p (e i) = i.val) →
        ((∀ r : ι, Extends e (fun i => A i r)) ↔
          ∃! G : J → (Fin n → Point d) × (ι → ℝ), Continuous G ∧
            (∀ i, G (e i) = graphMap A i) ∧ (∀ j, (G j).1 = p j) ∧
            ∀ j, G j ∈ closure (range (graphMap A))) := by
  have hg : Continuous (graphMap A) := continuous_subtype_val.prodMk hA
  refine ⟨?_, isClosed_closure.isComplete, ?_⟩
  · exact IsEmbedding.of_comp hg continuous_fst IsEmbedding.subtypeVal
  · intro J _ e he p hp hpe
    constructor
    · intro h
      choose b hb hb2 using h
      have hG : Continuous fun j => (p j, fun r => b r j) := hp.prodMk (continuous_pi hb)
      have hGe : ∀ i, (p (e i), fun r => b r (e i)) = graphMap A i := fun i =>
        Prod.ext (hpe i) (funext fun r => hb2 r i)
      refine ⟨fun j => (p j, fun r => b r j), ⟨hG, hGe, fun _ => rfl, fun j => ?_⟩, ?_⟩
      · refine map_mem_closure (f := fun j => (p j, fun r => b r j)) hG (he j) ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨i, (hGe i).symm⟩
      · rintro G' ⟨h1, h2, _, _⟩
        exact he.equalizer h1 hG (funext fun i => (h2 i).trans (hGe i).symm)
    · rintro ⟨G, ⟨h1, h2, _, _⟩, _⟩ r
      exact ⟨fun j => (G j).2 r, by fun_prop, fun i => congrFun (congrArg Prod.snd (h2 i)) r⟩

lemma part3 (k d : ℕ) (w : Config (k+1) d → Fin (k+1) → ℝ) (hw : Continuous w) :
      Continuous (dataMap w) ∧ ∀ f : Point d → ℝ, ContDiff ℝ k f →
        Extends (graphMap (dataMap w)) (stencil Subtype.val w f) := by
  refine ⟨?_, ?_⟩
  · refine continuous_pi fun a => ?_
    unfold dataMap stencil mono
    refine continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hw).mul ?_
    refine continuous_finset_prod _ fun l _ => ?_
    exact (continuous_apply _).comp ((continuous_apply j).comp continuous_subtype_val)
  · refine (part2 k d _ _ (graphMap (dataMap w)) Prod.fst continuous_fst w).mpr ?_
    intro m hm a
    exact ⟨fun z => z.2 ⟨⟨m, by omega⟩, a⟩, by fun_prop, fun i => rfl⟩

lemma part4 (d : ℕ) (f : Point d → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (quotientAt f) := by
  have h : quotientAt f = fun z => ∫ t in (0:ℝ)..1, fderiv ℝ f (z.1 + t • z.2.2 • z.2.1) z.2.1 := by
    funext z
    unfold quotientAt
    split_ifs with h0
    · simp [h0]
    · rw [taylor hf]
      simp only [map_smul, smul_eq_mul, intervalIntegral.integral_const_mul]
      field_simp
  rw [h]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : Point d × Point d × ℝ) (t : ℝ) => fderiv ℝ f (z.1 + t • z.2.2 • z.2.1) z.2.1) ?_ 0 1
  exact ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply (by fun_prop)

lemma part7 : ¬ ∃ G : (ℝ × (Fin 3 → Point 2)) → ℝ,
      ContinuousAt G (0, triangle 0) ∧ ∀ h : ℝ, 0 < h → ∀ u : ℝ,
        G (h, triangle u) = secondY h (h • triangle u) := by
  rintro ⟨G, hG, hs⟩
  have hv : ∀ h : ℝ, 0 < h → ∀ u : ℝ, G (h, triangle u) = - 2 * u / h := by
    intro h hh u
    rw [hs h hh u]
    have e1 : (2 : Fin 3) ≠ 1 := by decide
    have e2 : (0 : Fin 3) ≠ 1 := by decide
    simp [secondY, triangle, e1]
    field_simp
  have ht : Continuous triangle := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold triangle
    split_ifs <;> fun_prop
  have hl : ∀ c : ℝ, Tendsto (fun h : ℝ => G (h, triangle (c * h))) (𝓝[>] 0)
      (𝓝 (G (0, triangle 0))) := by
    intro c
    have h1 : Continuous fun h : ℝ => (h, triangle (c * h)) := by fun_prop
    have h2 := h1.tendsto 0
    rw [mul_zero] at h2
    exact (hG.tendsto.comp h2).mono_left nhdsWithin_le_nhds
  have hc : ∀ c : ℝ, G (0, triangle 0) = -2 * c := by
    intro c
    refine tendsto_nhds_unique (hl c) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : h ≠ 0 := ne_of_gt hh
    rw [hv h hh]
    field_simp
  have h0 := hc 0
  have h1 := hc 1
  linarith

end OMA_H_O

open OMA.S_mo_395376 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_395376.main := by
  refine ⟨part1, part2, part3, part4, ?_, ?_, part7⟩
  · rintro ⟨g, hg⟩
    have h1 := hg 0 1 (by norm_num)
    have h2 := hg 1 0 (by norm_num)
    norm_num at h1 h2
    linarith [h1.1, h1.2, h2.2]
  · intro u h hh i j hij
    have h2 : h * (i.val : ℝ) = h * (j.val : ℝ) := by
      have := congrFun hij 0
      simpa [triangle] using this
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hh.ne' h2)
