import OMAStatements.S_mo_481185
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X481185

open OMA.S_mo_481185

lemma hs (F : Fin 6 → ℝ) (i : Fin 6) : hodgeStar4 F i = F (i + 3) := by
  fin_cases i <;> rfl

lemma asd_apply (F : Fin 6 → ℝ) (i : Fin 6) : asdPart F i = (F i - F (i + 3)) / 2 := by
  simp only [asdPart, hs]

lemma hh (F : Fin 6 → ℝ) : hodgeStar4 (hodgeStar4 F) = F := by
  funext i; fin_cases i <;> rfl

lemma f6 : ((0 : Fin 6) + 3 = 3) ∧ ((1 : Fin 6) + 3 = 4) ∧ ((2 : Fin 6) + 3 = 5) ∧
    ((3 : Fin 6) + 3 = 0) ∧ ((4 : Fin 6) + 3 = 1) ∧ ((5 : Fin 6) + 3 = 2) := by decide

lemma ident (F : Fin 6 → ℝ) :
    formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) := by
  simp only [formNormSq, formInner, asd_apply, hs, Fin.sum_univ_six, f6]
  ring

lemma asd_zero_iff (F : Fin 6 → ℝ) : formNormSq (asdPart F) = 0 ↔ hodgeStar4 F = F := by
  constructor
  · intro h
    have h2 : ∀ i ∈ Finset.univ, asdPart F i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h
    funext i
    have := h2 i (Finset.mem_univ _)
    have h3 : asdPart F i = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp only [asdPart] at h3
    linarith
  · intro h
    simp only [formNormSq, asdPart, h, sub_self, zero_div]
    simp

lemma part1a (F : Fin 6 → ℝ) :
    hodgeStar4 (hodgeStar4 F) = F ∧
      formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) ∧
      (formNormSq F = formInner F (hodgeStar4 F) ↔ hodgeStar4 F = F) := by
  refine ⟨hh F, ident F, ?_⟩
  rw [← asd_zero_iff]
  have := ident F
  constructor
  · intro h; linarith
  · intro h; linarith

lemma deriv_mul_zero {a b : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' 0) (ha0 : a 0 = 0)
    (hb : ContinuousAt b 0) : HasDerivAt (fun t => a t * b t) (a' * b 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at ha ⊢
  have h2 : Tendsto (fun t => b (0 + t)) (𝓝[≠] (0 : ℝ)) (𝓝 (b 0)) := by
    have : Tendsto (fun t : ℝ => 0 + t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := (continuous_const_add (0 : ℝ)).tendsto 0
      simp only [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact hb.tendsto.comp this
  refine (ha.mul h2).congr' (Eventually.of_forall fun t => ?_)
  simp only [ha0, smul_eq_mul, sub_zero]
  ring

lemma part1b (F F' : ℝ → Fin 6 → ℝ) (Q : ℝ)
    (hF : ∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t)
    (hc : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) 0)
    (hQ : ∀ t : ℝ, formInner (F t) (hodgeStar4 (F t)) = Q)
    (h0 : hodgeStar4 (F 0) = F 0) :
    (∀ t : ℝ, HasDerivAt (fun s => formNormSq (F s))
        (4 * formInner (asdPart (F t)) (asdPart (F' t))) t) ∧
      HasDerivAt (fun t => formNormSq (F t)) 0 0 ∧
      HasDerivAt (fun t => 4 * formInner (asdPart (F t)) (asdPart (F' t)))
        (4 * formNormSq (asdPart (F' 0))) 0 ∧
      (4 * formNormSq (asdPart (F' 0)) = 0 ↔ hodgeStar4 (F' 0) = F' 0) := by
  have hE : ∀ t, HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t := by
    intro t
    have hd : HasDerivAt (fun s => formNormSq (F s)) (∑ i : Fin 6, 2 * F t i * F' t i) t := by
      unfold formNormSq
      apply HasDerivAt.fun_sum
      intro i _
      exact ((hF t i).fun_pow 2).congr_deriv
        (by rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one])
    have hq : HasDerivAt (fun s => formInner (F s) (hodgeStar4 (F s)))
        (∑ i : Fin 6, (F' t i * F t (i + 3) + F t i * F' t (i + 3))) t := by
      simp only [formInner, hs]
      apply HasDerivAt.fun_sum
      intro i _
      exact (hF t i).mul (hF t (i + 3))
    have hq0 : HasDerivAt (fun s => formInner (F s) (hodgeStar4 (F s))) 0 t := by
      have : (fun s => formInner (F s) (hodgeStar4 (F s))) = fun _ => Q := funext hQ
      rw [this]; exact hasDerivAt_const _ _
    have heq := hq.unique hq0
    convert hd using 1
    simp only [formInner, asd_apply, Fin.sum_univ_six, f6] at heq ⊢
    linear_combination (-1 : ℝ) * heq
  have ha0 : ∀ i, asdPart (F 0) i = 0 := by
    intro i; simp only [asdPart]; rw [h0]; ring
  refine ⟨hE, ?_, ?_, ?_⟩
  · have := hE 0
    simp only [formInner, ha0, zero_mul, Finset.sum_const_zero, mul_zero] at this
    exact this
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
        HasDerivAt (fun t => asdPart (F t) i * asdPart (F' t) i)
          (asdPart (F' 0) i * asdPart (F' 0) i) 0 := by
      intro i _
      apply deriv_mul_zero
      · simp only [asd_apply]
        exact ((hF 0 i).sub (hF 0 (i + 3))).div_const 2
      · exact ha0 i
      · simp only [asd_apply]
        exact ((hc i).sub (hc (i + 3))).div_const 2
    have := (HasDerivAt.fun_sum hterm).const_mul 4
    simp only [formInner, formNormSq]
    refine this.congr_deriv ?_
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  · rw [← asd_zero_iff]
    constructor
    · intro h; linarith
    · intro h; rw [h]; ring

lemma part5 : (∀ k : ℕ, 1 ≤ k → (8 * k - 3 = 5 ↔ k = 1)) ∧
      (∀ k : ℕ, 3 ≤ k → 15 < 8 * k - 3) ∧
      (∀ k : ℕ, 4 ≤ k → 15 < 5 * k) :=
  ⟨fun k hk => by omega, fun k hk => by omega, fun k hk => by omega⟩


lemma hG (lam r : ℝ) (hl : 0 < lam) :
    HasDerivAt (fun r : ℝ => -(lam ^ 4 * (3 * r ^ 2 + lam ^ 2)) / (12 * (lam ^ 2 + r ^ 2) ^ 3))
      (lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) r := by
  have hne : lam ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hN : HasDerivAt (fun r : ℝ => -(lam ^ 4 * (3 * r ^ 2 + lam ^ 2)))
      (-(lam ^ 4 * (3 * (((2 : ℕ) : ℝ) * r ^ (2 - 1))))) r :=
    ((((hasDerivAt_pow 2 r).const_mul 3).add_const (lam ^ 2)).const_mul (lam ^ 4)).neg
  have hD0 : HasDerivAt (fun r : ℝ => lam ^ 2 + r ^ 2) (((2 : ℕ) : ℝ) * r ^ (2 - 1)) r :=
    (hasDerivAt_pow 2 r).const_add (lam ^ 2)
  have hD : HasDerivAt (fun r : ℝ => 12 * (lam ^ 2 + r ^ 2) ^ 3)
      (12 * (((3 : ℕ) : ℝ) * (lam ^ 2 + r ^ 2) ^ (3 - 1) * (((2 : ℕ) : ℝ) * r ^ (2 - 1)))) r :=
    (hD0.fun_pow 3).const_mul 12
  have key := hN.div hD (by positivity)
  refine key.congr_deriv ?_
  field_simp
  ring

lemma part2 (lam : ℝ) (hl : 0 < lam) :
    (∀ R : ℝ, 0 ≤ R →
        (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
          1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3)) ∧
      Filter.Tendsto
        (fun R : ℝ => ∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
        Filter.atTop (nhds (1 / 12 : ℝ)) := by
  have hI : ∀ R : ℝ,
      (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
        1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) := by
    intro R
    have hc : Continuous (fun r : ℝ => lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG lam x hl)
      (hc.intervalIntegrable 0 R)]
    field_simp
    ring
  refine ⟨fun R _ => hI R, ?_⟩
  simp_rw [hI]
  have hT : Tendsto (fun R : ℝ => lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun R : ℝ => lam ^ 4 / (4 * R ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun R => by positivity
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ lam ^ 4 * (12 * lam ^ 6 + 36 * lam ^ 4 * R ^ 2 + 32 * lam ^ 2 * R ^ 4) := by
        positivity
      nlinarith [this]
  have := (tendsto_const_nhds (x := (1 / 12 : ℝ))).sub hT
  simpa using this

lemma hdist (x y : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => distSq4 (Function.update x μ s) y) (2 * (x μ - y μ)) (x μ) := by
  unfold distSq4
  have h : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun s => (Function.update x μ s ν - y ν) ^ 2)
        (2 * (x ν - y ν) * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν) (x μ) := by
    intro ν _
    have h1 := (hasDerivAt_pi.mp (hasDerivAt_update x μ (x μ))) ν
    refine ((h1.sub_const (y ν)).fun_pow 2).congr_deriv ?_
    simp [Function.update_eq_self]
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp [Pi.single_apply]

lemma dpos (x y : Fin 4 → ℝ) (h : x ≠ y) : 0 < distSq4 x y := by
  obtain ⟨ν, hν⟩ := Function.ne_iff.mp h
  unfold distSq4
  have h1 : 0 < (x ν - y ν) ^ 2 := by
    have : x ν - y ν ≠ 0 := sub_ne_zero.mpr hν
    positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun μ => (x μ - y μ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ ν))

lemma part3 (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ) (x : Fin 4 → ℝ)
    (hx : ∀ a : Fin k, x ≠ p a) :
    (∀ μ : Fin 4,
        HasDerivAt (fun s => tHooftPotential p lam (Function.update x μ s))
          (∑ a : Fin k, -(2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2)) (x μ)) ∧
      (∀ μ : Fin 4,
        HasDerivAt
          (fun s => ∑ a : Fin k,
            -(2 * lam a ^ 2 * (Function.update x μ s μ - p a μ) /
              distSq4 (Function.update x μ s) (p a) ^ 2))
          (∑ a : Fin k,
            2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
              distSq4 x (p a) ^ 3)
          (x μ)) ∧
      (∑ μ : Fin 4, ∑ a : Fin k,
        2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
          distSq4 x (p a) ^ 3) = 0 := by
  have hD : ∀ a, distSq4 x (p a) ≠ 0 := fun a => (dpos x (p a) (hx a)).ne'
  refine ⟨fun μ => ?_, fun μ => ?_, ?_⟩
  · unfold tHooftPotential
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro a _
    have h1 := (hasDerivAt_const (x μ) (lam a ^ 2)).div (hdist x (p a) μ)
      (by rw [Function.update_eq_self]; exact hD a)
    refine h1.congr_deriv ?_
    rw [Function.update_eq_self]
    have := hD a
    field_simp
    ring
  · simp only [Function.update_self]
    apply HasDerivAt.fun_sum
    intro a _
    have hn : HasDerivAt (fun s : ℝ => 2 * lam a ^ 2 * (s - p a μ)) (2 * lam a ^ 2 * 1) (x μ) :=
      ((hasDerivAt_id (x μ)).sub_const (p a μ)).const_mul _
    have hd2 := (hdist x (p a) μ).fun_pow 2
    have h1 := (hn.div hd2 (by rw [Function.update_eq_self]; exact pow_ne_zero _ (hD a))).neg
    refine h1.congr_deriv ?_
    rw [Function.update_eq_self]
    have := hD a
    field_simp
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    have := hD a
    simp only [distSq4, Fin.sum_univ_four] at this ⊢
    field_simp
    ring


lemma ev_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0) :
    f 0 = 0 :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.symm))

lemma keyO (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) (α : Fin k → ℝ) (β : Fin k → Fin 4 → ℝ)
    (h : ∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
      (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
        (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0)
    (b : Fin k) (ν : Fin 4) :
    ∃ O : ℝ → ℝ, ContinuousAt O 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * lam b * α b * t + 2 * lam b ^ 2 * β b ν + t ^ 3 * O t = 0 := by
  classical
  let term : Fin k → (Fin 4 → ℝ) → ℝ := fun a y =>
    α a * tHooftScaleDef p lam a y + ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ y
  have h' : ∀ y : Fin 4 → ℝ, (∀ a : Fin k, y ≠ p a) → ∑ a, term a y = 0 := by
    intro y hy
    simp only [term, Finset.sum_add_distrib]
    exact h y hy
  let e : Fin 4 → ℝ := Pi.single ν 1
  let x : ℝ → Fin 4 → ℝ := fun t => p b + t • e
  have hxc : Continuous x := by fun_prop
  have hx0 : x 0 = p b := by simp [x]
  have hDc : ∀ a, Continuous (fun t => distSq4 (x t) (p a)) := by
    intro a; unfold distSq4; fun_prop
  have hD0 : ∀ a ∈ Finset.univ.erase b, distSq4 (x 0) (p a) ≠ 0 := by
    intro a ha
    rw [hx0]
    exact (dpos _ _ (fun hh => (Finset.ne_of_mem_erase ha) (hp hh).symm)).ne'
  refine ⟨fun t => ∑ a ∈ Finset.univ.erase b, term a (x t), ?_, ?_⟩
  · refine tendsto_finsetSum _ (fun a ha => ?_)
    simp only [term, tHooftScaleDef, tHooftCenterDef]
    refine ContinuousAt.add (continuousAt_const.mul
      (continuousAt_const.div (hDc a).continuousAt (hD0 a ha))) ?_
    refine tendsto_finsetSum _ (fun μ _ => ?_)
    refine continuousAt_const.mul (ContinuousAt.div ?_ ((hDc a).continuousAt.pow 2)
      (pow_ne_zero _ (hD0 a ha)))
    exact continuousAt_const.mul (((continuous_apply μ).comp hxc).continuousAt.sub
      continuousAt_const)
  · have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    have hfar : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ a, a ≠ b → x t ≠ p a := by
      rw [Filter.eventually_all]
      intro a
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hh => absurd hab hh
      · have : x 0 ≠ p a := by rw [hx0]; exact fun hh => hab (hp hh).symm
        exact (hxc.continuousAt.eventually_ne this).filter_mono nhdsWithin_le_nhds
          |>.mono fun t ht _ => ht
    filter_upwards [hne, hfar] with t ht hfa
    have hall : ∀ a, x t ≠ p a := by
      intro a
      by_cases hab : a = b
      · subst hab
        intro hh
        have := congrFun hh ν
        simp [x, e] at this
        exact ht this
      · exact hfa a hab
    have hsum := h' (x t) hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum
    have hdiff : ∀ μ, x t μ - p b μ = t * e μ := by
      intro μ; simp [x]
    have hDb : distSq4 (x t) (p b) = t ^ 2 := by
      simp only [distSq4, hdiff, e, Pi.single_apply]
      simp
    have hcen : ∑ μ : Fin 4, β b μ * tHooftCenterDef p lam b μ (x t) =
        β b ν * (2 * lam b ^ 2 * t / (t ^ 2) ^ 2) := by
      simp only [tHooftCenterDef, hdiff, hDb, e, Pi.single_apply]
      rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [hμ]) (by simp)]
      simp
    have htb : term b (x t) = α b * (2 * lam b / t ^ 2) +
        β b ν * (2 * lam b ^ 2 * t / (t ^ 2) ^ 2) := by
      simp only [term, hcen, tHooftScaleDef, hDb]
    rw [htb] at hsum
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht
    have : t ^ 3 * (α b * (2 * lam b / t ^ 2) + β b ν * (2 * lam b ^ 2 * t / (t ^ 2) ^ 2) +
        ∑ a ∈ Finset.univ.erase b, term a (x t)) = 0 := by rw [hsum, mul_zero]
    rw [← this]
    field_simp

lemma part4 (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) (hl : ∀ a : Fin k, 0 < lam a) (α : Fin k → ℝ)
    (β : Fin k → Fin 4 → ℝ)
    (h : ∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
      (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
        (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0) :
    (∀ a : Fin k, α a = 0) ∧ (∀ a : Fin k, ∀ μ : Fin 4, β a μ = 0) := by
  have hβ : ∀ b ν, β b ν = 0 := by
    intro b ν
    obtain ⟨O, hO, hev⟩ := keyO k p lam hp α β h b ν
    have hc : ContinuousAt
        (fun t : ℝ => 2 * lam b * α b * t + 2 * lam b ^ 2 * β b ν + t ^ 3 * O t) 0 :=
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const).add
        ((continuousAt_id.pow 3).mul hO)
    have := ev_zero hc hev
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero] at this
    have hlb := hl b
    have : lam b ^ 2 * β b ν = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  refine ⟨fun b => ?_, hβ⟩
  obtain ⟨O, hO, hev⟩ := keyO k p lam hp α β h b 0
  have hc : ContinuousAt (fun t : ℝ => 2 * lam b * α b + t ^ 2 * O t) 0 :=
    continuousAt_const.add ((continuousAt_id.pow 2).mul hO)
  have hev2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * lam b * α b + t ^ 2 * O t = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htn
    rw [hβ b 0] at ht
    have htn' : t ≠ 0 := htn
    have : t * (2 * lam b * α b + t ^ 2 * O t) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 htn'
    · exact h1
  have := ev_zero hc hev2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero] at this
  have hlb := hl b
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 (by positivity)
  · exact h1

end OMA.X481185

theorem OMA.solution : type_of% @OMA.S_mo_481185.main :=
  ⟨⟨OMA.X481185.part1a, OMA.X481185.part1b⟩, OMA.X481185.part2, OMA.X481185.part3,
    OMA.X481185.part4, OMA.X481185.part5⟩
