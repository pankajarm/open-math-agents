import OMAStatements.S_mo_344465_c2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_344465_c2 Real intervalIntegral Topology
variable {g : Density} {l : ℝ} {f v : ℝ → ℝ}

private lemma arcPos (g : Density) : 0 < arc g 1 :=
  integral_pos zero_lt_one g.cont.continuousOn (fun t _ => (g.pos t).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, g.pos 0⟩

private lemma arcDeriv (g : Density) (t : ℝ) : HasDerivAt (arc g) (g.a t) t :=
  integral_hasDerivAt_right (g.cont.intervalIntegrable _ _)
    (g.cont.stronglyMeasurableAtFilter _ _) g.cont.continuousAt

private lemma freqLen (g : Density) (n : ℕ) :
    freq g n * arc g 1 = n * (2 * π) := div_mul_cancel₀ _ (arcPos g).ne'

private lemma freqNonneg (g : Density) (n : ℕ) : 0 ≤ freq g n :=
  div_nonneg (by positivity) (arcPos g).le

private lemma isMode (g : Density) (n : ℕ) (A B : ℝ) : Eigen g ((freq g n)^2)
    (fun t => A * cos (phase g n t) + B * sin (phase g n t)) := by
  let w := freq g n
  let p := phase g n
  have per (t : ℝ) : p (t+1) = p t + n * (2*π) := by
    have he : arc g (t+1) = arc g t + arc g 1 := by
      simpa only [arc, zero_add] using g.per.intervalIntegral_add_eq_add 0 t
        (fun a b => g.cont.intervalIntegrable a b)
    unfold p phase
    rw [he, mul_add, freqLen]
  have dp (t : ℝ) : HasDerivAt p (w*g.a t) t := (arcDeriv g t).const_mul w
  refine ⟨?_, fun t => w * (B * cos (p t) - A * sin (p t)), ?_, ?_, ?_⟩
  · intro t
    change A * cos (p (t+1)) + B * sin (p (t+1)) = _
    rw [per, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  · intro t
    simp only [per, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  · intro t
    apply (((dp t).cos.const_mul A).add ((dp t).sin.const_mul B)).congr_deriv
    ring
  · intro t
    apply ((((dp t).cos.const_mul B).sub ((dp t).sin.const_mul A)).const_mul w).congr_deriv
    change _ = -w^2 * (A * cos (p t) + B * sin (p t)) * g.a t
    ring

private lemma fixedFun (F : ℝ → ℝ) (d : ∀ t, HasDerivAt F 0 t) (t : ℝ) :
    F t = F 0 := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) t 0

private lemma nonpos (h : l ≤ 0) (hn : f ≠ 0)
    (pf : Function.Periodic f 1) (pv : Function.Periodic v 1)
    (df : ∀ t, HasDerivAt f (v t * g.a t) t)
    (dv : ∀ t, HasDerivAt v (-l * f t * g.a t) t) :
    l = 0 ∧ ∀ t, f t = f 0 := by
  let q (t : ℝ) := (v t ^ 2 + (-l) * f t ^ 2) * g.a t
  have hq (t) : 0 ≤ q t := mul_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (neg_nonneg.mpr h) (sq_nonneg _))) (g.pos t).le
  have de (t) : HasDerivAt (f * v) (q t) t :=
    ((df t).mul (dv t)).congr_deriv (by unfold q; ring)
  have mono : Monotone (f * v) := monotone_of_hasDerivAt_nonneg de hq
  have eq (t) : v t ^ 2 + (-l) * f t ^ 2 = 0 := by
    have hz : HasDerivAt (f * v) 0 t := by
      apply (hasDerivAt_const t ((f*v) t)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with x hx
      have l₁ := mono hx.1.le
      have l₂ := mono hx.2.le
      simp only [Pi.mul_apply, pf.sub_eq, pv.sub_eq] at l₁
      simp only [Pi.mul_apply, pf t, pv t] at l₂
      exact le_antisymm l₂ l₁
    exact (mul_eq_zero.mp ((de t).unique hz)).resolve_right (g.pos t).ne'
  have hv (t) : v t = 0 := by
    have hnn := mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (f t))
    nlinarith [eq t, sq_nonneg (v t)]
  have hf := fixedFun f (fun t => (df t).congr_deriv (by rw [hv, zero_mul]))
  have h0 : f 0 ≠ 0 := fun e => hn (funext fun t => (hf t).trans e)
  have hc := eq 0
  rw [hv, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hc
  exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ h0)),hf⟩

set_option maxHeartbeats 1300000 in
private lemma positiveCase (h : 0 < l) (hn : f ≠ 0)
    (pf : Function.Periodic f 1) (pv : Function.Periodic v 1)
    (df : ∀ t, HasDerivAt f (v t * g.a t) t)
    (dv : ∀ t, HasDerivAt v (-l * f t * g.a t) t) :
    ∃ (n : ℕ) (A B : ℝ), l = (freq g n)^2 ∧
      ∀ t, f t = A * cos (phase g n t) + B * sin (phase g n t) := by
  let w := √l
  have hw : 0 < w := sqrt_pos.mpr h
  have hw2 : w^2 = l := sq_sqrt h.le
  let u := fun t => v t / w
  let p := fun t => w * arc g t
  have dp t : HasDerivAt p (w * g.a t) t := (arcDeriv g t).const_mul w
  have du t : HasDerivAt u (-w * f t * g.a t) t := by
    apply ((dv t).div_const w).congr_deriv
    rw [← hw2, div_eq_iff hw.ne']
    ring
  have df' t : HasDerivAt f (w * u t * g.a t) t := by
    apply (df t).congr_deriv
    rw [show w * u t = v t from mul_div_cancel₀ _ hw.ne']
  have p0 : p 0 = 0 := by simp [p,arc]
  have eqA (t) : f t * cos (p t) - u t * sin (p t) = f 0 := by
    let F := fun s => f s * cos (p s) - u s * sin (p s)
    have d (s) : HasDerivAt F 0 s := by
      apply (((df' s).mul (dp s).cos).sub ((du s).mul (dp s).sin)).congr_deriv
      ring
    simpa [F,p0] using fixedFun F d t
  have eqB (t) : f t * sin (p t) + u t * cos (p t) = u 0 := by
    let F := fun s => f s * sin (p s) + u s * cos (p s)
    have d (s) : HasDerivAt F 0 s := by
      apply (((df' s).mul (dp s).sin).add ((du s).mul (dp s).cos)).congr_deriv
      ring
    simpa [F,p0] using fixedFun F d t
  have expand (t) : f t = f 0 * cos (p t) + u 0 * sin (p t) := by
    linear_combination cos (p t) * eqA t + sin (p t) * eqB t - f t * sin_sq_add_cos_sq (p t)
  have nz : (f 0)^2 + (u 0)^2 ≠ 0 := by
    intro hz
    have hf0 : f 0 = 0 := by nlinarith [sq_nonneg (u 0)]
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (f 0)]
    exact hn (funext fun t => by simpa [hf0,hu0] using expand t)
  have hcos : cos (p 1) = 1 := by
    have a := eqA 1
    have b := eqB 1
    have hf : f 1 = f 0 := by simpa using pf 0
    have hv : u 1 = u 0 := by change v 1 / w = v 0 / w; rw [show v 1 = v 0 by simpa using pv 0]
    rw [hf,hv] at a b
    apply mul_left_cancel₀ nz
    linear_combination f 0 * a + u 0 * b
  obtain ⟨m,hm⟩ := (cos_eq_one_iff _).mp hcos
  have hm0 : 0 ≤ (m : ℝ) := by
    have hp : 0 < p 1 := mul_pos hw (arcPos g)
    rw [← hm] at hp
    exact (pos_of_mul_pos_left hp (by positivity)).le
  have he : freq g m.toNat = w := by
    apply mul_right_cancel₀ (arcPos g).ne'
    rw [freqLen, show (m.toNat : ℝ) = (m : ℝ) by exact_mod_cast
      (Int.toNat_of_nonneg (by exact_mod_cast hm0)), hm]
  refine ⟨m.toNat,f 0,u 0,by rw [he,hw2],?_⟩
  intro t
  unfold phase
  rw [he]
  exact expand t

private lemma arcComparison {h : Density} (c : ℝ)
    (hc : ∀ t, g.a t ≤ c * h.a t) (t : ℝ) (ht : 0 ≤ t) :
    arc g t ≤ c * arc h t := by
  unfold arc
  rw [← integral_const_mul]
  exact integral_mono ht (g.cont.intervalIntegrable _ _)
    ((continuous_const.mul h.cont).intervalIntegrable _ _) hc

private lemma arcBound (g : Density) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ arc g t ∧ arc g t ≤ arc g 1 := by
  have m : Monotone (arc g) :=
    monotone_of_hasDerivAt_nonneg (arcDeriv g) (fun x => (g.pos x).le)
  exact ⟨by simpa only [arc, integral_same] using m ht.1, m ht.2⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_344465_c2.main := by
  intro g
  refine ⟨?_,?_,?_,?_⟩
  · intro l f hn
    constructor
    · rintro ⟨pf,v,pv,df,dv⟩
      rcases le_or_gt l 0 with hl|hl
      · obtain ⟨he,hf⟩ := nonpos hl hn pf pv df dv
        exact ⟨0,f 0,0, by simp [he,freq],fun t => by simpa [phase,freq] using hf t⟩
      · exact positiveCase hl hn pf pv df dv
    · rintro ⟨n,A,B,rfl,he⟩
      rw [funext he]
      exact isMode g n A B
  · intro n
    refine ⟨_,?_,isMode g n 1 0⟩
    intro h
    have he := congrFun h 0
    simp [phase,arc] at he
  · intro n m hnm
    apply (sq_lt_sq₀ (freqNonneg g n) (freqNonneg g m)).mpr
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hnm)
      (by positivity)) (arcPos g)
  · intro h ε he he' hg n
    have lower t (ht : 0 ≤ t) : (1-ε) * arc g t ≤ arc h t := by
      unfold arc
      rw [← integral_const_mul]
      exact integral_mono ht ((continuous_const.mul g.cont).intervalIntegrable _ _)
        (h.cont.intervalIntegrable _ _) (fun x => (hg x).1)
    have upper := arcComparison (g := h) (h := g) (1+ε) (fun x => (hg x).2)
    have A := freqNonneg g n
    have B := freqNonneg h n
    have lo : (1-ε) * freq h n ≤ freq g n := by
      apply le_of_mul_le_mul_right _ (arcPos g)
      rw [freqLen, mul_comm (1-ε), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (lower _ zero_le_one) B).trans_eq (freqLen h n)
    have hi : freq g n ≤ (1+ε) * freq h n := by
      apply le_of_mul_le_mul_right _ (arcPos g)
      rw [freqLen, mul_comm (1+ε), mul_assoc]
      exact (freqLen h n).symm.trans_le (mul_le_mul_of_nonneg_left (upper _ zero_le_one) B)
    refine ⟨?_,?_,?_⟩
    · rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg (by linarith) B) A).mpr lo
    · rw [← mul_pow]
      exact (sq_le_sq₀ A (mul_nonneg (by positivity) B)).mpr hi
    · intro t ht
      have gt := arcBound g t ht
      have Ht := arcBound h t ht
      have chord : |phase h n t - phase g n t| ≤ 4 * π * n * ε := by
        have ca := (mul_le_mul_of_nonneg_left gt.2 A).trans_eq (freqLen g n)
        have cb := (mul_le_mul_of_nonneg_left Ht.2 B).trans_eq (freqLen h n)
        have one : (1-ε) * phase h n t ≤ (1+ε) * phase g n t := by
          unfold phase
          rw [← mul_assoc]
          calc
            _ ≤ freq g n * arc h t := mul_le_mul_of_nonneg_right lo Ht.1
            _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (upper t ht.1) A]
        have two : (1-ε) * phase g n t ≤ (1+ε) * phase h n t := by
          unfold phase
          linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (show 0 ≤ 1-ε by linarith) gt.1),
            mul_le_mul_of_nonneg_left (lower t ht.1) (mul_nonneg (show 0 ≤ 1+ε by positivity) B)]
        have sum : phase g n t + phase h n t ≤ 4 * π * n := by
          unfold phase
          linarith only [ca,cb]
        rw [abs_le]
        constructor <;> linarith only [one,two,mul_le_mul_of_nonneg_right sum he]
      exact ⟨(abs_cos_sub_cos_le _ _).trans chord,(abs_sin_sub_sin_le _ _).trans chord⟩
