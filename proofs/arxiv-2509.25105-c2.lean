import OMAStatements.S_arxiv_2509_25105_c2
import Mathlib

namespace BeltramiNS

open scoped ContDiff
open OMA.S_arxiv_2509_25105_c2

lemma diff {f : Space → ℝ} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f := h.differentiable (by simp)

lemma pd_smooth {f : Space → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (pd i f) := by
  have : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  exact this.clm_apply contDiff_const

lemma pd_comm {f : Space → ℝ} (h : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Space) : pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hs : IsSymmSndFDerivAt ℝ f x := by
    have h2 : ContDiff ℝ 2 f := by exact_mod_cast contDiff_infty.1 h 2
    exact h2.contDiffAt.isSymmSndFDerivAt (by simp)
  have e : ∀ i j : Fin 3, pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have : pd j f = fun y => fderiv ℝ f y (Pi.single j 1) := rfl
    rw [this, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e, hs.eq]

lemma pd_sub {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp only [pd]; rw [fderiv_fun_sub (diff hf x) (diff hg x)]; rfl

lemma pd_cmul {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 3) (x : Space) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  simp only [pd]; rw [fderiv_const_mul (diff hf x)]; rfl

/-- affine change: `y ↦ a + c * f (y - v)` -/
lemma pd_aff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) (v : Space) (i : Fin 3) (x : Space) :
    pd i (fun y => a + c * f (y - v)) x = c * pd i f (x - v) := by
  have h1 : DifferentiableAt ℝ (fun y => f (y - v)) x := by
    have := diff hf; fun_prop
  simp only [pd]
  rw [fderiv_const_add, fderiv_const_mul h1, fderiv_comp_sub]; rfl

lemma laplace {lam : ℝ} {b : Fin 3 → Space → ℝ} (hb : IsBeltrami lam b) (x : Space) (i : Fin 3) :
    ∑ j, pd j (pd j (b i)) x = - lam ^ 2 * b i x := by
  obtain ⟨hs, -, hdiv, hcurl⟩ := hb
  have c0 : (fun y => pd 1 (b 2) y - pd 2 (b 1) y) = fun y => lam * b 0 y := funext fun y => (hcurl y).1
  have c1 : (fun y => pd 2 (b 0) y - pd 0 (b 2) y) = fun y => lam * b 1 y := funext fun y => (hcurl y).2.1
  have c2 : (fun y => pd 0 (b 1) y - pd 1 (b 0) y) = fun y => lam * b 2 y := funext fun y => (hcurl y).2.2
  have D0 : ∀ j, pd j (pd 1 (b 2)) x - pd j (pd 2 (b 1)) x = lam * pd j (b 0) x := fun j => by
    rw [← pd_sub (pd_smooth (hs 2) 1) (pd_smooth (hs 1) 2), c0, pd_cmul (hs 0)]
  have D1 : ∀ j, pd j (pd 2 (b 0)) x - pd j (pd 0 (b 2)) x = lam * pd j (b 1) x := fun j => by
    rw [← pd_sub (pd_smooth (hs 0) 2) (pd_smooth (hs 2) 0), c1, pd_cmul (hs 1)]
  have D2 : ∀ j, pd j (pd 0 (b 1)) x - pd j (pd 1 (b 0)) x = lam * pd j (b 2) x := fun j => by
    rw [← pd_sub (pd_smooth (hs 1) 0) (pd_smooth (hs 0) 1), c2, pd_cmul (hs 2)]
  have dv : ∀ j, pd j (pd 0 (b 0)) x + pd j (pd 1 (b 1)) x + pd j (pd 2 (b 2)) x = 0 := by
    intro j
    have h : pd 0 (b 0) = fun y => (-1) * pd 1 (b 1) y - pd 2 (b 2) y := by
      funext y; have := hdiv y; rw [Fin.sum_univ_three] at this; linarith
    have h1 : ContDiff ℝ ∞ fun y => (-1 : ℝ) * pd 1 (b 1) y := contDiff_const.mul (pd_smooth (hs 1) 1)
    rw [h, pd_sub h1 (pd_smooth (hs 2) 2), pd_cmul (pd_smooth (hs 1) 1)]; ring
  obtain ⟨e0, e1, e2⟩ := hcurl x
  have cm := fun (l i j : Fin 3) => pd_comm (hs l) i j x
  rw [Fin.sum_univ_three]
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination (-lam) * e0 - D2 1 + D1 2 + dv 0 - cm 1 0 1 - cm 2 0 2
  · simp only [Fin.mk_one]
    linear_combination (-lam) * e1 + D2 0 - D0 2 + dv 1 - cm 0 1 0 - cm 2 1 2
  · simp only [Fin.reduceFinMk]
    linear_combination (-lam) * e2 - D1 0 + D0 1 + dv 2 - cm 0 2 0 - cm 1 2 1

lemma pd_sq {b : Fin 3 → Space → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (b i)) (i : Fin 3) (x : Space) :
    pd i (fun y => b 0 y ^ 2 + b 1 y ^ 2 + b 2 y ^ 2) x =
      2 * (b 0 x * pd i (b 0) x + b 1 x * pd i (b 1) x + b 2 x * pd i (b 2) x) := by
  have h := fun j => (diff (hs j) x).hasFDerivAt
  have := (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)
  simp only [pd]
  have h2 := this.fderiv
  have e : (fun y => b 0 y ^ 2 + b 1 y ^ 2 + b 2 y ^ 2) = (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := rfl
  rw [e]; change fderiv ℝ (((fun x => b 0 x ^ 2) + fun x => b 1 x ^ 2) + fun x => b 2 x ^ 2) x _ = _
  rw [h2]
  simp; ring

lemma per_shift {f : Space → ℝ} (hf : UnitPeriodic f) (v : Space) : UnitPeriodic fun x => f (x - v) := by
  intro i x
  have : Function.update x i (x i + 1) - v = Function.update (x - v) i ((x - v) i + 1) := by
    ext j; by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  simp only [this]; exact hf i _

lemma solves (nu lam : ℝ) (V : Space) (b : Fin 3 → Space → ℝ) (hb : IsBeltrami lam b) :
    IsGlobalSolution nu (fun i x => V i + b i x)
        (fun t i x => V i + Real.exp (-nu * lam ^ 2 * t) * b i (x - t • V))
        (fun t x => 0 + (-(Real.exp (-nu * lam ^ 2 * t)) ^ 2 / 2) *
          (fun y => b 0 y ^ 2 + b 1 y ^ 2 + b 2 y ^ 2) (x - t • V)) := by
  have hb' := hb
  obtain ⟨hs, hper, hdiv, hcurl⟩ := hb
  have hq : ContDiff ℝ ∞ fun y => b 0 y ^ 2 + b 1 y ^ 2 + b 2 y ^ 2 :=
    (((hs 0).pow 2).add ((hs 1).pow 2)).add ((hs 2).pow 2)
  have hsh : ContDiff ℝ ∞ fun q : ℝ × Space => q.2 - q.1 • V := contDiff_snd.sub (contDiff_fst.smul contDiff_const)
  have hex : ContDiff ℝ ∞ fun q : ℝ × Space => Real.exp (-nu * lam ^ 2 * q.1) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  refine ⟨fun i => contDiff_const.add (hex.mul ((hs i).comp hsh)), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (((hex.pow 2).neg.div_const 2).mul (hq.comp hsh))
  · intro t i j x
    have := per_shift (hper i) (t • V) j x
    simp only at this ⊢; rw [this]
  · intro t j x
    have h := fun i => per_shift (hper i) (t • V) j x
    simp only at h ⊢; rw [h 0, h 1, h 2]
  · funext i x; simp
  · intro t _ x
    beta_reduce
    set e := Real.exp (-nu * lam ^ 2 * t) with he
    have P1 : ∀ i j, pd j (fun x => V i + e * b i (x - t • V)) = fun y => 0 + e * pd j (b i) (y - t • V) := by
      intro i j; funext y; rw [pd_aff (hs i)]; ring
    constructor
    · simp only [P1, zero_add]
      rw [← Finset.mul_sum, hdiv, mul_zero]
    · intro i
      have P2 : ∀ j, pd j (pd j (fun x => V i + e * b i (x - t • V))) x = e * pd j (pd j (b i)) (x - t • V) := by
        intro j; rw [P1, pd_aff (pd_smooth (hs i) j)]
      have P3 := pd_aff hq 0 (-e ^ 2 / 2) (t • V) i x
      have hder : HasDerivAt (fun s : ℝ => V i + Real.exp (-nu * lam ^ 2 * s) * b i (x - s • V))
          ((e * (-nu * lam ^ 2)) * b i (x - t • V) + e * (-∑ j, V j * pd j (b i) (x - t • V))) t := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-nu * lam ^ 2 * s)) (e * (-nu * lam ^ 2)) t := by
          have := ((hasDerivAt_id t).const_mul (-nu * lam ^ 2)).exp
          simp only [id, mul_one] at this; exact this
        have h2 : HasDerivAt (fun s : ℝ => x - s • V) (-V) t := by
          simpa using ((hasDerivAt_id t).smul_const V).const_sub x
        have h3 := ((diff (hs i)) (x - t • V)).hasFDerivAt.comp_hasDerivAt t h2
        have h4 : fderiv ℝ (b i) (x - t • V) (-V) = -∑ j, V j * pd j (b i) (x - t • V) := by
          rw [map_neg]; congr 1
          have hV : V = ∑ j, V j • (Pi.single j 1 : Space) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
          have hg : ∀ F : Space →L[ℝ] ℝ, F V = ∑ j, V j * F (Pi.single j 1) := by
            intro F; conv_lhs => rw [hV]
            rw [map_sum]; simp
          exact hg _
        rw [h4] at h3
        exact (h1.mul h3).const_add (V i)
      rw [hder.deriv]
      simp only [P2, P3]
      simp only [P1]
      rw [← Finset.mul_sum, laplace hb', pd_sq hs]
      obtain ⟨c0, c1, c2⟩ := hcurl (x - t • V)
      simp only [Fin.sum_univ_three]
      fin_cases i
      · simp only [Fin.zero_eta]
        linear_combination e ^ 2 * (b 2 (x - t • V)) * c1 - e ^ 2 * (b 1 (x - t • V)) * c2
      · simp only [Fin.mk_one]
        linear_combination e ^ 2 * (b 0 (x - t • V)) * c2 - e ^ 2 * (b 2 (x - t • V)) * c0
      · simp only [Fin.reduceFinMk]
        linear_combination e ^ 2 * (b 1 (x - t • V)) * c0 - e ^ 2 * (b 0 (x - t • V)) * c1

lemma trig (a c w : ℝ) (m n : Fin 3) (i : Fin 3) (x : Space) :
    pd i (fun x => a * Real.sin (w * x m) + c * Real.cos (w * x n)) x =
      a * (Real.cos (w * x m) * (w * (Pi.single i 1 : Space) m)) -
      c * (Real.sin (w * x n) * (w * (Pi.single i 1 : Space) n)) := by
  have hp : ∀ m : Fin 3, HasFDerivAt (fun x : Space => w * x m)
      (w • (ContinuousLinearMap.proj m : Space →L[ℝ] ℝ)) x := fun m =>
    ((ContinuousLinearMap.proj m : Space →L[ℝ] ℝ).hasFDerivAt).const_mul w
  have h := ((hp m).sin.const_mul a).add ((hp n).cos.const_mul c)
  simp only [pd]
  change fderiv ℝ ((fun y : Space => a * Real.sin (w * y m)) + fun y => c * Real.cos (w * y n)) x _ = _
  rw [HasFDerivAt.fderiv h]
  simp; ring

lemma abcB (A B C : ℝ) (k : ℤ) : IsBeltrami (2 * Real.pi * k) (abc A B C (2 * Real.pi * k)) := by
  have sm : ∀ (a c w : ℝ) (m n : Fin 3), ContDiff ℝ ∞ (fun x : Space => a * Real.sin (w * x m) + c * Real.cos (w * x n)) := by
    intro a c w m n
    have hp : ∀ m : Fin 3, ContDiff ℝ ∞ (fun x : Space => w * x m) := fun m => contDiff_const.mul (contDiff_apply ℝ ℝ m)
    exact (contDiff_const.mul (Real.contDiff_sin.comp (hp m))).add (contDiff_const.mul (Real.contDiff_cos.comp (hp n)))
  have per : ∀ (a c : ℝ) (m n : Fin 3), UnitPeriodic (fun x : Space =>
      a * Real.sin (2 * Real.pi * k * x m) + c * Real.cos (2 * Real.pi * k * x n)) := by
    intro a c m n i x
    have hs : ∀ m : Fin 3, Real.sin (2 * Real.pi * k * Function.update x i (x i + 1) m) = Real.sin (2 * Real.pi * k * x m) := by
      intro m; by_cases h : m = i
      · subst h; rw [Function.update_self, ← Real.sin_add_int_mul_two_pi (2 * Real.pi * k * x m) k]; ring_nf
      · rw [Function.update_of_ne h]
    have hc : ∀ m : Fin 3, Real.cos (2 * Real.pi * k * Function.update x i (x i + 1) m) = Real.cos (2 * Real.pi * k * x m) := by
      intro m; by_cases h : m = i
      · subst h; rw [Function.update_self, ← Real.cos_add_int_mul_two_pi (2 * Real.pi * k * x m) k]; ring_nf
      · rw [Function.update_of_ne h]
    simp only [hs, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact sm _ _ _ _ _
    · exact sm _ _ _ _ _
    · exact sm _ _ _ _ _
  · intro i; fin_cases i
    · exact per _ _ _ _
    · exact per _ _ _ _
    · exact per _ _ _ _
  · intro x
    simp only [Fin.sum_univ_three, abc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, trig]
    simp
  · intro x
    simp only [abc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, trig]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

end BeltramiNS

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105_c2.main :=
  ⟨fun nu lam V b _ hb => ⟨_, BeltramiNS.solves nu lam V b hb⟩, BeltramiNS.abcB⟩
