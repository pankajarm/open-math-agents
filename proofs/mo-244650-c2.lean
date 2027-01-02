import OMAStatements.S_mo_244650_c2
import Mathlib

/-! On `x i = 0` the derivative of the blow-up chart in the normal direction `v` is `v i • l` with `l` the line of the
point; a linear form in at least two variables vanishes on some line. -/

namespace P244650
open OMA.S_mo_244650_c2

lemma blow_zero {c : ℕ} (i : Fin c) (x : Fin c → ℂ) (h : x i = 0) : blow i x = 0 := by
  funext j; simp [blow, h]

lemma blow_deriv {c : ℕ} (i : Fin c) (x : Fin c → ℂ) (h : x i = 0) :
    HasFDerivAt (blow i) ((ContinuousLinearMap.proj i : (Fin c → ℂ) →L[ℂ] ℂ).smulRight
      (fun j => if j = i then (1 : ℂ) else x j)) x := by
  rw [hasFDerivAt_pi']
  intro j
  have pr : ∀ k : Fin c, HasFDerivAt (fun y : Fin c → ℂ => y k) (ContinuousLinearMap.proj k : (Fin c → ℂ) →L[ℂ] ℂ) x :=
    fun k => hasFDerivAt_apply k x
  by_cases hj : j = i
  · have e : (fun y : Fin c → ℂ => blow i y j) = fun y => y i := by funext y; simp [blow, hj]
    rw [e]
    refine (pr i).congr_fderiv ?_
    ext v; simp [hj]
  · have e : (fun y : Fin c → ℂ => blow i y j) = fun y => y i * y j := by funext y; simp [blow, hj]
    rw [e]
    refine ((pr i).mul (pr j)).congr_fderiv ?_
    ext v; simp [hj, h, mul_comm]

variable {a c r : ℕ}

lemma pull_deriv {G : Pt a c r → ℂ} (hG : Differentiable ℂ G) (i : Fin c) (z : Fin a → ℂ) (x : Fin c → ℂ)
    (w : Fin r → ℂ) (h : x i = 0) (v : Pt a c r) :
    fderiv ℂ (pull i G) (z, x, w) v
      = fderiv ℂ G (z, 0, w) (v.1, v.2.1 i • (fun j => if j = i then (1 : ℂ) else x j), v.2.2) := by
  have h1 : HasFDerivAt (fun p : Pt a c r => p.1) (ContinuousLinearMap.fst ℂ _ _) (z, x, w) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : Pt a c r => p.2.2)
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)) (z, x, w) :=
    ((ContinuousLinearMap.snd ℂ (Fin c → ℂ) (Fin r → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin a → ℂ) _)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : Pt a c r => p.2.1)
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)) (z, x, w) :=
    ((ContinuousLinearMap.fst ℂ (Fin c → ℂ) (Fin r → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin a → ℂ) _)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : Pt a c r => blow i p.2.1) _ (z, x, w) :=
    HasFDerivAt.comp (g := blow i) (z, x, w) (blow_deriv i x h) h3
  have h5 := h1.prodMk (h4.prodMk h2)
  have h6 : HasFDerivAt G (fderiv ℂ G (z, 0, w)) (z, blow i x, w) := by
    rw [blow_zero i x h]; exact (hG _).hasFDerivAt
  have h7 := HasFDerivAt.comp (g := G) (z, x, w) h6 h5
  have h8 : fderiv ℂ (pull i G) (z, x, w) = _ := h7.fderiv
  rw [h8]; rfl

lemma restr_deriv {G : Pt a c r → ℂ} (hG : Differentiable ℂ G) (z : Fin a → ℂ) (w : Fin r → ℂ)
    (v : (Fin a → ℂ) × (Fin r → ℂ)) :
    fderiv ℂ (fun q : (Fin a → ℂ) × (Fin r → ℂ) => G (q.1, 0, q.2)) (z, w) v
      = fderiv ℂ G (z, 0, w) (v.1, 0, v.2) := by
  have h1 : HasFDerivAt (fun q : (Fin a → ℂ) × (Fin r → ℂ) => q.1) (ContinuousLinearMap.fst ℂ (Fin a → ℂ) (Fin r → ℂ)) (z, w) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : (Fin a → ℂ) × (Fin r → ℂ) => q.2) (ContinuousLinearMap.snd ℂ _ _) (z, w) := hasFDerivAt_snd
  have h3 : HasFDerivAt (𝕜 := ℂ) (fun _ : (Fin a → ℂ) × (Fin r → ℂ) => (0 : Fin c → ℂ)) 0 (z, w) := hasFDerivAt_const _ _
  have h7 := HasFDerivAt.comp (g := G) (z, w) (hG (z, 0, w)).hasFDerivAt (h1.prodMk (h3.prodMk h2))
  have h8 : fderiv ℂ (fun q : (Fin a → ℂ) × (Fin r → ℂ) => G (q.1, 0, q.2)) (z, w) = _ := h7.fderiv
  rw [h8]; rfl

/-- a linear form in at least two variables has a zero with some coordinate `1` -/
lemma exists_line (hc : 2 ≤ c) (l : (Fin c → ℂ) →L[ℂ] ℂ) : ∃ (i : Fin c) (x : Fin c → ℂ), x i = 0 ∧
    l (fun j => if j = i then (1 : ℂ) else x j) = 0 := by
  let i0 : Fin c := ⟨0, by omega⟩
  let i1 : Fin c := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  by_cases h : l (Pi.single i1 1) = 0
  · refine ⟨i1, 0, rfl, ?_⟩
    convert h using 2
    funext j; simp [Pi.single_apply]
  · refine ⟨i0, Pi.single i1 (-(l (Pi.single i0 1)) / l (Pi.single i1 1)), by simp [hne], ?_⟩
    have : (fun j => if j = i0 then (1 : ℂ) else (Pi.single i1 (-(l (Pi.single i0 1)) / l (Pi.single i1 1)) : Fin c → ℂ) j)
        = (Pi.single i0 1 : Fin c → ℂ) + (-(l (Pi.single i0 1)) / l (Pi.single i1 1)) • (Pi.single i1 1 : Fin c → ℂ) := by
      funext j
      by_cases h0 : j = i0
      · subst h0; simp [hne]
      · by_cases h1 : j = i1
        · subst h1; simp [h0]
        · simp [h0, h1]
    rw [this, map_add, map_smul, smul_eq_mul]; field_simp; ring

lemma thm1 {G : Pt a c r → ℂ} (hc : 2 ≤ c) (hG : Differentiable ℂ G) (z : Fin a → ℂ) (w : Fin r → ℂ) :
    SmoothOver G z w ↔ SmoothAt (fun q : (Fin a → ℂ) × (Fin r → ℂ) => G (q.1, 0, q.2)) (z, w) := by
  constructor
  · intro H h0 hd
    obtain ⟨i, x, hx, hl⟩ := exists_line hc ((fderiv ℂ G (z, 0, w)).comp
      ((ContinuousLinearMap.inr ℂ (Fin a → ℂ) _).comp (ContinuousLinearMap.inl ℂ (Fin c → ℂ) (Fin r → ℂ))))
    refine H i x hx (by simpa [pull, blow_zero i x hx] using h0) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [pull_deriv hG i z x w hx]
    have e1 := restr_deriv hG z w (v.1, v.2.2)
    rw [hd] at e1
    have e2 : ((v.1, v.2.1 i • (fun j => if j = i then (1 : ℂ) else x j), v.2.2) : Pt a c r)
        = (v.1, 0, v.2.2) + v.2.1 i • ((0, (fun j => if j = i then (1 : ℂ) else x j), 0) : Pt a c r) := by
      ext <;> simp
    rw [e2, map_add, map_smul, ← e1]
    change (0 : ℂ) + _ • (fderiv ℂ G (z, 0, w)) _ = 0
    have hl' : fderiv ℂ G (z, 0, w) ((0, (fun j => if j = i then (1 : ℂ) else x j), 0) : Pt a c r) = 0 := hl
    rw [hl']; simp
  · intro H i x hx h0 hd
    refine H (by simpa [pull, blow_zero i x hx] using h0) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [restr_deriv hG]
    have := pull_deriv hG i z x w hx (v.1, 0, v.2)
    rw [hd] at this
    simpa using this.symm

lemma conic_diff {f : (Fin a → ℂ) × (Fin c → ℂ) → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (conic f) := by
  unfold conic
  have h1 : Differentiable ℂ fun p : Pt a c 2 => f (p.1, p.2.1) :=
    hf.comp (differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd))
  have h2 : ∀ k : Fin 2, Differentiable ℂ fun p : Pt a c 2 => p.2.2 k := fun k =>
    ((ContinuousLinearMap.proj k : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      ((ContinuousLinearMap.snd ℂ (Fin c → ℂ) (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ (Fin a → ℂ) _))).differentiable
  exact (((h2 0).pow 2).add ((h2 1).pow 2)).add h1

/-- derivative of `w₀² + w₁² + g` -/
lemma quad_deriv {g : (Fin a → ℂ) → ℂ} (hg : Differentiable ℂ g) (z : Fin a → ℂ) (w : Fin 2 → ℂ)
    (v : (Fin a → ℂ) × (Fin 2 → ℂ)) :
    fderiv ℂ (fun q : (Fin a → ℂ) × (Fin 2 → ℂ) => q.2 0 ^ 2 + q.2 1 ^ 2 + g q.1) (z, w) v
      = 2 * w 0 * v.2 0 + 2 * w 1 * v.2 1 + fderiv ℂ g z v.1 := by
  have h2 : ∀ k : Fin 2, HasFDerivAt (fun q : (Fin a → ℂ) × (Fin 2 → ℂ) => q.2 k)
      ((ContinuousLinearMap.proj k : (Fin 2 → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ (Fin a → ℂ) (Fin 2 → ℂ))) (z, w) :=
    fun k => ((ContinuousLinearMap.proj k : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (Fin a → ℂ) (Fin 2 → ℂ))).hasFDerivAt
  have h1 : HasFDerivAt (fun q : (Fin a → ℂ) × (Fin 2 → ℂ) => g q.1)
      ((fderiv ℂ g z).comp (ContinuousLinearMap.fst ℂ _ _)) (z, w) :=
    HasFDerivAt.comp (g := g) (z, w) (hg z).hasFDerivAt hasFDerivAt_fst
  have := ((((h2 0).pow 2).add ((h2 1).pow 2)).add h1).fderiv
  have h8 : fderiv ℂ (fun q : (Fin a → ℂ) × (Fin 2 → ℂ) => q.2 0 ^ 2 + q.2 1 ^ 2 + g q.1) (z, w) = _ := this
  rw [h8]; simp

lemma quad_smooth {g : (Fin a → ℂ) → ℂ} (hg : Differentiable ℂ g) (z : Fin a → ℂ) :
    (∀ w : Fin 2 → ℂ, SmoothAt (fun q : (Fin a → ℂ) × (Fin 2 → ℂ) => q.2 0 ^ 2 + q.2 1 ^ 2 + g q.1) (z, w)) ↔
      SmoothAt g z := by
  constructor
  · intro H h0 hd
    refine H 0 (by simpa using h0) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [quad_deriv hg, hd]; simp
  · intro H w h0 hd
    have hv : ∀ v : (Fin a → ℂ) × (Fin 2 → ℂ), 2 * w 0 * v.2 0 + 2 * w 1 * v.2 1 + fderiv ℂ g z v.1 = 0 := by
      intro v; rw [← quad_deriv hg, hd]; rfl
    have w0 : w 0 = 0 := by simpa using hv (0, Pi.single 0 1)
    have w1 : w 1 = 0 := by simpa using hv (0, Pi.single 1 1)
    refine H (by simpa [w0, w1] using h0) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simpa using hv (v, 0)

lemma fib (t : ℂ) : (∃ w : Fin 2 → ℂ, ¬ SmoothAt (fun w' : Fin 2 → ℂ => w' 0 ^ 2 + w' 1 ^ 2 + t) w) ↔ t = 0 := by
  have h2 : ∀ (k : Fin 2) (w : Fin 2 → ℂ), HasFDerivAt (fun q : Fin 2 → ℂ => q k)
      (ContinuousLinearMap.proj k : (Fin 2 → ℂ) →L[ℂ] ℂ) w := fun k w => hasFDerivAt_apply k w
  have hd : ∀ w v : Fin 2 → ℂ, fderiv ℂ (fun w' : Fin 2 → ℂ => w' 0 ^ 2 + w' 1 ^ 2 + t) w v
      = 2 * w 0 * v 0 + 2 * w 1 * v 1 := by
    intro w v
    have h8 : fderiv ℂ (fun w' : Fin 2 → ℂ => w' 0 ^ 2 + w' 1 ^ 2 + t) w = _ :=
      ((((h2 0 w).pow 2).add ((h2 1 w).pow 2)).add_const t).fderiv
    rw [h8]; simp
  constructor
  · rintro ⟨w, hw⟩
    simp only [SmoothAt, not_forall, not_not] at hw
    obtain ⟨h0, h1⟩ := hw
    have w0 : w 0 = 0 := by
      have := hd w (Pi.single 0 1); rw [h1] at this; simpa using this.symm
    have w1 : w 1 = 0 := by
      have := hd w (Pi.single 1 1); rw [h1] at this; simpa using this.symm
    simpa [w0, w1] using h0
  · rintro rfl
    refine ⟨0, fun H => H (by simp) ?_⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hd]; simp

end P244650

open P244650 OMA.S_mo_244650_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_244650_c2.main := by
  refine ⟨fun a c r G hc hG z w => thm1 hc hG z w, fun a c f hc hf => ?_⟩
  have hg : Differentiable ℂ fun z' : Fin a → ℂ => f (z', 0) :=
    hf.comp (differentiable_id.prodMk (differentiable_const _))
  have A : ∀ z, (∀ w, SmoothOver (conic f) z w) ↔ SmoothAt (fun z' => f (z', 0)) z := by
    intro z
    rw [← quad_smooth hg z]
    exact forall_congr' fun w => thm1 hc (conic_diff hf) z w
  refine ⟨A, fun h z H => ?_, fun z y => fib (f (z, y)), fun i z x => fib (f (z, blow i x))⟩
  have := (A z).1 H (h z)
  refine this ?_
  have e : (fun z' : Fin a → ℂ => f (z', 0)) = fun _ => 0 := funext h
  rw [e]; simp
