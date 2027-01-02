import OMAStatements.S_mo_225193_c2
import Mathlib

namespace P225193
open OMA.S_mo_225193_c2
open scoped ContDiff

/-- smooth on U -/
def Sm (U : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop := ContDiffOn ℝ ∞ (Function.uncurry f) U

variable {U : Set (ℝ × ℝ)} (hU : IsOpen U)

section
include hU
lemma hfd {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
  ((hf.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt

lemma hx' {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    HasDerivAt (fun s => f s y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) x (hfd hU hf h)
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

lemma hy' {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    HasDerivAt (fun s => f x s) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x, s)) y (hfd hU hf h)
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

lemma hx {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    HasDerivAt (fun s => f s y) (px f x y) x := (hx' hU hf h).differentiableAt.hasDerivAt

lemma hy {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    HasDerivAt (fun s => f x s) (py f x y) y := (hy' hU hf h).differentiableAt.hasDerivAt

lemma smv {f : ℝ → ℝ → ℝ} (hf : Sm U f) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (Function.uncurry f) z v) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma smx {f : ℝ → ℝ → ℝ} (hf : Sm U f) : Sm U (px f) :=
  (smv hU hf (1, 0)).congr fun z hz => (hx' hU hf (x := z.1) (y := z.2) hz).deriv

lemma smy {f : ℝ → ℝ → ℝ} (hf : Sm U f) : Sm U (py f) :=
  (smv hU hf (0, 1)).congr fun z hz => (hy' hU hf (x := z.1) (y := z.2) hz).deriv

lemma nx {x y : ℝ} (h : (x, y) ∈ U) : ∀ᶠ s in nhds x, (s, y) ∈ U :=
  (Continuous.prodMk continuous_id continuous_const).continuousAt (hU.mem_nhds h)

lemma ny {x y : ℝ} (h : (x, y) ∈ U) : ∀ᶠ s in nhds y, (x, s) ∈ U :=
  (Continuous.prodMk continuous_const continuous_id).continuousAt (hU.mem_nhds h)

lemma symm' {f : ℝ → ℝ → ℝ} (hf : Sm U f) {x y : ℝ} (h : (x, y) ∈ U) :
    px (py f) x y = py (px f) x y := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry f) (x, y) := hf.contDiffAt (hU.mem_nhds h)
  have hs : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, y) :=
    hc.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have hd : HasFDerivAt (fderiv ℝ (Function.uncurry f))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)) (x, y) :=
    ((hc.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have e1 : px (py f) x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0) (0, 1) := by
    have h0 : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry f) (s, y))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0)) x :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) x hd
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry f) (s, y) (0, 1))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0) (0, 1)) x :=
      HasFDerivAt.comp_hasDerivAt x
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt h0
    refine (Filter.EventuallyEq.deriv_eq ?_).trans h1.deriv
    filter_upwards [nx hU h] with s hs
    exact (hy' hU hf hs).deriv
  have e2 : py (px f) x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1) (1, 0) := by
    have h0 : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry f) (x, s))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1)) y :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x, s)) y hd
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry f) (x, s) (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1) (1, 0)) y :=
      HasFDerivAt.comp_hasDerivAt y
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt h0
    refine (Filter.EventuallyEq.deriv_eq ?_).trans h1.deriv
    filter_upwards [ny hU h] with s hs
    exact (hx' hU hf hs).deriv
  rw [e1, e2]
  exact hs _ _

lemma pd_congr {F G : Fn} (hFG : ∀ x y, (x, y) ∈ U → ∀ t, F x y t = G x y t) (i : Fin 3)
    {x y : ℝ} (h : (x, y) ∈ U) (t : ℝ) : pd i F x y t = pd i G x y t := by
  fin_cases i
  · exact Filter.EventuallyEq.deriv_eq ((nx hU h).mono fun s hs => hFG s y hs t)
  · exact Filter.EventuallyEq.deriv_eq ((ny hU h).mono fun s hs => hFG x s hs t)
  · exact congrArg (fun g => deriv g t) (funext fun s => hFG x y h s)
end

lemma pd_smul (c : ℝ) (F : Fn) (i : Fin 3) (x y t : ℝ) :
    pd i (fun x y t => c * F x y t) x y t = c * pd i F x y t := by
  fin_cases i <;> exact deriv_const_mul_field _

include hU in
lemma starD_eig (u : ℝ → ℝ → ℝ) (w : OneForm) (ν : ℝ)
    (h : ∀ x y, (x, y) ∈ U → ∀ t i, starD u w i x y t = ν * w i x y t)
    {x y : ℝ} (hxy : (x, y) ∈ U) (t : ℝ) (i : Fin 3) :
    starD u (starD u w) i x y t = ν ^ 2 * w i x y t := by
  have e : ∀ j k, pd j (starD u w k) x y t = ν * pd j (w k) x y t := fun j k => by
    rw [← pd_smul]
    exact pd_congr hU (fun a b hab s => h a b hab s k) j hxy t
  have h2 : starD u (starD u w) i x y t = ν * starD u w i x y t := by
    rw [starD]
    simp only [e]
    fin_cases i <;> simp [starD] <;> ring
  rw [h2, h x y hxy]; ring

include hU in
lemma hodge_eig (u : ℝ → ℝ → ℝ) (w : OneForm) (ν : ℝ)
    (h : ∀ x y, (x, y) ∈ U → ∀ t i, starD u w i x y t = ν * w i x y t)
    (h0 : ∀ x y, (x, y) ∈ U → ∀ t, codiff u w x y t = 0)
    {x y : ℝ} (hxy : (x, y) ∈ U) (t : ℝ) (i : Fin 3) :
    hodge u w i x y t = ν ^ 2 * w i x y t := by
  have h1 : pd i (codiff u w) x y t = pd i (fun _ _ _ => 0) x y t := pd_congr hU h0 i hxy t
  have h2 : pd i (fun _ _ _ => (0 : ℝ)) x y t = 0 := by fin_cases i <;> exact deriv_const _ _
  rw [hodge, starD_eig hU u w ν h hxy, h1, h2, add_zero]

end P225193

open OMA.S_mo_225193_c2

theorem OMA.solution : type_of% @OMA.S_mo_225193_c2.main := by
  intro U u f K lam hU hu hf hK hl x y hxy t i
  have E : ∀ x y, Real.exp (-2 * u x y) * Real.exp (2 * u x y) = 1 := fun x y => by
    rw [← Real.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩
  · have hs : ∀ x y, (x, y) ∈ U → ∀ t i, starD u (pullD f) i x y t = 0 * pullD f i x y t := by
      intro x y h t i
      have h1 := P225193.symm' hU hf h
      have e1 : deriv (fun s => py f s y) x = deriv (fun s => px f x s) y := h1
      fin_cases i <;> simp [starD, pullD, conn, pd, e1]
    have hc : ∀ x y, (x, y) ∈ U → ∀ t, codiff u (pullD f) x y t = lam * f x y := by
      intro x y h t
      have h2 := hl x y h
      have e : codiff u (pullD f) x y t = Real.exp (-2 * u x y) * -(px (px f) x y + py (py f) x y) := by
        have c0 : ∀ s, conn u 0 x y s = -py u x y := fun _ => rfl
        have c1 : ∀ s, conn u 1 x y s = px u x y := fun _ => rfl
        have k1 : deriv (fun s => px f s y) x = px (px f) x y := rfl
        have k2 : deriv (fun s => py f x s) y = py (py f) x y := rfl
        simp [codiff, pullD, pd, c0, c1, k1, k2]
        ring
      rw [e, h2]
      linear_combination (lam * f x y) * E x y
    rw [hodge, P225193.starD_eig hU u _ 0 hs hxy,
      P225193.pd_congr hU (G := fun x y _ => lam * f x y) hc i hxy t,
      P225193.pd_smul lam (fun x y _ => f x y)]
    fin_cases i <;> simp [pd, pullD, px, py]
  · rw [show K ^ 2 = (-K) ^ 2 by ring]
    refine P225193.hodge_eig hU u _ (-K) ?_ ?_ hxy t i
    · intro x y h t i
      have h2 := hK x y h
      have e : Real.exp (-2 * u x y) * (px (px u) x y + py (py u) x y) = -K := by
        linear_combination (-Real.exp (-2 * u x y)) * h2 + (-K) * E x y
      have e1 : pd 0 (conn u 1) x y t = px (px u) x y := rfl
      have e2 : pd 1 (conn u 0) x y t = -py (py u) x y := by
        simp [pd, conn, py]
      have e3 : ∀ j, pd j (conn u 2) x y t = 0 := by intro j; fin_cases j <;> simp [pd, conn]
      have e4 : ∀ j, pd 2 (conn u j) x y t = 0 := by intro j; fin_cases j <;> simp [pd, conn]
      have e5 : starD u (conn u) i x y t = -K * conn u i x y t := by
        rw [starD]
        simp only [e1, e2, e3, e4]
        rw [← e]
        fin_cases i <;> simp
      exact e5
    · intro x y h t
      simp [codiff, conn, pd]
  · intro ν hν
    refine P225193.hodge_eig hU u _ ν ?_ ?_ hxy t i
    · intro x y h t i
      have h1 := hK x y h
      have h2 := hl x y h
      have a1 := (P225193.hx hU (P225193.smx hU hf) h).sub
        (((P225193.hx hU hf h).const_mul ν).mul (P225193.hx hU (P225193.smx hU hu) h))
      have a2 := ((P225193.hy hU (P225193.smy hU hf) h).fun_neg).sub
        (((P225193.hy hU hf h).const_mul ν).mul (P225193.hy hU (P225193.smy hU hu) h).fun_neg)
      have a3 := ((P225193.hx hU hf h).const_mul ν).const_sub 0
      have a4 := ((P225193.hy hU hf h).const_mul ν).const_sub 0
      set w : OneForm := fun j x y t => pullStarD f j x y t - ν * f x y * conn u j x y t with hw
      have e1 : pd 0 (w 1) x y t = _ := a1.deriv
      have e2 : pd 1 (w 0) x y t = _ := a2.deriv
      have e3 : pd 0 (w 2) x y t = -(ν * px f x y) := by
        refine Eq.trans ?_ a3.deriv
        simp [pd, hw, pullStarD, conn]
      have e4 : pd 1 (w 2) x y t = -(ν * py f x y) := by
        refine Eq.trans ?_ a4.deriv
        simp [pd, hw, pullStarD, conn]
      have e5 : ∀ j, pd 2 (w j) x y t = 0 := by
        intro j; fin_cases j <;> simp [pd, hw, pullStarD, conn]
      have c : Real.exp (-2 * u x y) * (pd 0 (w 1) x y t - pd 1 (w 0) x y t +
          conn u 0 x y t * (pd 1 (w 2) x y t - pd 2 (w 1) x y t) +
          conn u 1 x y t * (pd 2 (w 0) x y t - pd 0 (w 2) x y t)) = -ν ^ 2 * f x y := by
        rw [e1, e2, e3, e4, e5, e5]
        simp only [conn, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← hν] at h2
        linear_combination (-Real.exp (-2 * u x y)) * h2 + (ν * f x y * Real.exp (-2 * u x y)) * h1 - ν ^ 2 * f x y * E x y
      rw [starD]
      simp only [c]
      rw [e3, e4, e5, e5]
      fin_cases i <;> simp [pullStarD, conn] <;> ring
    · intro x y h t
      have h1 : deriv (fun s => py f s y) x = deriv (fun s => px f x s) y := P225193.symm' hU hf h
      simp [codiff, pullStarD, conn, pd, h1]
