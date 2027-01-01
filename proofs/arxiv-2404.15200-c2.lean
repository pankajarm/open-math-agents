import OMAStatements.S_arxiv_2404_15200_c2
import Mathlib

namespace W27KP
open OMA.S_arxiv_2404_15200_c2
open scoped ContDiff

private abbrev E := ℝ × ℝ × ℝ

/-- Directional derivative. -/
private noncomputable def D (v : E) (f : E → ℝ) : E → ℝ := fun p => fderiv ℝ f p v

private lemma D_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma df {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : E) : DifferentiableAt ℝ f p :=
  (hf.differentiable (by simp)) p

private lemma D_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) : D v (D w f) = D w (D v f) := by
  have h : ∀ v w p, D v (D w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
    intro v w p
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) p
    have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
    change fderiv ℝ (fun q => fderiv ℝ f q w) p v = _
    rw [h2]; simp
  funext p
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) v w

private lemma D_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    D v (fun p => f p + g p) = fun p => D v f p + D v g p := by
  funext p
  change fderiv ℝ (f + g) p v = _
  rw [((df hf p).hasFDerivAt.add (df hg p).hasFDerivAt).fderiv]; rfl

private lemma D_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    D v (fun p => f p * g p) = fun p => D v f p * g p + f p * D v g p := by
  funext p
  change fderiv ℝ (f * g) p v = _
  rw [((df hf p).hasFDerivAt.mul (df hg p).hasFDerivAt).fderiv]
  simp [D]; ring

private lemma D_cmul {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (v : E) :
    D v (fun p => c * f p) = fun p => c * D v f p := by
  funext p
  change fderiv ℝ (fun p => c * f p) p v = _
  rw [((df hf p).hasFDerivAt.const_mul c).fderiv]; rfl

private lemma hx {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x y t : ℝ) :
    HasDerivAt (fun s => f (s, y, t)) (D (1, 0, 0) f (x, y, t)) x :=
  (df hf _).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (y, t)))

private lemma hy {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x y t : ℝ) :
    HasDerivAt (fun s => f (x, s, t)) (D (0, 1, 0) f (x, y, t)) y :=
  (df hf _).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t)))

private lemma ht {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x y t : ℝ) :
    HasDerivAt (fun s => f (x, y, s)) (D (0, 0, 1) f (x, y, t)) t :=
  (df hf _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)))

private lemma DX {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x y t, HasDerivAt (fun s => f (s, y, t)) (g (x, y, t)) x) : D (1, 0, 0) f = g := by
  funext ⟨x, y, t⟩; exact (hx hf x y t).unique (h x y t)

private lemma DY {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x y t, HasDerivAt (fun s => f (x, s, t)) (g (x, y, t)) y) : D (0, 1, 0) f = g := by
  funext ⟨x, y, t⟩; exact (hy hf x y t).unique (h x y t)

private lemma DT {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x y t, HasDerivAt (fun s => f (x, y, s)) (g (x, y, t)) t) : D (0, 0, 1) f = g := by
  funext ⟨x, y, t⟩; exact (ht hf x y t).unique (h x y t)

private lemma itX {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (y t : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s => f (s, y, t)) = fun x => (D (1, 0, 0))^[n] f (x, y, t) := by
  have hs : ∀ n, ContDiff ℝ ∞ ((D (1, 0, 0))^[n] f) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact D_smooth ih _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; funext x
    rw [Function.iterate_succ_apply']; exact (hx (hs n) x y t).deriv

private lemma itY {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x t : ℝ) :
    iteratedDeriv 2 (fun s => f (x, s, t)) = fun y => D (0, 1, 0) (D (0, 1, 0) f) (x, y, t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv (fun s => f (x, s, t)) = fun y => D (0, 1, 0) f (x, y, t) := by
    funext y; exact (hy hf x y t).deriv
  rw [this]; funext y; exact (hy (D_smooth hf _) x y t).deriv

private lemma poly6 (c0 c1 c2 c3 c4 c5 c6 x : ℝ) :
    HasDerivAt (fun s => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 + c6 * s ^ 6)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 + 6 * c6 * x ^ 5) x := by
  have h := fun (c : ℝ) (n : ℕ) => (hasDerivAt_pow n x).const_mul c
  refine ((((((((hasDerivAt_id x).const_mul c1).const_add c0).add (h c2 2)).add (h c3 3)).add (h c4 4)).add
    (h c5 5)).add (h c6 6)).congr_deriv ?_
  norm_num; ring

/-- The potential form of the KP1 equation for `ℓ = log τ` implies the KP1 equation for `2 ℓ_xx`. -/
private lemma kp_of_pot {l : E → ℝ} (hl : ContDiff ℝ ∞ l)
    (hQ : ∀ p, D (1, 0, 0) (D (1, 0, 0) (D (1, 0, 0) (D (1, 0, 0) l))) p
      + 6 * (D (1, 0, 0) (D (1, 0, 0) l) p * D (1, 0, 0) (D (1, 0, 0) l) p)
      + (-4) * D (0, 0, 1) (D (1, 0, 0) l) p + (-3) * D (0, 1, 0) (D (0, 1, 0) l) p = 0)
    (v : ℝ → ℝ → ℝ → ℝ) (hv : ∀ x y t, v x y t = 2 * D (1, 0, 0) (D (1, 0, 0) l) (x, y, t)) (x y t : ℝ) :
    KP1At v x y t := by
  set a : E := (1, 0, 0)
  set b : E := (0, 1, 0)
  set c : E := (0, 0, 1)
  have s := fun {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : E) => D_smooth hf w
  have s2 := s (s hl a) a
  set w := D a (D a l) with hw
  have sU : ContDiff ℝ ∞ (fun p => 2 * w p) := contDiff_const.mul s2
  have hv' : v = fun x y t => (fun p => 2 * w p) (x, y, t) := by funext x y t; exact hv x y t
  subst hv'
  unfold KP1At
  rw [itX sU y t 3, itY sU x t]
  have e1 : (fun r => -4 * deriv (fun s => (fun p => 2 * w p) (r, y, s)) t
      + 6 * (fun p => 2 * w p) (r, y, t) * deriv (fun s => (fun p => 2 * w p) (s, y, t)) r
      + (D (1, 0, 0))^[3] (fun p => 2 * w p) (r, y, t)) =
      fun r => (fun p => 2 * ((-4) * D c w p + 12 * (w p * D a w p) + D a (D a (D a w)) p)) (r, y, t) := by
    funext r
    rw [(ht sU r y t).deriv, (hx sU r y t).deriv]
    change -4 * D c (fun p => 2 * w p) _ + 6 * (2 * w _) * D a (fun p => 2 * w p) _
      + D a (D a (D a (fun p => 2 * w p))) _ = _
    rw [D_cmul s2, D_cmul s2, D_cmul (s s2 a), D_cmul (s (s s2 a) a)]
    ring
  have sP1 : ContDiff ℝ ∞ (fun p => (-4) * D c w p) := contDiff_const.mul (s s2 c)
  have sP2 : ContDiff ℝ ∞ (fun p => 12 * (w p * D a w p)) := contDiff_const.mul (s2.mul (s s2 a))
  have sP3 : ContDiff ℝ ∞ (D a (D a (D a w))) := s (s (s s2 a) a) a
  rw [e1, (hx (contDiff_const.mul ((sP1.add sP2).add sP3)) x y t).deriv]
  change D a _ _ - _ = 0
  rw [D_cmul ((sP1.add sP2).add sP3), D_add (sP1.add sP2) sP3, D_add sP1 sP2, D_cmul (s s2 c),
    D_cmul (s2.mul (s s2 a)), D_mul s2 (s s2 a)]
  have e2 : D b (D b (fun p => 2 * w p)) = fun p => 2 * D b (D b w) p := by
    rw [D_cmul s2, D_cmul (s s2 b)]
  change _ - 3 * D b (D b (fun p => 2 * w p)) _ = 0
  rw [e2]
  -- differentiate the potential equation twice
  have q1 : ContDiff ℝ ∞ (D a (D a w)) := s (s s2 a) a
  have q2 : ContDiff ℝ ∞ (fun p => 6 * (w p * w p)) := contDiff_const.mul (s2.mul s2)
  have q3 : ContDiff ℝ ∞ (fun p => (-4) * D c (D a l) p) := contDiff_const.mul (s (s hl a) c)
  have q4 : ContDiff ℝ ∞ (fun p => (-3) * D b (D b l) p) := contDiff_const.mul (s (s hl b) b)
  have h0 : (fun p => D a (D a w) p + 6 * (w p * w p) + (-4) * D c (D a l) p + (-3) * D b (D b l) p)
      = fun p => 0 * l p := by funext p; rw [zero_mul]; exact hQ p
  have h1 := congrArg (D a) h0
  rw [D_add ((q1.add q2).add q3) q4, D_add (q1.add q2) q3, D_add q1 q2, D_cmul (s2.mul s2), D_mul s2 s2,
    D_cmul (s (s hl a) c), D_cmul (s (s hl b) b), D_cmul hl, D_comm (s hl a) a c, D_comm (s hl b) a b,
    D_comm hl a b] at h1
  have r1 : ContDiff ℝ ∞ (D a (D a (D a w))) := s q1 a
  have r2 : ContDiff ℝ ∞ (fun p => 6 * (D a w p * w p + w p * D a w p)) :=
    contDiff_const.mul (((s s2 a).mul s2).add (s2.mul (s s2 a)))
  have r3 : ContDiff ℝ ∞ (fun p => (-4) * D c (D a (D a l)) p) := contDiff_const.mul (s s2 c)
  have r4 : ContDiff ℝ ∞ (fun p => (-3) * D b (D b (D a l)) p) := contDiff_const.mul (s (s (s hl a) b) b)
  have h2 := congrFun (congrArg (D a) h1) (x, y, t)
  rw [D_add ((r1.add r2).add r3) r4, D_add (r1.add r2) r3, D_add r1 r2,
    D_cmul (((s s2 a).mul s2).add (s2.mul (s s2 a))), D_add ((s s2 a).mul s2) (s2.mul (s s2 a)),
    D_mul (s s2 a) s2, D_mul s2 (s s2 a),
    D_cmul (s s2 c), D_cmul (s (s (s hl a) b) b), D_cmul (s hl a), D_comm (s (s hl a) b) a b,
    D_comm (s hl a) a b] at h2
  rw [← hw] at h2
  simp only at h2 ⊢
  linear_combination 2 * h2

/-- Hirota's bilinear equation for a positive smooth `T` gives the potential form for `log T`. -/
private lemma pot_of_bil {T X1 X2 X3 X4 Y1 Y2 XT T1 : E → ℝ} (hT : ContDiff ℝ ∞ T) (hpos : ∀ p, 0 < T p)
    (h1 : D (1, 0, 0) T = X1) (h2 : D (1, 0, 0) X1 = X2) (h3 : D (1, 0, 0) X2 = X3) (h4 : D (1, 0, 0) X3 = X4)
    (h5 : D (0, 1, 0) T = Y1) (h6 : D (0, 1, 0) Y1 = Y2) (h7 : D (0, 0, 1) T = T1) (h8 : D (0, 0, 1) X1 = XT)
    (hb : ∀ p, T p * X4 p - 4 * X1 p * X3 p + 3 * X2 p ^ 2 - 4 * (T p * XT p - X1 p * T1 p)
      - 3 * (T p * Y2 p - Y1 p ^ 2) = 0) :
    ContDiff ℝ ∞ (fun p => Real.log (T p)) ∧
    ∀ p, D (1, 0, 0) (D (1, 0, 0) (D (1, 0, 0) (D (1, 0, 0) (fun p => Real.log (T p))))) p
      + 6 * (D (1, 0, 0) (D (1, 0, 0) (fun p => Real.log (T p))) p
        * D (1, 0, 0) (D (1, 0, 0) (fun p => Real.log (T p))) p)
      + (-4) * D (0, 0, 1) (D (1, 0, 0) (fun p => Real.log (T p))) p
      + (-3) * D (0, 1, 0) (D (0, 1, 0) (fun p => Real.log (T p))) p = 0 := by
  have hl : ContDiff ℝ ∞ (fun p => Real.log (T p)) := hT.log fun p => (hpos p).ne'
  refine ⟨hl, fun p => ?_⟩
  have key : ∀ v, D v T = fun p => T p * D v (fun p => Real.log (T p)) p := by
    intro v; funext q
    change _ = T q * fderiv ℝ (fun p => Real.log (T p)) q v
    rw [((df hT q).hasFDerivAt.log (hpos q).ne').fderiv]
    have := (hpos q).ne'
    simp [D]; field_simp
  generalize (fun p => Real.log (T p)) = l at *
  set a : E := (1, 0, 0)
  set b : E := (0, 1, 0)
  set c : E := (0, 0, 1)
  have s := fun {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : E) => D_smooth hf w
  have l1 := s hl a
  have l2 := s l1 a
  have l3 := s l2 a
  have x1 := h1.symm.trans (key a)
  have y1 := h5.symm.trans (key b)
  have t1 := h7.symm.trans (key c)
  have sX1 : ContDiff ℝ ∞ X1 := h1 ▸ s hT a
  have sX2 : ContDiff ℝ ∞ X2 := h2 ▸ s sX1 a
  have x2 := congrArg (D a) x1
  rw [D_mul hT l1, h1, h2] at x2
  have x3 := congrArg (D a) x2
  rw [D_add (sX1.mul l1) (hT.mul l2), D_mul sX1 l1, D_mul hT l2, h1, h2, h3] at x3
  have x4 := congrArg (D a) x3
  rw [D_add ((sX2.mul l1).add (sX1.mul l2)) ((sX1.mul l2).add (hT.mul l3)),
    D_add (sX2.mul l1) (sX1.mul l2), D_add (sX1.mul l2) (hT.mul l3),
    D_mul sX2 l1, D_mul sX1 l2, D_mul hT l3, h1, h2, h3, h4] at x4
  have xt := congrArg (D c) x1
  rw [D_mul hT l1, h7, h8] at xt
  have y2 := congrArg (D b) y1
  rw [D_mul hT (s hl b), h5, h6] at y2
  have B := hb p
  replace x1 := congrFun x1 p
  replace x2 := congrFun x2 p
  replace x3 := congrFun x3 p
  replace x4 := congrFun x4 p
  replace xt := congrFun xt p
  replace y1 := congrFun y1 p
  replace y2 := congrFun y2 p
  replace t1 := congrFun t1 p
  simp only at x1 x2 x3 x4 xt y1 y2 t1
  have hp := (hpos p).ne'
  rw [x4, x3, x2, xt, y2, x1, y1, t1] at B
  refine (mul_eq_zero.1 (?_ : T p ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hp)
  linear_combination B

private noncomputable def T0 (p : ℝ × ℝ × ℝ) : ℝ :=
    (1 : ℝ) * p.1^6 + (18 : ℝ) * p.1^5 * p.2.2^1 + (12 : ℝ) * p.1^5 + (12 : ℝ) * p.1^4 * p.2.1^2 + (135 : ℝ) *
    p.1^4 * p.2.2^2 + (180 : ℝ) * p.1^4 * p.2.2^1 + (249/4 : ℝ) * p.1^4 + (144 : ℝ) * p.1^3 * p.2.1^2 * p.2.2^1
    + (96 : ℝ) * p.1^3 * p.2.1^2 + (540 : ℝ) * p.1^3 * p.2.2^3 + (1080 : ℝ) * p.1^3 * p.2.2^2 + (741 : ℝ) *
    p.1^3 * p.2.2^1 + (345/2 : ℝ) * p.1^3 + (48 : ℝ) * p.1^2 * p.2.1^4 + (648 : ℝ) * p.1^2 * p.2.1^2 * p.2.2^2
    + (864 : ℝ) * p.1^2 * p.2.1^2 * p.2.2^1 + (306 : ℝ) * p.1^2 * p.2.1^2 + (1215 : ℝ) * p.1^2 * p.2.2^4 +
    (3240 : ℝ) * p.1^2 * p.2.2^3 + (6615/2 : ℝ) * p.1^2 * p.2.2^2 + (3033/2 : ℝ) * p.1^2 * p.2.2^1 + (261 : ℝ)
    * p.1^2 + (288 : ℝ) * p.1^1 * p.2.1^4 * p.2.2^1 + (192 : ℝ) * p.1^1 * p.2.1^4 + (1296 : ℝ) * p.1^1 *
    p.2.1^2 * p.2.2^3 + (2592 : ℝ) * p.1^1 * p.2.1^2 * p.2.2^2 + (1908 : ℝ) * p.1^1 * p.2.1^2 * p.2.2^1 + (522
    : ℝ) * p.1^1 * p.2.1^2 + (1458 : ℝ) * p.1^1 * p.2.2^5 + (4860 : ℝ) * p.1^1 * p.2.2^4 + (6561 : ℝ) * p.1^1 *
    p.2.2^3 + (8883/2 : ℝ) * p.1^1 * p.2.2^2 + (1494 : ℝ) * p.1^1 * p.2.2^1 + (198 : ℝ) * p.1^1 + (64 : ℝ) *
    p.2.1^6 + (432 : ℝ) * p.2.1^4 * p.2.2^2 + (576 : ℝ) * p.2.1^4 * p.2.2^1 + (228 : ℝ) * p.2.1^4 + (972 : ℝ) *
    p.2.1^2 * p.2.2^4 + (2592 : ℝ) * p.2.1^2 * p.2.2^3 + (2970 : ℝ) * p.2.1^2 * p.2.2^2 + (1710 : ℝ) * p.2.1^2
    * p.2.2^1 + (405 : ℝ) * p.2.1^2 + (729 : ℝ) * p.2.2^6 + (2916 : ℝ) * p.2.2^5 + (19521/4 : ℝ) * p.2.2^4 +
    (8667/2 : ℝ) * p.2.2^3 + (2142 : ℝ) * p.2.2^2 + (1125/2 : ℝ) * p.2.2^1 + (513/8 : ℝ)

private noncomputable def X1 (p : ℝ × ℝ × ℝ) : ℝ :=
    (6 : ℝ) * p.1^5 + (90 : ℝ) * p.1^4 * p.2.2^1 + (60 : ℝ) * p.1^4 + (48 : ℝ) * p.1^3 * p.2.1^2 + (540 : ℝ) *
    p.1^3 * p.2.2^2 + (720 : ℝ) * p.1^3 * p.2.2^1 + (249 : ℝ) * p.1^3 + (432 : ℝ) * p.1^2 * p.2.1^2 * p.2.2^1 +
    (288 : ℝ) * p.1^2 * p.2.1^2 + (1620 : ℝ) * p.1^2 * p.2.2^3 + (3240 : ℝ) * p.1^2 * p.2.2^2 + (2223 : ℝ) *
    p.1^2 * p.2.2^1 + (1035/2 : ℝ) * p.1^2 + (96 : ℝ) * p.1^1 * p.2.1^4 + (1296 : ℝ) * p.1^1 * p.2.1^2 *
    p.2.2^2 + (1728 : ℝ) * p.1^1 * p.2.1^2 * p.2.2^1 + (612 : ℝ) * p.1^1 * p.2.1^2 + (2430 : ℝ) * p.1^1 *
    p.2.2^4 + (6480 : ℝ) * p.1^1 * p.2.2^3 + (6615 : ℝ) * p.1^1 * p.2.2^2 + (3033 : ℝ) * p.1^1 * p.2.2^1 + (522
    : ℝ) * p.1^1 + (288 : ℝ) * p.2.1^4 * p.2.2^1 + (192 : ℝ) * p.2.1^4 + (1296 : ℝ) * p.2.1^2 * p.2.2^3 + (2592
    : ℝ) * p.2.1^2 * p.2.2^2 + (1908 : ℝ) * p.2.1^2 * p.2.2^1 + (522 : ℝ) * p.2.1^2 + (1458 : ℝ) * p.2.2^5 +
    (4860 : ℝ) * p.2.2^4 + (6561 : ℝ) * p.2.2^3 + (8883/2 : ℝ) * p.2.2^2 + (1494 : ℝ) * p.2.2^1 + (198 : ℝ)

private noncomputable def X2 (p : ℝ × ℝ × ℝ) : ℝ :=
    (30 : ℝ) * p.1^4 + (360 : ℝ) * p.1^3 * p.2.2^1 + (240 : ℝ) * p.1^3 + (144 : ℝ) * p.1^2 * p.2.1^2 + (1620 :
    ℝ) * p.1^2 * p.2.2^2 + (2160 : ℝ) * p.1^2 * p.2.2^1 + (747 : ℝ) * p.1^2 + (864 : ℝ) * p.1^1 * p.2.1^2 *
    p.2.2^1 + (576 : ℝ) * p.1^1 * p.2.1^2 + (3240 : ℝ) * p.1^1 * p.2.2^3 + (6480 : ℝ) * p.1^1 * p.2.2^2 + (4446
    : ℝ) * p.1^1 * p.2.2^1 + (1035 : ℝ) * p.1^1 + (96 : ℝ) * p.2.1^4 + (1296 : ℝ) * p.2.1^2 * p.2.2^2 + (1728 :
    ℝ) * p.2.1^2 * p.2.2^1 + (612 : ℝ) * p.2.1^2 + (2430 : ℝ) * p.2.2^4 + (6480 : ℝ) * p.2.2^3 + (6615 : ℝ) *
    p.2.2^2 + (3033 : ℝ) * p.2.2^1 + (522 : ℝ)

private noncomputable def X3 (p : ℝ × ℝ × ℝ) : ℝ :=
    (120 : ℝ) * p.1^3 + (1080 : ℝ) * p.1^2 * p.2.2^1 + (720 : ℝ) * p.1^2 + (288 : ℝ) * p.1^1 * p.2.1^2 + (3240
    : ℝ) * p.1^1 * p.2.2^2 + (4320 : ℝ) * p.1^1 * p.2.2^1 + (1494 : ℝ) * p.1^1 + (864 : ℝ) * p.2.1^2 * p.2.2^1
    + (576 : ℝ) * p.2.1^2 + (3240 : ℝ) * p.2.2^3 + (6480 : ℝ) * p.2.2^2 + (4446 : ℝ) * p.2.2^1 + (1035 : ℝ)

private noncomputable def X4 (p : ℝ × ℝ × ℝ) : ℝ :=
    (360 : ℝ) * p.1^2 + (2160 : ℝ) * p.1^1 * p.2.2^1 + (1440 : ℝ) * p.1^1 + (288 : ℝ) * p.2.1^2 + (3240 : ℝ) *
    p.2.2^2 + (4320 : ℝ) * p.2.2^1 + (1494 : ℝ)

private noncomputable def Y1 (p : ℝ × ℝ × ℝ) : ℝ :=
    (24 : ℝ) * p.1^4 * p.2.1^1 + (288 : ℝ) * p.1^3 * p.2.1^1 * p.2.2^1 + (192 : ℝ) * p.1^3 * p.2.1^1 + (192 :
    ℝ) * p.1^2 * p.2.1^3 + (1296 : ℝ) * p.1^2 * p.2.1^1 * p.2.2^2 + (1728 : ℝ) * p.1^2 * p.2.1^1 * p.2.2^1 +
    (612 : ℝ) * p.1^2 * p.2.1^1 + (1152 : ℝ) * p.1^1 * p.2.1^3 * p.2.2^1 + (768 : ℝ) * p.1^1 * p.2.1^3 + (2592
    : ℝ) * p.1^1 * p.2.1^1 * p.2.2^3 + (5184 : ℝ) * p.1^1 * p.2.1^1 * p.2.2^2 + (3816 : ℝ) * p.1^1 * p.2.1^1 *
    p.2.2^1 + (1044 : ℝ) * p.1^1 * p.2.1^1 + (384 : ℝ) * p.2.1^5 + (1728 : ℝ) * p.2.1^3 * p.2.2^2 + (2304 : ℝ)
    * p.2.1^3 * p.2.2^1 + (912 : ℝ) * p.2.1^3 + (1944 : ℝ) * p.2.1^1 * p.2.2^4 + (5184 : ℝ) * p.2.1^1 * p.2.2^3
    + (5940 : ℝ) * p.2.1^1 * p.2.2^2 + (3420 : ℝ) * p.2.1^1 * p.2.2^1 + (810 : ℝ) * p.2.1^1

private noncomputable def Y2 (p : ℝ × ℝ × ℝ) : ℝ :=
    (24 : ℝ) * p.1^4 + (288 : ℝ) * p.1^3 * p.2.2^1 + (192 : ℝ) * p.1^3 + (576 : ℝ) * p.1^2 * p.2.1^2 + (1296 :
    ℝ) * p.1^2 * p.2.2^2 + (1728 : ℝ) * p.1^2 * p.2.2^1 + (612 : ℝ) * p.1^2 + (3456 : ℝ) * p.1^1 * p.2.1^2 *
    p.2.2^1 + (2304 : ℝ) * p.1^1 * p.2.1^2 + (2592 : ℝ) * p.1^1 * p.2.2^3 + (5184 : ℝ) * p.1^1 * p.2.2^2 +
    (3816 : ℝ) * p.1^1 * p.2.2^1 + (1044 : ℝ) * p.1^1 + (1920 : ℝ) * p.2.1^4 + (5184 : ℝ) * p.2.1^2 * p.2.2^2 +
    (6912 : ℝ) * p.2.1^2 * p.2.2^1 + (2736 : ℝ) * p.2.1^2 + (1944 : ℝ) * p.2.2^4 + (5184 : ℝ) * p.2.2^3 + (5940
    : ℝ) * p.2.2^2 + (3420 : ℝ) * p.2.2^1 + (810 : ℝ)

private noncomputable def T1 (p : ℝ × ℝ × ℝ) : ℝ :=
    (18 : ℝ) * p.1^5 + (270 : ℝ) * p.1^4 * p.2.2^1 + (180 : ℝ) * p.1^4 + (144 : ℝ) * p.1^3 * p.2.1^2 + (1620 :
    ℝ) * p.1^3 * p.2.2^2 + (2160 : ℝ) * p.1^3 * p.2.2^1 + (741 : ℝ) * p.1^3 + (1296 : ℝ) * p.1^2 * p.2.1^2 *
    p.2.2^1 + (864 : ℝ) * p.1^2 * p.2.1^2 + (4860 : ℝ) * p.1^2 * p.2.2^3 + (9720 : ℝ) * p.1^2 * p.2.2^2 + (6615
    : ℝ) * p.1^2 * p.2.2^1 + (3033/2 : ℝ) * p.1^2 + (288 : ℝ) * p.1^1 * p.2.1^4 + (3888 : ℝ) * p.1^1 * p.2.1^2
    * p.2.2^2 + (5184 : ℝ) * p.1^1 * p.2.1^2 * p.2.2^1 + (1908 : ℝ) * p.1^1 * p.2.1^2 + (7290 : ℝ) * p.1^1 *
    p.2.2^4 + (19440 : ℝ) * p.1^1 * p.2.2^3 + (19683 : ℝ) * p.1^1 * p.2.2^2 + (8883 : ℝ) * p.1^1 * p.2.2^1 +
    (1494 : ℝ) * p.1^1 + (864 : ℝ) * p.2.1^4 * p.2.2^1 + (576 : ℝ) * p.2.1^4 + (3888 : ℝ) * p.2.1^2 * p.2.2^3 +
    (7776 : ℝ) * p.2.1^2 * p.2.2^2 + (5940 : ℝ) * p.2.1^2 * p.2.2^1 + (1710 : ℝ) * p.2.1^2 + (4374 : ℝ) *
    p.2.2^5 + (14580 : ℝ) * p.2.2^4 + (19521 : ℝ) * p.2.2^3 + (26001/2 : ℝ) * p.2.2^2 + (4284 : ℝ) * p.2.2^1 +
    (1125/2 : ℝ)

private noncomputable def XT (p : ℝ × ℝ × ℝ) : ℝ :=
    (90 : ℝ) * p.1^4 + (1080 : ℝ) * p.1^3 * p.2.2^1 + (720 : ℝ) * p.1^3 + (432 : ℝ) * p.1^2 * p.2.1^2 + (4860 :
    ℝ) * p.1^2 * p.2.2^2 + (6480 : ℝ) * p.1^2 * p.2.2^1 + (2223 : ℝ) * p.1^2 + (2592 : ℝ) * p.1^1 * p.2.1^2 *
    p.2.2^1 + (1728 : ℝ) * p.1^1 * p.2.1^2 + (9720 : ℝ) * p.1^1 * p.2.2^3 + (19440 : ℝ) * p.1^1 * p.2.2^2 +
    (13230 : ℝ) * p.1^1 * p.2.2^1 + (3033 : ℝ) * p.1^1 + (288 : ℝ) * p.2.1^4 + (3888 : ℝ) * p.2.1^2 * p.2.2^2 +
    (5184 : ℝ) * p.2.1^2 * p.2.2^1 + (1908 : ℝ) * p.2.1^2 + (7290 : ℝ) * p.2.2^4 + (19440 : ℝ) * p.2.2^3 +
    (19683 : ℝ) * p.2.2^2 + (8883 : ℝ) * p.2.2^1 + (1494 : ℝ)

private lemma d_T0_X1 : D (1, 0, 0) T0 = X1 := by
  refine DX (by unfold T0; fun_prop) fun x y t => ?_
  refine (poly6
    (729*t^6 + 2916*t^5 + 972*t^4*y^2 + 19521*t^4/4 + 2592*t^3*y^2 + 8667*t^3/2 + 432*t^2*y^4 + 2970*t^2*y^2 +
    2142*t^2 + 576*t*y^4 + 1710*t*y^2 + 1125*t/2 + 64*y^6 + 228*y^4 + 405*y^2 + 513/8) (1458*t^5 + 4860*t^4 +
    1296*t^3*y^2 + 6561*t^3 + 2592*t^2*y^2 + 8883*t^2/2 + 288*t*y^4 + 1908*t*y^2 + 1494*t + 192*y^4 + 522*y^2 +
    198) (1215*t^4 + 3240*t^3 + 648*t^2*y^2 + 6615*t^2/2 + 864*t*y^2 + 3033*t/2 + 48*y^4 + 306*y^2 + 261)
    (540*t^3 + 1080*t^2 + 144*t*y^2 + 741*t + 96*y^2 + 345/2) (135*t^2 + 180*t + 12*y^2 + 249/4) (18*t + 12)
    (1) x).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [X1]; ring
  · simp only [T0]; ring

private lemma d_X1_X2 : D (1, 0, 0) X1 = X2 := by
  refine DX (by unfold X1; fun_prop) fun x y t => ?_
  refine (poly6
    (1458*t^5 + 4860*t^4 + 1296*t^3*y^2 + 6561*t^3 + 2592*t^2*y^2 + 8883*t^2/2 + 288*t*y^4 + 1908*t*y^2 +
    1494*t + 192*y^4 + 522*y^2 + 198) (2430*t^4 + 6480*t^3 + 1296*t^2*y^2 + 6615*t^2 + 1728*t*y^2 + 3033*t +
    96*y^4 + 612*y^2 + 522) (1620*t^3 + 3240*t^2 + 432*t*y^2 + 2223*t + 288*y^2 + 1035/2) (540*t^2 + 720*t +
    48*y^2 + 249) (90*t + 60) (6) (0) x).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [X2]; ring
  · simp only [X1]; ring

private lemma d_X2_X3 : D (1, 0, 0) X2 = X3 := by
  refine DX (by unfold X2; fun_prop) fun x y t => ?_
  refine (poly6
    (2430*t^4 + 6480*t^3 + 1296*t^2*y^2 + 6615*t^2 + 1728*t*y^2 + 3033*t + 96*y^4 + 612*y^2 + 522) (3240*t^3 +
    6480*t^2 + 864*t*y^2 + 4446*t + 576*y^2 + 1035) (1620*t^2 + 2160*t + 144*y^2 + 747) (360*t + 240) (30) (0)
    (0) x).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [X3]; ring
  · simp only [X2]; ring

private lemma d_X3_X4 : D (1, 0, 0) X3 = X4 := by
  refine DX (by unfold X3; fun_prop) fun x y t => ?_
  refine (poly6
    (3240*t^3 + 6480*t^2 + 864*t*y^2 + 4446*t + 576*y^2 + 1035) (3240*t^2 + 4320*t + 288*y^2 + 1494) (1080*t +
    720) (120) (0) (0) (0) x).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [X4]; ring
  · simp only [X3]; ring

private lemma d_T0_Y1 : D (0, 1, 0) T0 = Y1 := by
  refine DY (by unfold T0; fun_prop) fun x y t => ?_
  refine (poly6
    (729*t^6 + 1458*t^5*x + 2916*t^5 + 1215*t^4*x^2 + 4860*t^4*x + 19521*t^4/4 + 540*t^3*x^3 + 3240*t^3*x^2 +
    6561*t^3*x + 8667*t^3/2 + 135*t^2*x^4 + 1080*t^2*x^3 + 6615*t^2*x^2/2 + 8883*t^2*x/2 + 2142*t^2 + 18*t*x^5
    + 180*t*x^4 + 741*t*x^3 + 3033*t*x^2/2 + 1494*t*x + 1125*t/2 + x^6 + 12*x^5 + 249*x^4/4 + 345*x^3/2 +
    261*x^2 + 198*x + 513/8) (0) (972*t^4 + 1296*t^3*x + 2592*t^3 + 648*t^2*x^2 + 2592*t^2*x + 2970*t^2 +
    144*t*x^3 + 864*t*x^2 + 1908*t*x + 1710*t + 12*x^4 + 96*x^3 + 306*x^2 + 522*x + 405) (0) (432*t^2 + 288*t*x
    + 576*t + 48*x^2 + 192*x + 228) (0) (64) y).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [Y1]; ring
  · simp only [T0]; ring

private lemma d_Y1_Y2 : D (0, 1, 0) Y1 = Y2 := by
  refine DY (by unfold Y1; fun_prop) fun x y t => ?_
  refine (poly6
    (0) (1944*t^4 + 2592*t^3*x + 5184*t^3 + 1296*t^2*x^2 + 5184*t^2*x + 5940*t^2 + 288*t*x^3 + 1728*t*x^2 +
    3816*t*x + 3420*t + 24*x^4 + 192*x^3 + 612*x^2 + 1044*x + 810) (0) (1728*t^2 + 1152*t*x + 2304*t + 192*x^2
    + 768*x + 912) (0) (384) (0) y).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [Y2]; ring
  · simp only [Y1]; ring

private lemma d_T0_T1 : D (0, 0, 1) T0 = T1 := by
  refine DT (by unfold T0; fun_prop) fun x y t => ?_
  refine (poly6
    (x^6 + 12*x^5 + 12*x^4*y^2 + 249*x^4/4 + 96*x^3*y^2 + 345*x^3/2 + 48*x^2*y^4 + 306*x^2*y^2 + 261*x^2 +
    192*x*y^4 + 522*x*y^2 + 198*x + 64*y^6 + 228*y^4 + 405*y^2 + 513/8) (18*x^5 + 180*x^4 + 144*x^3*y^2 +
    741*x^3 + 864*x^2*y^2 + 3033*x^2/2 + 288*x*y^4 + 1908*x*y^2 + 1494*x + 576*y^4 + 1710*y^2 + 1125/2)
    (135*x^4 + 1080*x^3 + 648*x^2*y^2 + 6615*x^2/2 + 2592*x*y^2 + 8883*x/2 + 432*y^4 + 2970*y^2 + 2142)
    (540*x^3 + 3240*x^2 + 1296*x*y^2 + 6561*x + 2592*y^2 + 8667/2) (1215*x^2 + 4860*x + 972*y^2 + 19521/4)
    (1458*x + 2916) (729) t).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [T1]; ring
  · simp only [T0]; ring

private lemma d_X1_XT : D (0, 0, 1) X1 = XT := by
  refine DT (by unfold X1; fun_prop) fun x y t => ?_
  refine (poly6
    (6*x^5 + 60*x^4 + 48*x^3*y^2 + 249*x^3 + 288*x^2*y^2 + 1035*x^2/2 + 96*x*y^4 + 612*x*y^2 + 522*x + 192*y^4
    + 522*y^2 + 198) (90*x^4 + 720*x^3 + 432*x^2*y^2 + 2223*x^2 + 1728*x*y^2 + 3033*x + 288*y^4 + 1908*y^2 +
    1494) (540*x^3 + 3240*x^2 + 1296*x*y^2 + 6615*x + 2592*y^2 + 8883/2) (1620*x^2 + 6480*x + 1296*y^2 + 6561)
    (2430*x + 4860) (1458) (0) t).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [XT]; ring
  · simp only [X1]; ring

private lemma tau_eq (x y t : ℝ) : tau x y t = T0 (x, y, t) := by
  simp only [tau, T0]; ring

private lemma tau_pos (x y t : ℝ) : 0 < tau x y t := by
  have h : 4096 * tau x y t =
      (1728*t^3 + 1728*t^2*x + 3456*t^2 + 576*t*x^2 + 2304*t*x - 2304*t*y^2 + 2112*t + 64*x^3 + 384*x^2
        - 768*x*y^2 + 768*x - 1536*y^2 + 336) ^ 2
      + (3456*t^2*y + 2304*t*x*y + 4608*t*y + 384*x^2*y + 1536*x*y - 512*y^3 + 1536*y) ^ 2
      + 36*((4*x+12*t+10)^2+64*y^2+4)*((4*x+12*t+6)^2+64*y^2+4) := by
    unfold tau; ring
  have : 0 < 4096 * tau x y t := by rw [h]; positivity
  linarith

private lemma bil (p : E) : T0 p * X4 p - 4 * X1 p * X3 p + 3 * X2 p ^ 2 - 4 * (T0 p * XT p - X1 p * T1 p)
    - 3 * (T0 p * Y2 p - Y1 p ^ 2) = 0 := by
  simp only [T0, X1, X2, X3, X4, Y1, Y2, XT, T1]
  ring

end W27KP

open W27KP OMA.S_arxiv_2404_15200_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_15200_c2.main := by
  have hT : ContDiff ℝ (⊤ : ℕ∞) T0 := by unfold T0; fun_prop
  have hpos : ∀ p, 0 < T0 p := fun ⟨x, y, t⟩ => tau_eq x y t ▸ tau_pos x y t
  obtain ⟨hl, hQ⟩ := pot_of_bil hT hpos d_T0_X1 d_X1_X2 d_X2_X3 d_X3_X4 d_T0_Y1 d_Y1_Y2 d_T0_T1 d_X1_XT bil
  have hu : ∀ x y t, u x y t = 2 * D (1, 0, 0) (D (1, 0, 0) (fun p => Real.log (T0 p))) (x, y, t) := by
    intro x y t
    have := congrFun (itX hl y t 2) x
    simp only [u, tau_eq]
    rw [this]; rfl
  refine ⟨tau_pos, ?_, fun x y t => kp_of_pot hl hQ u hu x y t⟩
  have e : (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) =
      fun p => 2 * D (1, 0, 0) (D (1, 0, 0) (fun p => Real.log (T0 p))) p := by
    funext p; exact hu _ _ _
  rw [e]
  exact contDiff_const.mul (D_smooth (D_smooth hl _) _)
