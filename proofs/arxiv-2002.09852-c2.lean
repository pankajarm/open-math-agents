import OMAStatements.S_arxiv_2002_09852_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2002_09852_c2

namespace ConformalFlow

variable {K A : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing A] (F : Calculus K A)

def gain (u v w : A × A) : A :=
  normSq v * normSq w + normSq u * normSq w + normSq u * normSq v

private theorem anti (f : A) (s t : K) (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : ∀ x, s ≤ x → F.E x (F.D f) ≤ 0) :
    F.E t f ≤ F.E s f := by
  obtain ⟨x, hx, _, h⟩ := F.mvt f s t hs hst
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) (hd x hx)))

/-- The derivative of UVW along the three backpropagated directions for
an arbitrary conformal residual r. -/
private theorem chain (u v w r : A × A)
    (hu : entryD F.D (layer u) = mm (layer r) (tr (mm (layer v) (layer w))))
    (hv : entryD F.D (layer v) = mm (mm (tr (layer u)) (layer r)) (tr (layer w)))
    (hw : entryD F.D (layer w) = mm (tr (mm (layer u) (layer v))) (layer r)) :
    F.D (residual u v w).1 = -(gain u v w * r.1) ∧
    F.D (residual u v w).2 = -(gain u v w * r.2) := by
  have h1 := congrArg Mat.a hu
  have h2 := congrArg Mat.c hu
  have h3 := congrArg Mat.a hv
  have h4 := congrArg Mat.c hv
  have h5 := congrArg Mat.a hw
  have h6 := congrArg Mat.c hw
  simp only [entryD, layer, tr, mm] at h1 h2 h3 h4 h5 h6
  simp only [residual, err, mm, layer, F.d_sub, F.d_neg, F.d_add,
    F.d_mul, F.d_one, h1, h2, h3, h4, h5, h6, gain, normSq]
  constructor <;> ring

private theorem dynamics (u v w : A × A)
    (h : trains F.D (layer u) (layer v) (layer w)) :
    let r := residual u v w
    F.D r.1 = -(gain u v w * r.1) ∧ F.D r.2 = -(gain u v w * r.2) := by
  have he : err (layer u) (layer v) (layer w) = layer (residual u v w) := by
    simp only [err, mm, layer, residual, Mat.mk.injEq, true_and]
    constructor <;> ring
  unfold trains at h
  rw [he] at h
  exact chain F u v w (residual u v w) h.1 h.2.1 h.2.2

private theorem size (u v w : A × A) :
    let r := residual u v w
    (1-r.1)^2 + r.2^2 = normSq u * normSq v * normSq w := by
  simp only [residual, err, mm, layer, normSq]
  ring

private theorem nn (p : A × A) (t : K) : 0 ≤ F.E t (normSq p) := by
  simp only [normSq, map_add, map_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem gain_nn (u v w : A × A) (t : K) : 0 ≤ F.E t (gain u v w) := by
  simp only [gain, map_add, map_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (nn F v t) (nn F w t))
    (mul_nonneg (nn F u t) (nn F w t))) (mul_nonneg (nn F u t) (nn F v t))

private theorem bound {a b d c : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : c ≤ 1) (hp : c ≤ a*b*d) : c ≤ b*d + a*d + a*b := by
  have hab := mul_nonneg ha hb
  have had := mul_nonneg ha hd
  have hbd := mul_nonneg hb hd
  by_cases h : a ≤ 1
  · nlinarith only [hp, hab, had, mul_le_mul_of_nonneg_right h hbd]
  by_cases k : b ≤ 1
  · nlinarith only [hp, hab, hbd, mul_le_mul_of_nonneg_right k had]
  nlinarith only [hc, had, hbd, mul_le_mul (le_of_not_ge h) (le_of_not_ge k)
    (zero_le_one' K) ha]

/-- The residual does not rotate in output space. -/
private theorem line (r : A × A) (g : A)
    (hx : F.D r.1 = -(g * r.1)) (hy : F.D r.2 = -(g * r.2))
    (hg : ∀ t, 0 ≤ F.E t g) (t : K) (ht : 0 ≤ t) :
    F.E 0 r.1 * F.E t r.2 - F.E 0 r.2 * F.E t r.1 = 0 := by
  let J := F.C (F.E 0 r.1) * r.2 - F.C (F.E 0 r.2) * r.1
  have hj : F.D J = -(g * J) := by
    simp only [J, F.d_sub, F.d_mul, F.d_const, hx, hy]
    ring
  have h0 : F.E 0 J = 0 := by
    simp only [J, map_sub, map_mul, F.eval_const]
    ring
  have h : F.E t (J*J) ≤ F.E 0 (J*J) := by
    apply anti F _ 0 t le_rfl ht
    intro x _
    rw [F.d_mul, hj]
    simp only [map_add, map_neg, map_mul]
    nlinarith only [mul_nonneg (hg x) (mul_self_nonneg (F.E x J))]
  rw [map_mul, map_mul, h0, zero_mul] at h
  have hz : F.E t J = 0 := by
    exact mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg _))
  simpa only [J, map_sub, map_mul, F.eval_const] using hz

private theorem chord {a b x y : K} (hb : b ≠ 0) (hl : a*y - b*x = 0) :
    0 < b^2/(a*a+b*b) ∧ b^2/(a*a+b*b) ≤ 1 ∧
    b^2/(a*a+b*b) ≤ (1-x)^2 + y^2 := by
  have hp : 0 < a*a+b*b := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hb)
  refine ⟨div_pos (sq_pos_of_ne_zero hb) hp, (div_le_iff₀ hp).mpr ?_,
    (div_le_iff₀ hp).mpr ?_⟩
  · nlinarith only [sq_nonneg a]
  have hid : ((1-x)^2+y^2)*(a*a+b*b) =
      (a*(1-x)-b*y)^2 + (b+(a*y-b*x))^2 := by ring
  rw [hid, hl, add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem rate (r : A × A) (g : A) (c : K) (hc : 0 < c)
    (hx : F.D r.1 = -(g * r.1)) (hy : F.D r.2 = -(g * r.2))
    (hg : ∀ t, 0 ≤ t → c ≤ F.E t g)
    (s t : K) (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + 2*c*(t-s)) * F.E t (normSq r) ≤ F.E s (normSq r) := by
  let W := 1 + F.C (2*c) * (F.time - F.C s)
  have hw (x) (hx0 : 0 ≤ x) : F.E x W = 1 + 2*c*(x-s) := by
    simp only [W, map_add, map_one, map_mul, map_sub, F.eval_const, F.eval_time x hx0]
  have hd : F.D W = F.C (2*c) := by
    simp only [W, F.d_add, F.d_one, F.d_mul, F.d_const, F.d_sub, F.d_time]
    ring
  have hl : F.D (normSq r) = -((g+g)*normSq r) := by
    simp only [normSq, F.d_add, F.d_mul, hx, hy]
    ring
  have h : F.E t (W * normSq r) ≤ F.E s (W * normSq r) := by
    apply anti F _ s t hs hst
    intro x hxs
    have cg := hg x (hs.trans hxs)
    have sign : 0 ≤ 2*c*(x-s) := mul_nonneg (mul_nonneg zero_le_two hc.le) (sub_nonneg.mpr hxs)
    have small : 2*c - F.E x W * (F.E x g + F.E x g) ≤ 0 := by
      rw [hw x (hs.trans hxs)]
      nlinarith only [cg, mul_nonneg sign (hc.le.trans cg)]
    rw [F.d_mul, hd, hl]
    simp only [map_add, map_neg, map_mul, F.eval_const]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg small (nn F r x)]
  rw [map_mul, map_mul, hw t (hs.trans hst), hw s hs, sub_self, mul_zero, add_zero, one_mul] at h
  exact h

end ConformalFlow

open ConformalFlow in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_09852_c2.main := by
  intro K A _ _ _ _ F u v w h
  let r := residual u v w
  let c := (F.E 0 r.2)^2 / F.E 0 (normSq r)
  change F.E 0 r.2 ≠ 0 → 0 < c ∧ _
  intro hb
  obtain ⟨hx, hy⟩ := dynamics F u v w h
  have info (t : K) (ht : 0 ≤ t) :
      0 < c ∧ c ≤ 1 ∧ c ≤ (1-F.E t r.1)^2 + (F.E t r.2)^2 := by
    have hz := line F r _ hx hy (gain_nn F u v w) t ht
    simpa only [c, normSq, map_add, map_mul] using chord hb hz
  have hc := (info 0 le_rfl).1
  have low (t : K) (ht : 0 ≤ t) : c ≤ F.E t (gain u v w) := by
    have hprod : c ≤ F.E t (normSq u) * F.E t (normSq v) * F.E t (normSq w) := by
      rw [← map_mul, ← map_mul, ← size u v w, map_add, map_pow, map_pow, map_sub, map_one]
      exact (info t ht).2.2
    simp only [gain, map_add, map_mul]
    exact bound (nn F u t) (nn F v t) (nn F w t) (info t ht).2.1 hprod
  have step := rate F r _ c hc hx hy low
  refine ⟨hc, step, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0:K) ≤ n := Nat.cast_nonneg _
    have next := step n (n+1) hn (le_add_of_nonneg_right zero_le_one)
    rw [add_sub_cancel_left, mul_one] at next
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left next (pow_nonneg (by linarith : 0 ≤ 1+2*c) n)).trans ih
