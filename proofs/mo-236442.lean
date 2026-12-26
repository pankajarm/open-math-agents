import OMAStatements.S_mo_236442
import Mathlib

namespace OMA_H_S
open OMA.S_mo_236442 Real Set

lemma step_right (F F' : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b) (hC : 0 ≤ C)
    (hF : ∀ t, HasDerivAt F (F' t) t) (h0 : F a = 0)
    (hb : ∀ t ∈ Icc a b, |F' t| ≤ C * exp (2*(t-a))) : |F b| ≤ C * exp (2*(b-a)) / 2 := by
  have hB : ∀ t, HasDerivAt (fun t => C * exp (2*(t-a)) / 2) (C * exp (2*(t-a))) t := by
    intro t
    have := (((((hasDerivAt_id t).sub_const a).const_mul 2).exp).const_mul C).div_const 2
    exact this.congr_deriv (by simp only [id]; ring)
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := a) (b := b) (f := F) (f' := F')
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => (hF t).hasDerivWithinAt)
    (B := fun t => C * exp (2*(t-a)) / 2) (B' := fun t => C * exp (2*(t-a)))
    (by simp [h0]; positivity) hB
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t (Ico_subset_Icc_self ht))
  simpa using this (right_mem_Icc.2 hab)

lemma step (F F' : ℝ → ℝ) (a b C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t, HasDerivAt F (F' t) t) (h0 : F a = 0)
    (hb : ∀ t ∈ uIcc a b, |F' t| ≤ C * exp (2*|t-a|)) : |F b| ≤ C * exp (2*|b-a|) / 2 := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine step_right F F' a b C h hC hF h0 (fun t ht => ?_)
    have := hb t (by rw [uIcc_of_le h]; exact ht)
    rwa [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
  · have := step_right (fun t => F (2*a-t)) (fun t => -F' (2*a-t)) a (2*a-b) C (by linarith) hC
      (fun t => by
        have := (hF (2*a-t)).comp t ((hasDerivAt_id t).const_sub (2*a))
        exact this.congr_deriv (by ring))
      (by rw [show 2*a-a = a by ring]; exact h0)
      (fun t ht => by
        have := hb (2*a-t) (by
          rw [uIcc_of_ge h]; constructor <;> linarith [ht.1, ht.2])
        rw [abs_neg]
        rwa [show |2*a-t-a| = t - a by
          rw [show 2*a-t-a = -(t-a) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 ht.1)]] at this)
    rw [show 2*a-(2*a-b) = b by ring, show 2*a-b-a = a-b by ring] at this
    rwa [abs_of_nonpos (sub_nonpos.2 h), neg_sub]

lemma sin_lip (x y : ℝ) : |sin x - sin y| ≤ |x - y| := by
  have := lipschitzWith_sin.dist_le_mul x y
  simpa [Real.dist_eq] using this

lemma uniq (f g p q : SGField) (hf : Solves f p) (hg : Solves g q)
    (h1 : ∀ s, f s s = g s s) (h2 : ∀ s, p s s = q s s) : f = g := by
  funext u v
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max |u| |v| := ⟨_, rfl⟩
  have hu : u ∈ Icc (-R) R := abs_le.1 (hR ▸ le_max_left _ _)
  have hv : v ∈ Icc (-R) R := abs_le.1 (hR ▸ le_max_right _ _)
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  let φ : ℝ × ℝ → ℝ := fun z => |f z.1 z.2 - g z.1 z.2| * exp (-(2*|z.1-z.2|))
  have hφ : Continuous φ := by
    have a : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := hf.1
    have b : Continuous (fun z : ℝ × ℝ => g z.1 z.2) := hg.1
    exact (a.sub b).abs.mul (by fun_prop)
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMaxOn
    ⟨(u, v), hu, hv⟩ hφ.continuousOn
  have hS : 0 ≤ φ z := mul_nonneg (abs_nonneg _) (exp_pos _).le
  have bnd : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |f x y - g x y| ≤ φ z * exp (2*|x-y|) := by
    intro x hx y hy
    have := hmax (show (x, y) ∈ K from ⟨hx, hy⟩)
    have e : φ (x, y) * exp (2*|x-y|) = |f x y - g x y| := by
      simp only [φ]
      rw [mul_assoc, ← exp_add]; simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  have sub : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, uIcc x y ⊆ Icc (-R) R :=
    fun x hx y hy => uIcc_subset_Icc hx hy
  have qb : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |p x y - q x y| ≤ φ z / 2 * exp (2*|x-y|) := by
    intro x hx y hy
    have := step (fun t => p x t - q x t) (fun t => sin (f x t) - sin (g x t)) x y (φ z) hS
      (fun t => (hf.2 x t).2.sub (hg.2 x t).2) (by simp [h2])
      (fun t ht => by
        refine (sin_lip _ _).trans ?_
        rw [abs_sub_comm t x]
        exact bnd x hx t (sub x hx y hy ht))
    rw [abs_sub_comm y x] at this
    linarith
  have db : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |f x y - g x y| ≤ φ z / 4 * exp (2*|x-y|) := by
    intro x hx y hy
    have := step (fun t => f t y - g t y) (fun t => p t y - q t y) y x (φ z / 2) (by positivity)
      (fun t => (hf.2 t y).1.sub (hg.2 t y).1) (by simp [h1])
      (fun t ht => qb t (sub y hy x hx ht) y hy)
    linarith
  have hz0 : φ z ≤ φ z / 4 := by
    have := db z.1 hz.1 z.2 hz.2
    have h := mul_le_mul_of_nonneg_right this (exp_pos (-(2*|z.1-z.2|))).le
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
    exact h
  have : φ z = 0 := by linarith
  have := bnd u hu v hv
  rw [‹φ z = 0›, zero_mul] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

lemma gen (val slp : ℝ → ℝ) (T p : SGField) (h : Solves T p)
    (h1 : ∀ s, T s s = val s) (h2 : ∀ s, p s s = slp s) : Generates val slp T := by
  intro f
  constructor
  · rintro ⟨q, hq, a⟩
    exact uniq f T q p hq h (fun s => by rw [(a s).1, h1]) (fun s => by rw [(a s).2, h2])
  · rintro rfl
    exact ⟨p, h, fun s => ⟨h1 s, h2 s⟩⟩

lemma sin4 (x : ℝ) : sin (4 * arctan x) = 4*x*(1-x^2)/(1+x^2)^2 := by
  have hx : (0:ℝ) < 1 + x^2 := by positivity
  have c2 := cos_sq_arctan x
  have s : sin (arctan x) = x * cos (arctan x) := by
    have := tan_mul_cos (cos_arctan_pos x).ne'
    rw [tan_arctan] at this
    exact this.symm
  rw [show 4 * arctan x = 2*(2*arctan x) by ring, sin_two_mul, sin_two_mul, cos_two_mul, s]
  rw [show 2 * (2 * (x * cos (arctan x)) * cos (arctan x)) * (2 * cos (arctan x) ^ 2 - 1)
      = 4 * x * cos (arctan x) ^ 2 * (2 * cos (arctan x) ^ 2 - 1) by ring, c2]
  field_simp
  ring

lemma d1 (N D : ℝ → ℝ) (N' D' x : ℝ) (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x)
    (h : D x ≠ 0) : HasDerivAt (fun r => 4 * arctan (N r / D r))
      (4 * (N' * D x - N x * D') / (D x^2 + N x^2)) x := by
  have := ((hN.div hD h).arctan).const_mul 4
  refine this.congr_deriv ?_
  have : D x^2 + N x^2 ≠ 0 := by
    have := pow_two_pos_of_ne_zero h
    positivity
  simp only [Pi.div_apply]
  field_simp

lemma d2 (M N D : ℝ → ℝ) (M' N' D' x : ℝ) (hM : HasDerivAt M M' x)
    (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x) (h : D x ≠ 0)
    (e : M' * (D x^2 + N x^2) - M x * (2 * D x * D' + 2 * N x * N') = N x * D x * (D x^2 - N x^2)) :
    HasDerivAt (fun r => 4 * M r / (D r^2 + N r^2)) (sin (4 * arctan (N x / D x))) x := by
  have h0 : D x^2 + N x^2 ≠ 0 := by
    have := pow_two_pos_of_ne_zero h
    positivity
  have := (hM.const_mul 4).div ((hD.pow 2).add (hN.pow 2)) h0
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [sin4]
  have e1 : 1 + (N x / D x)^2 = (D x^2 + N x^2) / D x^2 := by field_simp
  have e2 : 1 - (N x / D x)^2 = (D x^2 - N x^2) / D x^2 := by field_simp
  rw [e1, e2]
  field_simp
  push_cast
  linear_combination e

lemma br (k w m : ℝ) (hm : m * w = -k) (hkw : k^2+w^2 = 1) :
    Solves (fun u v => 4 * arctan (m * sin (w*(u-v)) / cosh (k*(u+v))))
      (fun u v => 4 * (m * (w * cos (w*(u-v)) * cosh (k*(u+v)) - k * sin (w*(u-v)) * sinh (k*(u+v))))
        / (cosh (k*(u+v))^2 + (m * sin (w*(u-v)))^2)) := by
  constructor
  · have : Continuous (fun z : ℝ × ℝ => m * sin (w*(z.1-z.2)) / cosh (k*(z.1+z.2))) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun z => (cosh_pos _).ne')
    exact (continuous_arctan.comp this).const_mul 4
  intro u v
  constructor
  · have a : HasDerivAt (fun r => w*(r-v)) w u := by
      simpa using ((hasDerivAt_id u).sub_const v).const_mul w
    have b : HasDerivAt (fun r => k*(r+v)) k u := by
      simpa using ((hasDerivAt_id u).add_const v).const_mul k
    have := d1 (fun r => m * sin (w*(r-v))) (fun r => cosh (k*(r+v))) _ _ u
      (a.sin.const_mul m) b.cosh (cosh_pos _).ne'
    exact this.congr_deriv (by ring)
  · have a : HasDerivAt (fun r => w*(u-r)) (-w) v := by
      simpa using ((hasDerivAt_id v).const_sub u).const_mul w
    have b : HasDerivAt (fun r => k*(u+r)) k v := by
      simpa using ((hasDerivAt_id v).const_add u).const_mul k
    have M := (((a.cos.const_mul w).mul b.cosh).sub ((a.sin.const_mul k).mul b.sinh)).const_mul m
    refine d2 _ (fun r => m * sin (w*(u-r))) (fun r => cosh (k*(u+r))) _ _ _ v M
      (a.sin.const_mul m) b.cosh (cosh_pos _).ne' ?_
    try simp only [Pi.sub_apply, Pi.mul_apply]
    have h1 := cos_sq_add_sin_sq (w*(u-v))
    have h2 := sinh_sq (k*(u+v))
    have hk : k = -(m*w) := by linarith
    generalize sin (w*(u-v)) = σ at *
    generalize cos (w*(u-v)) = γ at *
    generalize cosh (k*(u+v)) = c at *
    generalize sinh (k*(u+v)) = S at *
    subst hk
    have h3 : m^2*w^2 + w^2 = 1 := by linear_combination hkw
    linear_combination (2*m^3*w^2*σ*c) * h1 + (2*m^3*w^2*σ*c) * h2 + m*σ*c*(c^2-m^2*σ^2) * h3

lemma ku :
    Solves kuen (fun u v => 4 * (-cosh (u+v) - (-(u-v)) * sinh (u+v))
        / (cosh (u+v)^2 + (-(u-v))^2)) := by
  constructor
  · have : Continuous (fun z : ℝ × ℝ => -(z.1-z.2) / cosh (z.1+z.2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun z => (cosh_pos _).ne')
    exact (continuous_arctan.comp this).const_mul 4
  intro u v
  constructor
  · have a : HasDerivAt (fun r => -(r-v)) (-1) u := ((hasDerivAt_id u).sub_const v).neg
    have b : HasDerivAt (fun r => r+v) 1 u := (hasDerivAt_id u).add_const v
    have := d1 (fun r => -(r-v)) (fun r => cosh (r+v)) _ _ u a b.cosh (cosh_pos _).ne'
    exact this.congr_deriv (by ring)
  · have a : HasDerivAt (fun r => -(u-r)) 1 v := by
      simpa using ((hasDerivAt_id v).const_sub u).fun_neg
    have b : HasDerivAt (fun r => u+r) 1 v := (hasDerivAt_id v).const_add u
    have M := (b.cosh.neg).sub (a.mul b.sinh)
    refine d2 _ (fun r => -(u-r)) (fun r => cosh (u+r)) _ _ _ v M a b.cosh (cosh_pos _).ne' ?_
    try simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    have h2 := sinh_sq (u+v)
    generalize cosh (u+v) = c at *
    generalize sinh (u+v) = S at *
    linear_combination (2*(-(u-v))*c) * h2

lemma dk (a b : ℝ) (hab : b^2 - a^2 = 1) :
    Solves (dini a b) (fun u v => 4 * ((a+b) * exp (b*(u+v) + a*(u-v)))
        / (1^2 + (exp (b*(u+v) + a*(u-v)))^2)) := by
  constructor
  · unfold dini
    exact (continuous_arctan.comp (by fun_prop :
      Continuous (fun z : ℝ × ℝ => exp (b*(z.1+z.2) + a*(z.1-z.2))))).const_mul 4
  intro u v
  constructor
  · have z : HasDerivAt (fun r => b*(r+v) + a*(r-v)) (a+b) u := by
      have := (((hasDerivAt_id u).add_const v).const_mul b).add
        (((hasDerivAt_id u).sub_const v).const_mul a)
      exact this.congr_deriv (by ring)
    have := d1 (fun r => exp (b*(r+v) + a*(r-v))) (fun _ => 1) _ _ u z.exp (hasDerivAt_const _ _)
      one_ne_zero
    simp only [div_one] at this
    exact this.congr_deriv (by ring)
  · have z : HasDerivAt (fun r => b*(u+r) + a*(u-r)) (b-a) v := by
      have := (((hasDerivAt_id v).const_add u).const_mul b).add
        (((hasDerivAt_id v).const_sub u).const_mul a)
      exact this.congr_deriv (by ring)
    have := d2 (fun r => (a+b) * exp (b*(u+r) + a*(u-r))) (fun r => exp (b*(u+r) + a*(u-r)))
      (fun _ => 1) _ _ _ v (z.exp.const_mul (a+b)) z.exp (hasDerivAt_const _ _) one_ne_zero (by
        generalize exp (b*(u+v) + a*(u-v)) = E
        linear_combination (E*(1-E^2)) * hab)
    simp only [div_one] at this
    exact this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_236442.main := by
  open OMA_H_S OMA.S_mo_236442 Real in
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine gen _ _ _ _ ku (fun s => by simp [kuen]) (fun s => ?_)
    have := (cosh_pos (2*s)).ne'
    simp only [sub_self, neg_zero, zero_mul, sub_zero, ← two_mul]
    field_simp
    ring
  · intro k w hk hw hkw
    have hm : -(k/w) * w = -k := by field_simp
    have e : breather k w = fun u v => 4 * arctan (-(k/w) * sin (w*(u-v)) / cosh (k*(u+v))) := by
      funext u v
      unfold breather
      rw [neg_mul]
    rw [e]
    refine gen _ _ _ _ (br k w _ hm hkw) (fun s => by simp) (fun s => ?_)
    have := (cosh_pos (2*k*s)).ne'
    simp only [sub_self, mul_zero, sin_zero, cos_zero, zero_mul, sub_zero]
    rw [show k*(s+s) = 2*k*s by ring]
    rw [show -(k/w) * (w * 1 * cosh (2*k*s)) = (-(k/w) * w) * cosh (2*k*s) by ring, hm]
    field_simp
    ring
  · intro a b hab
    have e : ∀ s : ℝ, b*(s+s) + a*(s-s) = 2*b*s := fun s => by ring
    refine gen _ _ _ _ (dk a b hab) (fun s => by simp only [dini, e]) (fun s => ?_)
    simp only [e]
    rw [cosh_eq, exp_neg]
    have := exp_pos (2*b*s)
    field_simp
    ring
  · intro g h hg hh
    refine gen _ _ _ (fun u v => h (u+v)) ⟨?_, fun u v => ⟨?_, ?_⟩⟩
      (fun s => by rw [two_mul]) (fun s => by rw [two_mul])
    · have : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
      exact this.comp (continuous_fst.add continuous_snd)
    · exact (hg (u+v)).comp_add_const u v
    · exact (hh (u+v)).comp_const_add u v
