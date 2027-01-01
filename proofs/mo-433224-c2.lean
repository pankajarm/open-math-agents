import OMAStatements.S_mo_433224_c2
import Mathlib

namespace P1Top
open OMA.S_mo_433224_c2

theorem good {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f) (hs : Function.Surjective f)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsHomeomorph (fun x => (1 - t) * f x + t * x) := by
  have hcont : Continuous (fun x => (1 - t) * f x + t * x) := by fun_prop
  have hmono : StrictMono (fun x => (1 - t) * f x + t * x) := by
    intro x y hxy
    have := hm hxy
    change (1 - t) * f x + t * x < (1 - t) * f y + t * y
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; linarith
    · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr this), mul_nonneg h0 (sub_pos.mpr hxy).le]
  have hsurj : Function.Surjective (fun x => (1 - t) * f x + t * x) := by
    intro y
    obtain ⟨a, ha⟩ := hs y
    have h2 : (1 - t) * f (min a y) + t * min a y ≤ y := by
      have e1 : f (min a y) ≤ y := (hm.monotone (min_le_left a y)).trans_eq ha
      nlinarith [mul_le_mul_of_nonneg_left e1 (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left (min_le_right a y) h0]
    have h3 : y ≤ (1 - t) * f (max a y) + t * max a y := by
      have e1 : y ≤ f (max a y) := ha.symm.trans_le (hm.monotone (le_max_left a y))
      nlinarith [mul_le_mul_of_nonneg_left e1 (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left (le_max_right a y) h0]
    exact mem_range_of_exists_le_of_exists_ge hcont ⟨_, h2⟩ ⟨_, h3⟩
  exact (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph.isHomeomorph

/-- The orientation sign of `f`. -/
noncomputable def e (f : Top1) : ℝ := (f.1 1 - f.1 0) / |f.1 1 - f.1 0|

theorem cases (f : Top1) : (StrictMono f.1 ∧ e f = 1) ∨ (StrictAnti f.1 ∧ e f = -1) := by
  rcases f.1.continuous.strictMono_of_inj f.2.injective with h | h
  · left
    have : 0 < f.1 1 - f.1 0 := sub_pos.mpr (h one_pos)
    exact ⟨h, by rw [e, abs_of_pos this, div_self this.ne']⟩
  · right
    have : f.1 1 - f.1 0 < 0 := sub_neg.mpr (h one_pos)
    exact ⟨h, by rw [e, abs_of_neg this, div_neg, div_self this.ne]⟩

theorem e_cont : Continuous e := by
  have h : ∀ x : ℝ, Continuous fun f : Top1 => f.1 x := fun x =>
    (continuous_eval_const x).comp continuous_subtype_val
  refine ((h 1).sub (h 0)).div ((h 1).sub (h 0)).abs fun f => ?_
  rw [abs_ne_zero, sub_ne_zero]
  exact fun h => one_ne_zero (f.2.injective h)

noncomputable def H (t : ℝ) (f : Top1) : C(ℝ, ℝ) :=
  ⟨fun x => (1 - t) * f.1 x + t * (e f * x), by fun_prop⟩

theorem H_homeo {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (f : Top1) : IsHomeomorph (H t f) := by
  rcases cases f with ⟨h, he⟩ | ⟨h, he⟩
  · have := good f.1.continuous h f.2.surjective h0 h1
    have hE : (H t f : ℝ → ℝ) = fun x => (1 - t) * f.1 x + t * x := by
      funext x
      change (1 - t) * f.1 x + t * (e f * x) = _
      rw [he, one_mul]
    rw [hE]; exact this
  · have hs : Function.Surjective fun x => -f.1 x := fun y => by
      obtain ⟨x, hx⟩ := f.2.surjective (-y)
      exact ⟨x, by change -f.1 x = y; rw [hx, neg_neg]⟩
    have := (Homeomorph.neg ℝ).isHomeomorph.comp
      (good (f := fun x => -f.1 x) (by fun_prop) (fun x y hxy => neg_lt_neg (h hxy)) hs h0 h1)
    have hE : (H t f : ℝ → ℝ) = (Homeomorph.neg ℝ) ∘ fun x => (1 - t) * -f.1 x + t * x := by
      funext x
      change (1 - t) * f.1 x + t * (e f * x) = -((1 - t) * -f.1 x + t * x)
      rw [he]; ring
    rw [hE]; exact this

noncomputable def F : C(unitInterval × Top1, Top1) where
  toFun z := ⟨H z.1 z.2, H_homeo z.1.2.1 z.1.2.2 z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have h1 : Continuous fun z : (unitInterval × Top1) × ℝ => z.1.2.1 z.2 :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval continuous_snd
    have h2 : Continuous fun z : (unitInterval × Top1) × ℝ => e z.1.2 :=
      e_cont.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous fun z : (unitInterval × Top1) × ℝ => (z.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.sub h3).mul h1).add (h3.mul (h2.mul continuous_snd))

theorem F_apply (t : unitInterval) (f : Top1) (x : ℝ) :
    (F (t, f)).1 x = (1 - t) * f.1 x + t * (e f * x) := rfl

theorem ext' {f g : Top1} (h : ∀ x, f.1 x = g.1 x) : f = g := Subtype.ext (ContinuousMap.ext h)

theorem F_one (f : Top1) (x : ℝ) : (F (1, f)).1 x = e f * x := by
  rw [F_apply]; simp

theorem e_comp (f g : Top1) : e (comp f g) = e f * e g := by
  rcases cases f with ⟨hf, ef⟩ | ⟨hf, ef⟩ <;> rcases cases g with ⟨hg, eg⟩ | ⟨hg, eg⟩ <;>
    rcases cases (comp f g) with ⟨h, eh⟩ | ⟨h, eh⟩ <;> rw [ef, eg, eh]
  · norm_num
  · exact absurd (h one_pos) (not_lt.mpr (hf.comp hg one_pos).le)
  · exact absurd (h one_pos) (not_lt.mpr (hf.comp_strictAnti hg one_pos).le)
  · norm_num
  · exact absurd (h one_pos) (not_lt.mpr (hf.comp_strictMono hg one_pos).le)
  · norm_num
  · norm_num
  · exact absurd (h one_pos) (not_lt.mpr (hf.comp hg one_pos).le)

end P1Top

open P1Top OMA.S_mo_433224_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_433224_c2.main := by
  refine ⟨F, fun f => ext' fun x => ?_, fun f => ?_, fun t => ⟨ext' fun x => ?_, ext' fun x => ?_⟩,
    fun f g => ext' fun x => ?_⟩
  · rw [F_apply]; simp
  · rcases cases f with ⟨-, he⟩ | ⟨-, he⟩
    · left; exact ext' fun x => by rw [F_one, he, one_mul]; rfl
    · right; exact ext' fun x => by rw [F_one, he, neg_one_mul]; rfl
  · have he : e idT = 1 := by
      change ((1 : ℝ) - 0) / |1 - 0| = 1
      norm_num
    rw [F_apply, he]
    change (1 - (t : ℝ)) * x + t * (1 * x) = x
    ring
  · have he : e negT = -1 := by
      change (-(1 : ℝ) - -0) / |-1 - -0| = -1
      norm_num
    rw [F_apply, he]
    change (1 - (t : ℝ)) * -x + t * (-1 * x) = -x
    ring
  · rw [F_one, e_comp]
    change _ = (F (1, f)).1 ((F (1, g)).1 x)
    rw [F_one, F_one, mul_assoc]
