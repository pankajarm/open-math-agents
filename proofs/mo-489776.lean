import OMAStatements.S_mo_489776
import Mathlib

namespace OMA_H_S
open OMA.S_mo_489776 Real

lemma const0 (g : ℝ → ℝ) (h : ∀ r, HasDerivAt g 0 r) (a b : ℝ) : g a = g b :=
  is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) a b

noncomputable def sol (j : ℕ) (k : ℤ) (b : Bool) : Fields :=
  { a := fun _ _ => δ j
    u := fun _ _ => k
    v := fun _ _ => δ j * k
    z := fun _ _ => cond b 1 (-1) * Real.sqrt (1 - (δ j * k)^2)
    x := fun t s => cos (k*t+s) - 1
    y := fun t s => sin (k*t+s) }

lemma dpos (j : ℕ) : 0 < δ j := by unfold δ; positivity

lemma bound (j : ℕ) (k : ℤ) : (δ j * k)^2 < 1 ↔ -(j:ℤ) ≤ k ∧ k ≤ j := by
  have hd : (0:ℝ) < j + 1/2 := by positivity
  rw [sq_lt_one_iff_abs_lt_one, abs_mul, abs_of_pos (dpos j)]
  unfold δ
  rw [one_div_mul_eq_div, div_lt_one hd, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have a : (k:ℝ) < ((j+1 : ℤ) : ℝ) := by push_cast; linarith
    have b : ((-(j:ℤ)-1 : ℤ) : ℝ) < (k:ℝ) := by push_cast; linarith
    have a' := Int.cast_lt.mp a
    have b' := Int.cast_lt.mp b
    omega
  · rintro ⟨h1, h2⟩
    have a : (k:ℝ) ≤ ((j:ℤ):ℝ) := Int.cast_le.mpr h2
    have b : ((-(j:ℤ) : ℤ) : ℝ) ≤ (k:ℝ) := Int.cast_le.mpr h1
    push_cast at a b
    constructor <;> linarith

lemma good (j : ℕ) (k : ℤ) (b : Bool) (hk : -(j:ℤ) ≤ k ∧ k ≤ j) : Good j (sol j k b) := by
  have h1 := (bound j k).mpr hk
  refine ⟨by simp [sol], by simp [sol], by simp [sol, sin_int_mul_pi], fun t s => ?_⟩
  have dt : HasDerivAt (fun r : ℝ => (k:ℝ)*r+s) k t := by
    simpa using ((hasDerivAt_id t).const_mul (k:ℝ)).add_const s
  have ds : HasDerivAt (fun r : ℝ => (k:ℝ)*t+r) 1 s := by
    simpa using (hasDerivAt_id s).const_add ((k:ℝ)*t)
  refine ⟨rfl, rfl, ?_, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · have hs := Real.sq_sqrt (show 0 ≤ 1 - (δ j * k)^2 by linarith)
    have hc : (cond b (1:ℝ) (-1))^2 = 1 := by cases b <;> norm_num
    simp only [sol]
    rw [mul_pow, hc, hs]; ring
  · simp only [sol]
    exact (dt.cos.sub_const 1).congr_deriv (by ring)
  · simp only [sol]
    exact dt.sin.congr_deriv (by ring)
  · simp only [sol]
    exact (ds.cos.sub_const 1).congr_deriv (by ring)
  · simp only [sol]
    exact ds.sin.congr_deriv (by ring)

lemma classify (j : ℕ) (f : Fields) (h : Good j f) :
    ∃ k : ℤ, (-(j:ℤ) ≤ k ∧ k ≤ j) ∧ ∃ b, f = sol j k b := by
  obtain ⟨hx0, hy0, hyp, h⟩ := h
  set c := f.u 0 0 with hc
  set z0 := f.z 0 0 with hz
  have hu : ∀ t s, f.u t s = c := by
    intro t s
    have a := const0 (fun r => f.u r s) (fun r => (h r s).2.2.2.1) t 0
    have b := const0 (f.u 0) (fun r => (h 0 r).2.2.2.2.1) s 0
    exact a.trans b
  have hzz : ∀ t s, f.z t s = z0 := by
    intro t s
    have a := const0 (fun r => f.z r s) (fun r => (h r s).2.2.2.2.2.1) t 0
    have b := const0 (f.z 0) (fun r => (h 0 r).2.2.2.2.2.2.1) s 0
    exact a.trans b
  set P : ℝ → ℝ → ℝ := fun t s => (f.x t s + 1) * cos (c*t+s) + f.y t s * sin (c*t+s) with hP
  set Q : ℝ → ℝ → ℝ := fun t s => f.y t s * cos (c*t+s) - (f.x t s + 1) * sin (c*t+s) with hQ
  have dt : ∀ t s, HasDerivAt (fun r => P r s) 0 t ∧ HasDerivAt (fun r => Q r s) 0 t := by
    intro t s
    have d : HasDerivAt (fun r : ℝ => c*r+s) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const s
    have e := h t s
    have X := e.2.2.2.2.2.2.2.1.add_const 1
    have Y := e.2.2.2.2.2.2.2.2.1
    rw [hu] at X Y
    exact ⟨((X.mul d.cos).add (Y.mul d.sin)).congr_deriv (by ring),
      ((Y.mul d.cos).sub (X.mul d.sin)).congr_deriv (by ring)⟩
  have ds : ∀ t s, HasDerivAt (P t) 0 s ∧ HasDerivAt (Q t) 0 s := by
    intro t s
    have d : HasDerivAt (fun r : ℝ => c*t+r) 1 s := by
      simpa using (hasDerivAt_id s).const_add (c*t)
    have e := h t s
    have X := e.2.2.2.2.2.2.2.2.2.1.add_const 1
    have Y := e.2.2.2.2.2.2.2.2.2.2
    exact ⟨((X.mul d.cos).add (Y.mul d.sin)).congr_deriv (by ring),
      ((Y.mul d.cos).sub (X.mul d.sin)).congr_deriv (by ring)⟩
  have P1 : ∀ t s, P t s = 1 := by
    intro t s
    have a := const0 (fun r => P r s) (fun r => (dt r s).1) t 0
    have b := const0 (P 0) (fun r => (ds 0 r).1) s 0
    rw [a.trans b]; simp [hP, hx0]
  have Q0 : ∀ t s, Q t s = 0 := by
    intro t s
    have a := const0 (fun r => Q r s) (fun r => (dt r s).2) t 0
    have b := const0 (Q 0) (fun r => (ds 0 r).2) s 0
    rw [a.trans b]; simp [hQ, hy0]
  have hxy : ∀ t s, f.x t s = cos (c*t+s) - 1 ∧ f.y t s = sin (c*t+s) := by
    intro t s
    have p := P1 t s
    have q := Q0 t s
    simp only [hP, hQ] at p q
    have i := sin_sq_add_cos_sq (c*t+s)
    constructor
    · linear_combination cos (c*t+s) * p - sin (c*t+s) * q - (f.x t s + 1) * i
    · linear_combination sin (c*t+s) * p + cos (c*t+s) * q - f.y t s * i
  have hs : sin (c*π) = 0 := by
    have := (hxy π 0).2
    rw [hyp, add_zero] at this
    exact this.symm
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hs
  have hck : c = k := (mul_right_cancel₀ pi_ne_zero hk).symm
  have hv : ∀ t s, f.v t s = δ j * c := by
    intro t s
    rw [(h t s).2.1, (h t s).1, hu]
  have hsq : z0^2 = 1 - (δ j * k)^2 := by
    have := (h 0 0).2.2.1
    rw [hv, hck] at this
    linarith
  have hne : (δ j * k)^2 ≠ 1 := by
    intro e
    have a : |δ j * k| = 1 := (sq_eq_one_iff.mp e).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    rw [abs_mul, abs_of_pos (dpos j)] at a
    unfold δ at a
    have hd : (0:ℝ) < j + 1/2 := by positivity
    rw [one_div_mul_eq_div, div_eq_one_iff_eq hd.ne'] at a
    have b : ((2 * |k| : ℤ) : ℝ) = ((2*(j:ℤ)+1 : ℤ) : ℝ) := by push_cast; rw [a]; ring
    have := Int.cast_injective b
    omega
  have hlt : (δ j * k)^2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg z0]) hne
  refine ⟨k, (bound j k).mp hlt, ?_⟩
  have hz' : z0^2 = (Real.sqrt (1 - (δ j * k)^2))^2 := by
    rw [Real.sq_sqrt (by linarith), hsq]
  have : ∃ b, z0 = cond b 1 (-1) * Real.sqrt (1 - (δ j * k)^2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz' with e | e
    · exact ⟨true, by simpa using e⟩
    · exact ⟨false, by simpa using e⟩
  obtain ⟨b, hb⟩ := this
  refine ⟨b, ?_⟩
  obtain ⟨fa, fu, fv, fz, fx, fy⟩ := f
  simp only [sol, Fields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext t s
  · exact (h t s).1
  · exact (hu t s).trans hck
  · rw [← hck]; exact hv t s
  · exact (hzz t s).trans hb
  · rw [← hck]; exact (hxy t s).1
  · rw [← hck]; exact (hxy t s).2

lemma count (j : ℕ) : Finite (Solutions j) ∧ Nat.card (Solutions j) = 2*(2*j+1) := by
  let F : (Finset.Icc (-(j:ℤ)) j) × Bool → Solutions j := fun p =>
    ⟨sol j p.1.1 p.2, good j _ _ (Finset.mem_Icc.mp p.1.2)⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨k, hk⟩, b⟩ ⟨⟨l, hl⟩, b'⟩ e
      have e' : sol j k b = sol j l b' := congrArg Subtype.val e
      have e1 : (k:ℝ) = l := congrFun (congrFun (congrArg Fields.u e') 0) 0
      have e2 : k = l := Int.cast_injective e1
      subst e2
      have e3 : cond b (1:ℝ) (-1) * Real.sqrt (1 - (δ j * k)^2) =
          cond b' 1 (-1) * Real.sqrt (1 - (δ j * k)^2) :=
        congrFun (congrFun (congrArg Fields.z e') 0) 0
      have hp : 0 < Real.sqrt (1 - (δ j * k)^2) :=
        Real.sqrt_pos.mpr (by have := (bound j k).mpr (Finset.mem_Icc.mp hk); linarith)
      have e4 := mul_right_cancel₀ hp.ne' e3
      have : b = b' := by
        cases b <;> cases b' <;> first | rfl | (norm_num at e4)
      subst this; rfl
    · rintro ⟨f, hf⟩
      obtain ⟨k, hk, b, e⟩ := classify j f hf
      exact ⟨(⟨k, Finset.mem_Icc.mpr hk⟩, b), Subtype.ext e.symm⟩
  refine ⟨Finite.of_surjective F hF.2, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_coe, Int.card_Icc, Fintype.card_bool]
  omega

end OMA_H_S

open OMA.S_mo_489776 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_489776.main := by
  refine ⟨fun j => ⟨dpos j, ?_, (count j).1, (count j).2⟩, ?_, ?_, ?_, ?_⟩
  · unfold δ
    rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  · intro p J hp hs
    have e : (fun n => p n * (Nat.card (Solutions (J n)) : ℝ)) =
        fun n => 4 * (p n * J n) + 2 * p n := by
      funext n
      rw [(count (J n)).2]; push_cast; ring
    rw [e]
    constructor
    · intro h
      have := (h.sub (hs.summable.mul_left 2)).mul_left (1/4)
      exact this.congr fun n => by ring
    · intro h
      exact (h.mul_left 4).add (hs.summable.mul_left 2)
  · intro n; unfold weight; positivity
  · have := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
    have e : (1/2 : ℝ) * (1 - 1/2)⁻¹ = 1 := by norm_num
    rw [e] at this
    exact this
  · intro h
    have l := h.tendsto_atTop_zero
    have ev := l.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
    obtain ⟨n, hn⟩ := ev.exists
    rw [(count (2^n)).2] at hn
    unfold weight at hn
    have e : (1/2 : ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
    have : (0:ℝ) ≤ (1/2)^n := by positivity
    push_cast at hn
    nlinarith
