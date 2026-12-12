import OMAStatements.S_mo_397310
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_397310
open Real

theorem logtan_deriv (v : ℝ) (h0 : 0 < v) (h1 : v < Real.pi) :
    HasDerivAt (fun v' => Real.log (Real.tan (v' / 2))) (1 / Real.sin v) v := by
  have hc : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : HasDerivAt (fun v' => Real.tan (v' / 2)) (1 / Real.cos (v / 2) ^ 2 * (1 / 2)) v := by
    have := (Real.hasDerivAt_tan hc.ne').comp v ((hasDerivAt_id v).div_const 2)
    simp only [id] at this
    exact this
  have htan : Real.tan (v / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; positivity
  have := ht.log htan
  convert this using 1
  have hsv : Real.sin v = 2 * Real.sin (v / 2) * Real.cos (v / 2) := by
    have := Real.sin_two_mul (v / 2)
    rw [show 2 * (v / 2) = v by ring] at this
    linarith
  rw [hsv, Real.tan_eq_sin_div_cos]
  field_simp

theorem part1 (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
      (∀ i : Fin 3, HasDerivAt (fun u' => diniSurface a b u' v i) (diniDu a b u v i) u) ∧
      (∀ i : Fin 3, HasDerivAt (fun v' => diniSurface a b u v' i) (diniDv a u v i) v) ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * Real.cos v ^ 2 / Real.sin v ∧
      vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 ∧
      0 < vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hsc := Real.sin_sq_add_cos_sq v
  have hsu := Real.sin_sq_add_cos_sq u
  have e1 : vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
    simp only [vecDot3, diniDu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (a ^ 2 * Real.sin v ^ 2) * hsu
  have e2 : vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * Real.cos v ^ 2 / Real.sin v := by
    simp only [vecDot3, diniDu, diniDv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have e3 : vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 := by
    simp only [vecDot3, diniDv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hh : (a * Real.cos u * Real.cos v) * (a * Real.cos u * Real.cos v) +
        (a * Real.sin u * Real.cos v) * (a * Real.sin u * Real.cos v) = a ^ 2 * Real.cos v ^ 2 := by
      linear_combination (a ^ 2 * Real.cos v ^ 2) * hsu
    rw [hh]
    field_simp
    exact hsc
  have e4 : vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 := by
    rw [e1, e2, e3]
    field_simp
    linear_combination (-b ^ 2) * hsc
  refine ⟨?_, ?_, e1, e2, e3, e4, ?_⟩
  · intro i
    fin_cases i
    · show HasDerivAt (fun u' => a * Real.cos u' * Real.sin v) (-(a * Real.sin u * Real.sin v)) u
      exact (((Real.hasDerivAt_cos u).const_mul a).mul_const (Real.sin v)).congr_deriv (by ring)
    · show HasDerivAt (fun u' => a * Real.sin u' * Real.sin v) (a * Real.cos u * Real.sin v) u
      exact (((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.sin v))
    · show HasDerivAt (fun u' => a * (Real.cos v + Real.log (Real.tan (v / 2))) + b * u') b u
      exact (((hasDerivAt_id u).const_mul b).const_add
        (a * (Real.cos v + Real.log (Real.tan (v / 2))))).congr_deriv (by ring)
  · intro i
    fin_cases i
    · show HasDerivAt (fun v' => a * Real.cos u * Real.sin v') (a * Real.cos u * Real.cos v) v
      exact (Real.hasDerivAt_sin v).const_mul (a * Real.cos u)
    · show HasDerivAt (fun v' => a * Real.sin u * Real.sin v') (a * Real.sin u * Real.cos v) v
      exact (Real.hasDerivAt_sin v).const_mul (a * Real.sin u)
    · show HasDerivAt (fun v' => a * (Real.cos v' + Real.log (Real.tan (v' / 2))) + b * u)
        (a * (Real.cos v ^ 2 / Real.sin v)) v
      have h := (((Real.hasDerivAt_cos v).add (logtan_deriv v hv0 (by linarith))).const_mul a).add_const (b * u)
      refine h.congr_deriv ?_
      field_simp
      linear_combination -hsc
  · rw [e4]; positivity

theorem part2 (a b u₁ v₁ u₂ v₂ : ℝ) (ha : 0 < a) (hb : 0 < b)
      (h1 : 0 < v₁) (h2 : v₁ < Real.pi / 2) (h3 : 0 < v₂) (h4 : v₂ < Real.pi / 2)
      (h : diniSurface a b u₁ v₁ = diniSurface a b u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [diniSurface, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have hs1 : 0 < Real.sin v₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin v₂ := Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [Real.pi_pos])
  have hsq : (a * Real.sin v₁) ^ 2 = (a * Real.sin v₂) ^ 2 := by
    have q1 := Real.sin_sq_add_cos_sq u₁
    have q2 := Real.sin_sq_add_cos_sq u₂
    calc (a * Real.sin v₁) ^ 2 = (a * Real.cos u₁ * Real.sin v₁) ^ 2 + (a * Real.sin u₁ * Real.sin v₁) ^ 2 := by
          linear_combination (-(a * Real.sin v₁) ^ 2) * q1
      _ = (a * Real.cos u₂ * Real.sin v₂) ^ 2 + (a * Real.sin u₂ * Real.sin v₂) ^ 2 := by rw [e0, e1]
      _ = (a * Real.sin v₂) ^ 2 := by linear_combination ((a * Real.sin v₂) ^ 2) * q2
  have hss : Real.sin v₁ = Real.sin v₂ := by
    have := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    exact mul_left_cancel₀ ha.ne' this
  have hv : v₁ = v₂ := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hss
  subst hv
  refine ⟨?_, rfl⟩
  have : b * u₁ = b * u₂ := by linarith
  exact mul_left_cancel₀ hb.ne' this


theorem part4 (R : ℝ) (hR : 0 < R) :
      ∃ (a b : ℝ) (p₀ : ℝ × ℝ),
        0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧
        inHyperbolicWedge a b p₀ ∧
        ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p := by
  set C := Real.cosh R with hCdef
  set S := Real.sinh R with hSdef
  have hS : 0 < S := Real.sinh_pos_iff.mpr hR
  have hCS : C ^ 2 = S ^ 2 + 1 := Real.cosh_sq R
  have hC1 : 1 < C := Real.one_lt_cosh.mpr hR.ne'
  have hCmS : 0 < C - S := by nlinarith
  set t := (C - S) / (C + S) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have hkey : (1 - t) * C = (1 + t) * S := by
    rw [ht]; field_simp; ring
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsub : ∀ p : ℝ × ℝ, inHyperbolicDisk (S, 1) p R →
      inHyperbolicWedge ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) p := by
    rintro ⟨x, y⟩ ⟨hy, hd⟩
    simp only at hy hd
    have h2 : (x - S) ^ 2 + (y - 1) ^ 2 < 2 * y * (C - 1) := by
      have h3 : ((x - S) ^ 2 + (y - 1) ^ 2) / (2 * y * 1) < C - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h3
      linarith
    have h4 : (x - S) ^ 2 + (y - C) ^ 2 < S ^ 2 := by nlinarith
    refine ⟨hy, ?_, ?_⟩
    · simp only
      by_contra hx
      push Not at hx
      nlinarith
    · simp only
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden]
      set A := 1 - t ^ 2
      set B := 2 * t
      have hAB : A ^ 2 + B ^ 2 = (1 + t ^ 2) ^ 2 := by ring
      have hu : (A * (y - C) - B * (x - S)) ^ 2 < ((1 + t ^ 2) * S) ^ 2 := by
        have : (A * (y - C) - B * (x - S)) ^ 2 + (B * (y - C) + A * (x - S)) ^ 2 =
          (A ^ 2 + B ^ 2) * ((x - S) ^ 2 + (y - C) ^ 2) := by ring
        rw [hAB] at this
        have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
        have := mul_lt_mul_of_pos_left h4 hpos
        nlinarith [sq_nonneg (B * (y - C) + A * (x - S))]
      have hu2 : -((1 + t ^ 2) * S) < A * (y - C) - B * (x - S) := by
        exact (abs_lt.mp (abs_lt_of_sq_lt_sq hu (by positivity))).1
      have : A * C - B * S - (1 + t ^ 2) * S = (1 + t) * ((1 - t) * C - (1 + t) * S) := by ring
      rw [hkey, sub_self, mul_zero] at this
      linarith
  refine ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), (S, 1), ?_, ?_, ?_, ?_, hsub⟩
  · apply div_pos _ hden; nlinarith
  · positivity
  · field_simp; ring
  · apply hsub
    refine ⟨one_pos, ?_⟩
    simp only [sub_self]
    norm_num
    exact hR.ne'


theorem rho_du (a b u v : ℝ) : HasDerivAt (fun u' => diniRho a b u' v) b u := by
  have := (((hasDerivAt_id u).const_mul b).add_const (a * Real.log (Real.tan (v / 2)))).sub_const
    ((1 / 2) * Real.log ((1 - a * Real.cos v) / (1 + a * Real.cos v)))
  exact this.congr_deriv (by simp)

theorem rho_dv (a b u v : ℝ) (ha : 0 < a) (ha1 : a < 1) (hab : a ^ 2 + b ^ 2 = 1)
    (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    HasDerivAt (fun v' => diniRho a b u v')
      (a * b ^ 2 * Real.cos v ^ 2 / (Real.sin v * (a ^ 2 * Real.sin v ^ 2 + b ^ 2))) v := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hc1 : Real.cos v ≤ 1 := Real.cos_le_one v
  have hsc := Real.sin_sq_add_cos_sq v
  have hp : 0 < 1 + a * Real.cos v := by positivity
  have hm : 0 < 1 - a * Real.cos v := by nlinarith
  have hg : HasDerivAt (fun v' => (1 - a * Real.cos v') / (1 + a * Real.cos v'))
      (((-(a * -Real.sin v)) * (1 + a * Real.cos v) - (1 - a * Real.cos v) * (a * -Real.sin v))
        / (1 + a * Real.cos v) ^ 2) v := by
    have h1 := ((Real.hasDerivAt_cos v).const_mul a).const_sub 1
    have h2 := ((Real.hasDerivAt_cos v).const_mul a).const_add 1
    exact h1.div h2 hp.ne'
  have hl := hg.log (by positivity)
  have hlt := logtan_deriv v hv0 (by linarith)
  have := ((((hasDerivAt_const v (b * u)).add (hlt.const_mul a))).sub (hl.const_mul (1 / 2)))
  refine this.congr_deriv ?_
  field_simp
  linear_combination (-2*a*(a^4*Real.sin v^2 - a^2*b^2*Real.cos v^2 + a^2*b^2*Real.sin v^2 + b^2)) * hsc + (2*a^3*Real.sin v^2*(Real.sin v - 1)*(Real.sin v + 1)) * hab


theorem part3c (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) (u v : ℝ)
    (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
        ∃ (xu xv yu yv : ℝ),
          HasDerivAt (fun u' => (diniToH2 a b u' v).1) xu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').1) xv v ∧
          HasDerivAt (fun u' => (diniToH2 a b u' v).2) yu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').2) yv v ∧
          ∀ (du dv : ℝ),
            ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) / (diniToH2 a b u v).2 ^ 2 =
              vecDot3
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i) := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hsc := Real.sin_sq_add_cos_sq v
  have hsu := Real.sin_sq_add_cos_sq u
  have ha1 : a < 1 := by nlinarith
  have hDpos : 0 < a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by positivity
  have hDd : HasDerivAt (fun v' => Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))
      (a ^ 2 * Real.sin v * Real.cos v / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)) v := by
    have h1 := (((Real.hasDerivAt_sin v).pow 2).const_mul (a ^ 2)).add_const (b ^ 2)
    have h2 := h1.sqrt hDpos.ne'
    simp only [Pi.pow_apply] at h2
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hD2 : Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) ^ 2 = a ^ 2 * Real.sin v ^ 2 + b ^ 2 :=
    Real.sq_sqrt hDpos.le
  have hD0 : 0 < Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hDpos
  have hrv := rho_dv a b u v ha ha1 hab hv0 hv1
  have hru := rho_du a b u v
  set D := Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) with hDdef
  set Ee := Real.exp (diniRho a b u v) with hEe
  have hE0 : 0 < Ee := Real.exp_pos _
  refine ⟨b * (Ee * (a * Real.sin v / D)),
    Ee * a * b ^ 2 * Real.cos v * (a * Real.cos v + 1) / D ^ 3,
    b * (Ee * (b / D)),
    Ee * a * b * Real.cos v * (b ^ 2 * Real.cos v - a * Real.sin v ^ 2) / (Real.sin v * D ^ 3),
    ?_, ?_, ?_, ?_, ?_⟩
  · show HasDerivAt (fun u' => Real.exp (diniRho a b u' v) * (a * Real.sin v / D)) _ u
    exact (hru.exp.mul_const _).congr_deriv (by ring)
  · show HasDerivAt (fun v' => Real.exp (diniRho a b u v') *
      (a * Real.sin v' / Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))) _ v
    have h := hrv.exp.mul (((Real.hasDerivAt_sin v).const_mul a).div hDd hD0.ne')
    simp only [Pi.div_apply] at h
    rw [← hDdef, ← hEe] at h
    refine h.congr_deriv ?_
    field_simp
    linear_combination (-Real.sin v^2*(-D^2 + a^2*Real.sin v^2 + b^2)) * hab + (a*b^2*Real.cos v - b^2*Real.sin v^2 + b^2 + Real.sin v^2) * hD2
  · show HasDerivAt (fun u' => Real.exp (diniRho a b u' v) * (b / D)) _ u
    exact (hru.exp.mul_const _).congr_deriv (by ring)
  · show HasDerivAt (fun v' => Real.exp (diniRho a b u v') *
      (b / Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))) _ v
    have h := hrv.exp.mul ((hasDerivAt_const v b).div hDd hD0.ne')
    simp only [Pi.div_apply] at h
    rw [← hDdef, ← hEe] at h
    refine h.congr_deriv ?_
    field_simp
    linear_combination (-a*b^3*(-D^2 + a^2*Real.sin v^2 + b^2)) * hsc + (-a*b^3*(Real.sin v - 1)*(Real.sin v + 1)) * hD2
  · intro du dv
    show _ / (Ee * (b / D)) ^ 2 = _
    rw [div_eq_iff (by positivity)]
    simp only [vecDot3, diniDu, diniDv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    linear_combination (a*dv*(-D^4*a*Real.cos u^2*dv*Real.sin v^2 - D^4*a*Real.cos v^2*dv - D^4*a*dv*Real.sin u^2*Real.sin v^2 + D^4*a*dv*Real.sin v^2 - D^4*a*dv - 2*D^4*b*du*Real.sin v + 2*D^2*a^2*b*du*Real.sin v^3 + 2*D^2*b^3*du*Real.sin v + a^3*b^2*Real.cos v^2*dv*Real.sin v^2 - a^3*b^2*dv*Real.sin v^4 + a^3*b^2*dv*Real.sin v^2 + a^3*dv*Real.sin v^4 + a*b^4*Real.cos v^2*dv - a*b^4*dv*Real.sin v^2 + a*b^4*dv + a*b^2*dv*Real.sin v^2)) * hsc + (-D^4*Real.cos u^2*du^2*Real.sin v^4 + D^4*Real.cos u^2*dv^2*Real.sin v^4 - D^4*Real.cos u^2*dv^2*Real.sin v^2 - D^4*du^2*Real.sin u^2*Real.sin v^4 + D^4*du^2*Real.sin v^4 + D^4*dv^2*Real.sin u^2*Real.sin v^4 - D^4*dv^2*Real.sin u^2*Real.sin v^2 - D^4*dv^2*Real.sin v^4 + 2*D^4*dv^2*Real.sin v^2 - D^4*dv^2 - D^2*b^2*dv^2*Real.sin v^4 + D^2*b^2*dv^2*Real.sin v^2 + D^2*dv^2*Real.sin v^4 - D^2*dv^2*Real.sin v^2 + a^2*b^2*dv^2*Real.sin v^6 - 2*a^2*b^2*dv^2*Real.sin v^4 + a^2*b^2*dv^2*Real.sin v^2 - a^2*dv^2*Real.sin v^6 + a^2*dv^2*Real.sin v^4 + b^4*dv^2*Real.sin v^4 - 2*b^4*dv^2*Real.sin v^2 + b^4*dv^2 - b^2*dv^2*Real.sin v^4 + b^2*dv^2*Real.sin v^2) * hab + (D^4*Real.sin v^2*(b - 1)*(b + 1)*(du^2*Real.sin v^2 - dv^2*Real.sin v^2 + dv^2)) * hsu + (dv*(Real.sin v - 1)*(Real.sin v + 1)*(2*D^2*a*b*du*Real.sin v - D^2*b^2*dv + D^2*dv + b^4*dv*Real.sin v^2 - b^4*dv - 2*b^2*dv*Real.sin v^2 + b^2*dv + dv*Real.sin v^2)) * hD2

theorem toH2_eq (a b u v : ℝ) : diniToH2 a b u v =
    (Real.exp (diniRho a b u v) * (a * Real.sin v / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)),
     Real.exp (diniRho a b u v) * (b / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2))) := rfl

theorem part3a (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u v : ℝ) (hv0 : 0 < v)
    (hv1 : v < Real.pi / 2) : inHyperbolicWedge a b (diniToH2 a b u v) := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hsc := Real.sin_sq_add_cos_sq v
  have hs1 : Real.sin v < 1 := by nlinarith
  rw [toH2_eq]
  have hD0 : 0 < Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set D := Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)
  have hE := Real.exp_pos (diniRho a b u v)
  set E := Real.exp (diniRho a b u v)
  refine ⟨by positivity, by positivity, ?_⟩
  show b * (E * (a * Real.sin v / D)) < a * (E * (b / D))
  have hk : 0 < E * a * b / D := by positivity
  have e1 : b * (E * (a * Real.sin v / D)) = (E * a * b / D) * Real.sin v := by ring
  have e2 : a * (E * (b / D)) = (E * a * b / D) * 1 := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hs1 hk

theorem toH2_inj (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u₁ v₁ u₂ v₂ : ℝ)
    (h1 : 0 < v₁) (h2 : v₁ < Real.pi / 2) (h3 : 0 < v₂) (h4 : v₂ < Real.pi / 2)
    (h : diniToH2 a b u₁ v₁ = diniToH2 a b u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  rw [toH2_eq, toH2_eq, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  have hD1 : 0 < Real.sqrt (a ^ 2 * Real.sin v₁ ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hD2 : 0 < Real.sqrt (a ^ 2 * Real.sin v₂ ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set D1 := Real.sqrt (a ^ 2 * Real.sin v₁ ^ 2 + b ^ 2)
  set D2 := Real.sqrt (a ^ 2 * Real.sin v₂ ^ 2 + b ^ 2)
  have hE1 := Real.exp_pos (diniRho a b u₁ v₁)
  have hE2 := Real.exp_pos (diniRho a b u₂ v₂)
  set E1 := Real.exp (diniRho a b u₁ v₁) with hE1def
  set E2 := Real.exp (diniRho a b u₂ v₂) with hE2def
  have hk : E1 / D1 = E2 / D2 := by
    have : (E1 / D1) * b = (E2 / D2) * b := by
      calc (E1 / D1) * b = E1 * (b / D1) := by ring
        _ = E2 * (b / D2) := hy
        _ = (E2 / D2) * b := by ring
    exact mul_right_cancel₀ hb.ne' this
  have hss : Real.sin v₁ = Real.sin v₂ := by
    have : (E1 / D1 * a) * Real.sin v₁ = (E1 / D1 * a) * Real.sin v₂ := by
      calc (E1 / D1 * a) * Real.sin v₁ = E1 * (a * Real.sin v₁ / D1) := by ring
        _ = E2 * (a * Real.sin v₂ / D2) := hx
        _ = (E2 / D2 * a) * Real.sin v₂ := by ring
        _ = (E1 / D1 * a) * Real.sin v₂ := by rw [hk]
    exact mul_left_cancel₀ (by positivity) this
  have hv : v₁ = v₂ := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hss
  subst hv
  refine ⟨?_, rfl⟩
  have hEE : E1 = E2 := by
    have := hk
    rw [div_left_inj' hD1.ne'] at this
    exact this
  rw [hE1def, hE2def] at hEE
  have hr := Real.exp_injective hEE
  simp only [diniRho] at hr
  have : b * u₁ = b * u₂ := by linarith
  exact mul_left_cancel₀ hb.ne' this

theorem part3b (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ) (hp : inHyperbolicWedge a b p) :
    ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < Real.pi / 2) ∧ diniToH2 a b uv.1 uv.2 = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hy, hx, hxy⟩ := hp
  simp only at hy hx hxy
  set r := b * x / (a * y) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  set v := Real.arcsin r with hv
  have hsv : Real.sin v = r := Real.sin_arcsin (by linarith) hr1.le
  have hv0 : 0 < v := Real.arcsin_pos.mpr hr0
  have hv1 : v < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hr1
  have hD0 : 0 < Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set D := Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) with hD
  set u := (Real.log (y * D / b) - (a * Real.log (Real.tan (v / 2)) -
    (1 / 2) * Real.log ((1 - a * Real.cos v) / (1 + a * Real.cos v)))) / b with hu
  have hrho : diniRho a b u v = Real.log (y * D / b) := by
    simp only [diniRho, hu]
    field_simp
    ring
  have himg : diniToH2 a b u v = (x, y) := by
    rw [toH2_eq, hrho, Real.exp_log (by positivity), ← hD, hsv, hr]
    ext
    · simp only
      field_simp
    · simp only
      field_simp
  refine ⟨(u, v), ⟨⟨hv0, hv1⟩, himg⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨⟨h1, h2⟩, h3⟩
  simp only at h1 h2 h3
  obtain ⟨e1, e2⟩ := toH2_inj a b ha hb u' v' u v h1 h2 hv0 hv1 (h3.trans himg.symm)
  rw [e1, e2]

end OMA.S_mo_397310

open OMA.S_mo_397310 in
theorem OMA.solution : type_of% @OMA.S_mo_397310.main :=
  ⟨fun a b u v ha hb hv0 hv1 => part1 a b u v ha hb hv0 hv1,
   fun a b u₁ v₁ u₂ v₂ ha hb h1 h2 h3 h4 h => part2 a b u₁ v₁ u₂ v₂ ha hb h1 h2 h3 h4 h,
   fun a b ha hb hab => ⟨fun u v hv0 hv1 => part3a a b ha hb u v hv0 hv1,
     fun p hp => part3b a b ha hb p hp,
     fun u v hv0 hv1 => part3c a b ha hb hab u v hv0 hv1⟩,
   part4⟩
