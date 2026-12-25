import OMAStatements.S_mo_159106
import Mathlib

namespace OMA_H_S
open OMA.S_mo_159106

lemma step (φ : ℝ → ℂ) (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ))
    (hp : Function.Periodic φ 1) (h0 : ∫ t in (0:ℝ)..1, φ t = 0) (B : ℝ)
    (hB : ∀ x, ‖deriv φ x‖ ≤ B) : ∀ x, ‖φ x‖ ≤ B := by
  intro x
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have key : ∀ z ∈ Set.Icc (0:ℝ) 1, ‖φ z‖ ≤ B := by
    intro z hz
    have e : φ z = ∫ t in (0:ℝ)..1, (φ z - φ t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hd.continuous.intervalIntegrable _ _), h0]
      simp
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := B)
      (f := fun t => φ z - φ t) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := φ) (C := B)
          (fun w _ => hd w) (fun w _ => hB w) convex_univ (Set.mem_univ t) (Set.mem_univ z)
        refine le_trans h1 ?_
        have : ‖z - t‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hz.1, hz.2, ht.1, ht.2]
        nlinarith)
    simpa using this
  have : φ x = φ (Int.fract x) := by
    have := hp.sub_int_mul_eq ⌊x⌋ (x := x)
    rw [mul_one] at this
    exact this.symm
  rw [this]
  exact key _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma all (h : ℝ → ℂ) (hs : ContDiff ℝ ⊤ h) (hp : Function.Periodic h 1)
    (h0 : ∫ t in (0:ℝ)..1, h t = 0) (B : ℝ) (N : ℕ)
    (hB : ∀ x, ‖iteratedDeriv N h x‖ ≤ B) : ∀ x, ‖h x‖ ≤ B := by
  have hs' : ∀ n : ℕ, ContDiff ℝ n h := fun n => hs.of_le le_top
  have hdiff : ∀ j : ℕ, Differentiable ℝ (iteratedDeriv j h) := fun j =>
    (hs' (j+1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
  have hper : ∀ j : ℕ, Function.Periodic (iteratedDeriv j h) 1 := by
    intro j x
    have e : (fun z => h (1 + z)) = h := by
      funext z; rw [add_comm]; exact hp z
    have := congrFun (iteratedDeriv_comp_const_add j h 1) x
    rw [e] at this
    rw [add_comm]; exact this.symm
  have hmean : ∀ j : ℕ, ∫ t in (0:ℝ)..1, iteratedDeriv j h t = 0 := by
    intro j
    cases j with
    | zero => simpa using h0
    | succ j =>
      rw [iteratedDeriv_succ]
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff j x)]
      · have := hper j 0
        rw [zero_add] at this
        rw [this, sub_self]
      · rw [← iteratedDeriv_succ]
        exact (hdiff (j+1)).continuous.intervalIntegrable _ _
  induction N with
  | zero => simpa using hB
  | succ n ih =>
    apply ih
    apply step _ (hdiff n) _ (hper n) (hmean n)
    · rw [← iteratedDeriv_succ]; exact hB
    · rw [← iteratedDeriv_succ]; exact (hdiff (n+1)).continuous

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_159106.main := by
  open OMA.S_mo_159106 in
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    set a := g 0 0 with ha
    set b := g 0 1 with hb
    set c := g 1 0 with hc
    set d := g 1 1 with hd
    have hdet : a * d - b * c ≠ 0 := by rwa [Matrix.det_fin_two] at hg
    have hq : 0 < c^2 + d^2 := by
      rcases eq_or_ne c 0 with h | h
      · rcases eq_or_ne d 0 with h' | h'
        · exact absurd (by rw [h, h']; ring) hdet
        · positivity
      · positivity
    set r := Real.sqrt (c^2+d^2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hq
    have hr2 : r^2 = c^2+d^2 := Real.sq_sqrt hq.le
    set α := (a*d - b*c)/r with hα
    have hα0 : α ≠ 0 := div_ne_zero hdet hr0.ne'
    set t := (a*c+b*d)/r/r with ht
    obtain ⟨ε, m, x, hε, hx0, hx1, hxt⟩ : ∃ (ε m : ℤ) (x : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 ≤ x ∧ x ≤ 1 ∧
        (ε:ℝ) * |α| = α ∧ (ε:ℝ) * x + m = t := by
      rcases lt_or_gt_of_ne hα0 with h | h
      · refine ⟨-1, ⌈t⌉, ⌈t⌉ - t, Or.inr rfl, ?_, ?_, ?_, ?_⟩
        · linarith [Int.le_ceil t]
        · linarith [Int.ceil_lt_add_one t]
        · rw [abs_of_neg h]; push_cast; ring
        · push_cast; ring
      · refine ⟨1, ⌊t⌋, Int.fract t, Or.inl rfl, Int.fract_nonneg _, (Int.fract_lt_one _).le, ?_, ?_⟩
        · rw [abs_of_pos h]; simp
        · push_cast; rw [one_mul]; exact Int.fract_add_floor t
    obtain ⟨hxa, hxt⟩ := hxt
    refine ⟨!![(ε:ℝ), (m:ℝ); 0, 1], unip x * diagPos |α| r * !![d/r, -c/r; c/r, d/r],
      ⟨ε, m, hε, rfl⟩, ⟨x, |α|, r, _, hx0, hx1, abs_pos.2 hα0, hr0, ?_, rfl⟩, ?_⟩
    · unfold IsOrthogonal
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> field_simp <;> (try rw [hr2]) <;> ring
    · have e : !![(ε:ℝ), (m:ℝ); 0, 1] * (unip x * diagPos |α| r) = !![α, t * r; 0, r] := by
        unfold unip diagPos
        rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
        congr 1
        rw [← hxt]
        conv_rhs => rw [← hxa]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [← Matrix.mul_assoc, e, Matrix.mul_fin_two, Matrix.eta_fin_two g, ← ha, ← hb, ← hc, ← hd]
      have e1 : α * (d/r) + t * r * (c/r) = a := by
        rw [hα, ht]; field_simp; rw [hr2]; ring
      have e2 : α * (-c/r) + t * r * (d/r) = b := by
        rw [hα, ht]; field_simp; rw [hr2]; ring
      have e3 : (0:ℝ) * (d/r) + r * (c/r) = c := by field_simp; ring
      have e4 : (0:ℝ) * (-c/r) + r * (d/r) = d := by field_simp; ring
      rw [e1, e2, e3, e4]
  · let s : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun g =>
      (g 0 0 * g 1 0 + g 0 1 * g 1 1) / (g 1 0 ^2 + g 1 1 ^2)
    refine ⟨fun g => ((Real.cos (s g * (2 * Real.pi)) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
    · rintro p g ⟨ε, m, hε, rfl⟩
      have h10 : (!![(ε:ℝ), (m:ℝ); 0, 1] * g) 1 0 = g 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (!![(ε:ℝ), (m:ℝ); 0, 1] * g) 1 1 = g 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h00 : (!![(ε:ℝ), (m:ℝ); 0, 1] * g) 0 0 = ε * g 0 0 + m * g 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (!![(ε:ℝ), (m:ℝ); 0, 1] * g) 0 1 = ε * g 0 1 + m * g 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hz : g 1 0 ^2 + g 1 1 ^2 = 0
      · simp only [s, h10, h11, hz, div_zero]
      have e : s (!![(ε:ℝ), (m:ℝ); 0, 1] * g) = ε * s g + m := by
        simp only [s, h00, h01, h10, h11]
        field_simp
        ring
      simp only [e]
      congr 1
      rcases hε with rfl | rfl
      · push_cast
        rw [one_mul, add_mul, Real.cos_add_int_mul_two_pi]
      · push_cast
        rw [add_mul, Real.cos_add_int_mul_two_pi, neg_one_mul, neg_mul, Real.cos_neg]
    · intro g k hk
      have hk' : k * k.transpose = 1 := hk
      have key : (g * k) * (g*k).transpose = g * g.transpose := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hk', Matrix.one_mul]
      have ent : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
          (M * M.transpose) i j = M i 0 * M j 0 + M i 1 * M j 1 := by
        intro M i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rfl
      have h1 := congrFun (congrFun key 0) 1
      have h2 := congrFun (congrFun key 1) 1
      rw [ent, ent] at h1 h2
      have e : s (g*k) = s g := by
        simp only [s, pow_two]
        rw [h1, h2]
      simp only [e]
    · intro g hg
      have hg' : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by rwa [Matrix.det_fin_two] at hg
      have hz : g 1 0 ^2 + g 1 1 ^2 ≠ 0 := by
        intro h
        have h1 : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
        have h2 : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
        apply hg'; rw [h1, h2]; ring
      have e : ∀ t, s (unip t * g) = s g + t := by
        intro t
        have h10 : (unip t * g) 1 0 = g 1 0 := by simp [unip, Matrix.mul_apply, Fin.sum_univ_two]
        have h11 : (unip t * g) 1 1 = g 1 1 := by simp [unip, Matrix.mul_apply, Fin.sum_univ_two]
        have h00 : (unip t * g) 0 0 = g 0 0 + t * g 1 0 := by simp [unip, Matrix.mul_apply, Fin.sum_univ_two]
        have h01 : (unip t * g) 0 1 = g 0 1 + t * g 1 1 := by simp [unip, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [s, h00, h01, h10, h11]
        field_simp
        ring
      simp only [e]
      rw [intervalIntegral.integral_ofReal]
      have : ∫ t in (0:ℝ)..1, Real.cos ((s g + t) * (2 * Real.pi)) = 0 := by
        have h2π : (2 * Real.pi) ≠ 0 := by positivity
        rw [intervalIntegral.integral_comp_add_left (fun u => Real.cos (u * (2 * Real.pi))),
          intervalIntegral.integral_comp_mul_right (fun u => Real.cos u) h2π, integral_cos]
        rw [add_zero, add_mul, one_mul, Real.sin_add_two_pi, sub_self, smul_zero]
      rw [this, Complex.ofReal_zero]
    · intro y _
      have : s (diagPos y 1) = 0 := by simp [s, diagPos]
      simp [this]
  · intro f hinv hcusp hsm ⟨M0, hM⟩ r
    obtain ⟨C, hC, hb⟩ := hM (M0 + r)
    refine ⟨C, hC, ?_⟩
    intro x y1 y2 k _ _ hy1 hy2 hle hk
    set y := y1/y2 with hy
    have hy0 : 0 < y := div_pos hy1 hy2
    set g := diagPos y1 y2 * k with hg
    have hdet : g.det ≠ 0 := by
      have hk' := congrArg Matrix.det (show k * k.transpose = 1 from hk)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hk'
      have hk0 : k.det ≠ 0 := by
        intro h; rw [h] at hk'; simp at hk'
      rw [hg, Matrix.det_mul]
      refine mul_ne_zero ?_ hk0
      rw [diagPos, Matrix.det_fin_two_of]
      simp [hy1.ne', hy2.ne']
    set h := fun t : ℝ => f (unip t * g) with hh
    have hsmooth : ContDiff ℝ ⊤ h := hsm g hdet
    have uadd : ∀ s t : ℝ, unip s * unip t = unip (s+t) := by
      intro s t
      unfold unip
      rw [Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    have hper : Function.Periodic h 1 := by
      intro t
      have := hinv (unip 1) (unip t * g) ⟨1, 1, Or.inl rfl, by simp [unip]⟩
      rw [← Matrix.mul_assoc, uadd, add_comm] at this
      exact this
    have comm : ∀ t : ℝ, diagPos y1 y2 * unip t = unip (y*t) * diagPos y1 y2 := by
      intro t
      unfold unip diagPos
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have : y * t * y2 = y1 * t := by rw [hy]; field_simp
      ext i j
      fin_cases i <;> fin_cases j <;> simp [this]
    have hF : (fun t : ℝ => f (unip x * diagPos y1 y2 * unip t * k)) = fun t => h (x + y * t) := by
      funext t
      simp only [hh, hg]
      rw [Matrix.mul_assoc (unip x), comm, ← Matrix.mul_assoc (unip x), uadd, Matrix.mul_assoc]
    have hB : ∀ z, ‖iteratedDeriv (M0+r) h z‖ ≤ C * y ^ (-(r:ℤ)) := by
      intro z
      have hb' := hb z y1 y2 k hy1 hy2 hle hk
      have hF' : (fun t : ℝ => f (unip z * diagPos y1 y2 * unip t * k)) = fun t => h (z + y * t) := by
        funext t
        simp only [hh, hg]
        rw [Matrix.mul_assoc (unip z), comm, ← Matrix.mul_assoc (unip z), uadd, Matrix.mul_assoc]
      rw [hF'] at hb'
      have hs2 : ∀ n : WithTop ℕ∞, ContDiff ℝ n (fun s => h (z + s)) := fun n =>
        (hsmooth.of_le le_top).comp (contDiff_const.add contDiff_id)
      have e1 := congrFun (iteratedDeriv_comp_const_smul (n := M0+r) (hs2 _) y) 0
      rw [e1, iteratedDeriv_comp_const_add] at hb'
      simp only [mul_zero, add_zero] at hb'
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hy] at hb'
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [pow_add] at hb'
      have hp : 0 < y^M0 := by positivity
      refine le_of_mul_le_mul_left ?_ hp
      calc y^M0 * (‖iteratedDeriv (M0+r) h z‖ * y^r) = y^M0 * y^r * ‖iteratedDeriv (M0+r) h z‖ := by ring
        _ ≤ C * y^M0 := hb'
        _ = y^M0 * C := by ring
    have := OMA_H_S.all h hsmooth hper (hcusp g hdet) _ _ hB x
    simpa only [hh, hg, Matrix.mul_assoc] using this
