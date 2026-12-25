import OMAStatements.S_mo_459333
import Mathlib

namespace OMA_H_S
open Complex Matrix OMA.S_mo_459333

lemma ode (c : ℂ) (f : ℝ → ℂ) (hf : ∀ φ, HasDerivAt f (c * f φ) φ) (t : ℝ) :
    f t = exp (c * t) * f 0 := by
  have hg : ∀ φ : ℝ, HasDerivAt (fun x : ℝ => exp (-(c * x)) * f x) 0 φ := by
    intro φ
    have h1 : HasDerivAt (fun x : ℝ => -(c * x)) (-c) φ := by
      have h0 : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 φ := (hasDerivAt_id φ).ofReal_comp
      exact (h0.const_mul (-c)).congr_deriv (by ring) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by ring)
    have := h1.cexp.mul (hf φ)
    exact this.congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) t 0
  simp at this
  rw [← this, ← mul_assoc, ← Complex.exp_add]
  simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_459333.main := by
  intro k hk
  open OMA.S_mo_459333 Complex Matrix in
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have hk3 : (3:ℝ) ≤ (k:ℝ) + 2 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- q
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = Complex.exp (Complex.I * Real.pi / (2 * ((k:ℂ)+2))) := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by rw [hq]; exact Complex.exp_ne_zero _
  have hkc : ((k:ℂ)+2) ≠ 0 := by exact_mod_cast hk2.ne'
  have hqpow : ∀ n : ℕ, q ^ n = Complex.exp (((n * Real.pi / (2 * ((k:ℝ)+2)) : ℝ) : ℂ) * Complex.I) := by
    intro n
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hl1 : OMA.S_mo_459333.lam k 1 = q := by
    unfold OMA.S_mo_459333.lam OMA.S_mo_459333.sgn OMA.S_mo_459333.expo OMA.S_mo_459333.h
    rw [hq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, Fin.val_one]
    congr 1
    push_cast
    field_simp
    ring
  have hl0 : OMA.S_mo_459333.lam k 0 = -(q⁻¹)^3 := by
    unfold OMA.S_mo_459333.lam OMA.S_mo_459333.sgn OMA.S_mo_459333.expo OMA.S_mo_459333.h
    rw [hq, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    simp only [Matrix.cons_val_zero, neg_mul, one_mul, Fin.val_zero]
    congr 2
    push_cast
    field_simp
    ring
  have hth : OMA.S_mo_459333.theta k = q^3 := by
    unfold OMA.S_mo_459333.theta OMA.S_mo_459333.h
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  -- sines
  have hsin : ∀ n : ℕ, 0 < n → (n:ℝ) < k+2 → 0 < Real.sin (n * Real.pi / (k+2)) := by
    intro n hn hnk
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0:ℝ) < n := by exact_mod_cast hn
      have := Real.pi_pos
      positivity
    · rw [div_lt_iff₀ hk2]
      have := Real.pi_pos
      nlinarith
  have hs1 : 0 < Real.sin (Real.pi / (k+2)) := by
    have := hsin 1 one_pos (by push_cast; linarith)
    simpa using this
  have hd1 : OMA.S_mo_459333.qd k 1 = 1 := by
    unfold OMA.S_mo_459333.qd
    rw [Nat.cast_one, one_mul, div_self hs1.ne', Complex.ofReal_one]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos (Real.pi / (k+2)) := ⟨_, rfl⟩
  have hd2r : OMA.S_mo_459333.qd k 2 = ((2*c : ℝ) : ℂ) := by
    unfold OMA.S_mo_459333.qd
    congr 1
    rw [hc, div_eq_iff hs1.ne', Nat.cast_two, mul_div_assoc, Real.sin_two_mul]
    ring
  have hc0 : 0 < c := by
    rw [hc]
    apply Real.cos_pos_of_mem_Ioo
    have hp := Real.pi_pos
    have h1 : Real.pi / (k+2) < Real.pi/2 := by
      apply div_lt_div_of_pos_left hp two_pos (by linarith)
    have h2 : 0 < Real.pi / (k+2) := by positivity
    constructor <;> linarith
  have hqq : q^2 + (q⁻¹)^2 = ((2*c:ℝ):ℂ) := by
    have h2 : q^2 = Complex.exp (((Real.pi / (k+2) : ℝ) : ℂ) * Complex.I) := by
      rw [hqpow]; congr 2; push_cast; field_simp
    rw [inv_pow, h2, ← Complex.exp_neg, hc]
    push_cast
    rw [Complex.cos]
    ring_nf
  have hd2 : OMA.S_mo_459333.qd k 2 = q^2 + (q⁻¹)^2 := by rw [hd2r, hqq]
  have hD : q^2 + (q⁻¹)^2 ≠ 0 := by
    rw [hqq]; exact_mod_cast (by positivity : (2*c) ≠ 0)
  have hD' : q^4 + 1 ≠ 0 := by
    intro h
    apply hD
    field_simp
    linear_combination h
  have hd3 : OMA.S_mo_459333.qd k 3 = (q^2 + (q⁻¹)^2)^2 - 1 := by
    rw [hqq]
    unfold OMA.S_mo_459333.qd
    have : Real.sin ((3:ℕ) * Real.pi / (k+2)) / Real.sin (Real.pi / (k+2)) = (2*c)^2 - 1 := by
      rw [div_eq_iff hs1.ne', hc, Nat.cast_ofNat, mul_div_assoc, Real.sin_three_mul]
      have := Real.sin_sq_add_cos_sq (Real.pi / (k+2))
      linear_combination (-4 * Real.sin (Real.pi / (k+2))) * this
    rw [this]; push_cast; ring
  have hd4 : OMA.S_mo_459333.qd k 4 = (q^2 + (q⁻¹)^2)^3 - 2 * (q^2 + (q⁻¹)^2) := by
    rw [hqq]
    unfold OMA.S_mo_459333.qd
    have : Real.sin ((4:ℕ) * Real.pi / (k+2)) / Real.sin (Real.pi / (k+2)) = (2*c)^3 - 2*(2*c) := by
      rw [div_eq_iff hs1.ne', hc, Nat.cast_ofNat, mul_div_assoc,
        show (4:ℝ) * (Real.pi / (k+2)) = 2 * (2 * (Real.pi / (k+2))) by ring,
        Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
      ring
    rw [this]; push_cast; ring
  have hfus : OMA.S_mo_459333.fus k * OMA.S_mo_459333.fus k = 1 := by
    unfold OMA.S_mo_459333.fus
    rw [hd2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hH : ∀ b, OMA.S_mo_459333.halfMon k b =
      if b then !![-(q⁻¹)^3, 0; 0, q] else !![-q^3, 0; 0, q⁻¹] := by
    intro b
    unfold OMA.S_mo_459333.halfMon
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hl0, hl1, inv_pow]
  have hinv : ∀ i b, OMA.S_mo_459333.B k (i, b) * OMA.S_mo_459333.B k (i, !b) = 1 := by
    intro i b
    have h1 : OMA.S_mo_459333.halfMon k b * OMA.S_mo_459333.halfMon k (!b) = 1 := by
      rw [hH, hH]
      cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hq0]
    unfold OMA.S_mo_459333.B
    split_ifs
    · exact h1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (OMA.S_mo_459333.fus k) (OMA.S_mo_459333.fus k), hfus, Matrix.one_mul,
        ← Matrix.mul_assoc (OMA.S_mo_459333.halfMon k b), h1, Matrix.one_mul, hfus]
  have hbraid : OMA.S_mo_459333.B k (0, true) * OMA.S_mo_459333.B k (1, true) * OMA.S_mo_459333.B k (0, true)
      = OMA.S_mo_459333.B k (1, true) * OMA.S_mo_459333.B k (0, true) * OMA.S_mo_459333.B k (1, true) := by
    simp only [OMA.S_mo_459333.B, hH, OMA.S_mo_459333.fus, hd2, if_true, one_ne_zero, if_false]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hsk : ∀ i, q • OMA.S_mo_459333.B k (i, true) - q⁻¹ • OMA.S_mo_459333.B k (i, false) =
      (q^2 - q⁻¹^2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i
    have h1 : q • OMA.S_mo_459333.halfMon k true - q⁻¹ • OMA.S_mo_459333.halfMon k false =
        (q^2 - q⁻¹^2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hH, hH]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    unfold OMA.S_mo_459333.B
    split_ifs
    · exact h1
    · dsimp only
      have e : ∀ (a : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ), a • (OMA.S_mo_459333.fus k * X * OMA.S_mo_459333.fus k)
          = OMA.S_mo_459333.fus k * (a • X) * OMA.S_mo_459333.fus k := by
        intro a X; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e, e, ← Matrix.sub_mul, ← Matrix.mul_sub, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hfus]
  have wapp : ∀ u v : List Bool, OMA.S_mo_459333.writhe (u ++ v) =
      OMA.S_mo_459333.writhe u + OMA.S_mo_459333.writhe v := by
    intro u v; simp [OMA.S_mo_459333.writhe]
  have mapp : ∀ u v, OMA.S_mo_459333.mon k (u ++ v) =
      OMA.S_mo_459333.mon k u * OMA.S_mo_459333.mon k v := by
    intro u v; simp [OMA.S_mo_459333.mon]
  have msing : ∀ a, OMA.S_mo_459333.mon k [a] = OMA.S_mo_459333.B k a := by
    intro a; simp [OMA.S_mo_459333.mon]
  have mcons : ∀ a l, OMA.S_mo_459333.mon k (a :: l) = OMA.S_mo_459333.B k a * OMA.S_mo_459333.mon k l := by
    intro a l; simp [OMA.S_mo_459333.mon]
  have mnil : OMA.S_mo_459333.mon k [] = 1 := by simp [OMA.S_mo_459333.mon]
  have hth0 : OMA.S_mo_459333.theta k ≠ 0 := by rw [hth]; exact pow_ne_zero _ hq0
  refine ⟨?_, ⟨hfus, hbraid, hinv, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j f hf
    have h1 := OMA_H_S.ode _ f hf Real.pi
    have h2 := OMA_H_S.ode _ f hf (-Real.pi)
    unfold OMA.S_mo_459333.lam
    have hs : OMA.S_mo_459333.sgn j ≠ 0 ∧ (OMA.S_mo_459333.sgn j)⁻¹ = OMA.S_mo_459333.sgn j := by
      fin_cases j <;> simp [OMA.S_mo_459333.sgn]
    constructor
    · rw [h1]
      ring_nf
    · rw [h2, mul_inv, hs.2, ← Complex.exp_neg]
      push_cast
      ring_nf
  · intro i
    rw [hl1]; exact hsk i
  · intro u v
    unfold OMA.S_mo_459333.link3
    rw [mapp, mapp, Matrix.trace_mul_comm, List.map_append, List.map_append, wapp, wapp, add_comm]
  · intro u v i b
    have hw : OMA.S_mo_459333.writhe ((u ++ [(i, b), (i, !b)] ++ v).map Prod.snd) =
        OMA.S_mo_459333.writhe ((u ++ v).map Prod.snd) := by
      cases b <;> simp [OMA.S_mo_459333.writhe]
    have hm : OMA.S_mo_459333.mon k (u ++ [(i, b), (i, !b)] ++ v) = OMA.S_mo_459333.mon k (u ++ v) := by
      simp only [mapp, mcons, mnil, Matrix.mul_one, hinv]
    unfold OMA.S_mo_459333.link3
    rw [hw, hm]
  · intro u v
    have hw : OMA.S_mo_459333.writhe ((u ++ [(0, true), (1, true), (0, true)] ++ v).map Prod.snd) =
        OMA.S_mo_459333.writhe ((u ++ [(1, true), (0, true), (1, true)] ++ v).map Prod.snd) := by
      simp [OMA.S_mo_459333.writhe]
    have hm : OMA.S_mo_459333.mon k (u ++ [(0, true), (1, true), (0, true)] ++ v)
        = OMA.S_mo_459333.mon k (u ++ [(1, true), (0, true), (1, true)] ++ v) := by
      have := congrArg (fun M => OMA.S_mo_459333.mon k u * M * OMA.S_mo_459333.mon k v) hbraid
      simpa only [mapp, mcons, mnil, Matrix.mul_one, Matrix.mul_assoc] using this
    unfold OMA.S_mo_459333.link3
    rw [hw, hm]
  · intro w b
    have hm : ∀ w : List Bool, OMA.S_mo_459333.mon k (w.map (fun c => (0, c))) =
        Matrix.diagonal (fun j => OMA.S_mo_459333.lam k j ^ OMA.S_mo_459333.writhe w) := by
      intro w
      have hl : ∀ j, OMA.S_mo_459333.lam k j ≠ 0 := by
        intro j; fin_cases j
        · show OMA.S_mo_459333.lam k 0 ≠ 0
          rw [hl0]; simp [hq0]
        · show OMA.S_mo_459333.lam k 1 ≠ 0
          rw [hl1]; exact hq0
      induction w with
      | nil => simp [mnil, OMA.S_mo_459333.writhe]
      | cons a t ih =>
        rw [List.map_cons, mcons, ih]
        have : OMA.S_mo_459333.writhe (a :: t) = (if a then 1 else -1) + OMA.S_mo_459333.writhe t := by
          simp [OMA.S_mo_459333.writhe]
        rw [this]
        simp only [OMA.S_mo_459333.B, if_true, OMA.S_mo_459333.halfMon, Matrix.diagonal_mul_diagonal]
        congr 1
        funext j
        rw [zpow_add₀ (hl j)]
        cases a <;> simp
    have hw : OMA.S_mo_459333.writhe ((w.map (fun c => ((0:Fin 2), c)) ++ [(1, b)]).map Prod.snd) =
        OMA.S_mo_459333.writhe w + (if b then 1 else -1) := by
      simp [OMA.S_mo_459333.writhe, Function.comp_def]
    unfold OMA.S_mo_459333.link3 OMA.S_mo_459333.link2
    rw [hw, mapp, hm, msing, hd1, hd2, hd3, hd4, hth, hl0, hl1]
    simp only [OMA.S_mo_459333.B, one_ne_zero, if_false, hH, OMA.S_mo_459333.fus, hd2]
    have hm3 : (-(q⁻¹)^3) ≠ 0 := by simp [hq0]
    cases b
    · simp only [Bool.false_eq_true, if_false, neg_add, zpow_add₀ hq0, zpow_add₀ hm3, zpow_add₀ (pow_ne_zero 3 hq0),
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hl0, hl1]
      simp
      generalize (-(q ^ 3)⁻¹) ^ OMA.S_mo_459333.writhe w = X
      generalize q ^ OMA.S_mo_459333.writhe w = Y
      generalize (q ^ 3) ^ (-OMA.S_mo_459333.writhe w) = Z
      field_simp
      ring
    · simp only [if_true, neg_add, zpow_add₀ hq0, zpow_add₀ hm3, zpow_add₀ (pow_ne_zero 3 hq0),
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hl0, hl1]
      simp
      generalize (-(q ^ 3)⁻¹) ^ OMA.S_mo_459333.writhe w = X
      generalize q ^ OMA.S_mo_459333.writhe w = Y
      generalize (q ^ 3) ^ (-OMA.S_mo_459333.writhe w) = Z
      field_simp
      ring
  · intro u v i
    have key : ∀ b, OMA.S_mo_459333.link3 k (u ++ [(i, b)] ++ v) =
        (q^3) ^ (-(OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd)
          + (if b then 1 else -1))) *
        (OMA.S_mo_459333.qd k 4 * q ^ (OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd)
          + (if b then 1 else -1)) + OMA.S_mo_459333.qd k 2 *
          (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u * OMA.S_mo_459333.B k (i,b)).trace) := by
      intro b
      have hw : OMA.S_mo_459333.writhe ((u ++ [(i, b)] ++ v).map Prod.snd) =
          OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd) + (if b then 1 else -1) := by
        simp [OMA.S_mo_459333.writhe]; ring
      unfold OMA.S_mo_459333.link3
      rw [hw, hth, hl1, mapp, mapp, msing, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have k0 : OMA.S_mo_459333.link3 k (u ++ v) =
        (q^3) ^ (-(OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd))) *
        (OMA.S_mo_459333.qd k 4 * q ^ (OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd))
          + OMA.S_mo_459333.qd k 2 * (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u).trace) := by
      unfold OMA.S_mo_459333.link3
      rw [List.map_append, wapp, hth, hl1, mapp, Matrix.trace_mul_comm]
    rw [key, key, k0, hl1]
    have ht := congrArg (fun M => (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u * M).trace) (hsk i)
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul] at ht
    generalize (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u * OMA.S_mo_459333.B k (i,true)).trace = T at *
    generalize (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u * OMA.S_mo_459333.B k (i,false)).trace = F at *
    generalize (OMA.S_mo_459333.mon k v * OMA.S_mo_459333.mon k u).trace = M at *
    generalize OMA.S_mo_459333.writhe (u.map Prod.snd) + OMA.S_mo_459333.writhe (v.map Prod.snd) = n
    simp only [if_true, Bool.false_eq_true, if_false, neg_add, neg_neg, zpow_add₀ hq0, zpow_add₀ (pow_ne_zero 3 hq0), _root_.zpow_neg_one, zpow_one]
    generalize OMA.S_mo_459333.qd k 4 = d4
    generalize OMA.S_mo_459333.qd k 2 = d2
    generalize q ^ n = Y
    generalize (q^3) ^ (-n) = Z
    have e : Z * q * d2 * T - Z * q⁻¹ * d2 * F = Z * d2 * ((q^2 - q⁻¹^2) * M) := by
      rw [← ht]; ring
    have e1 : q^4 * (q^3)⁻¹ = q := by field_simp
    have e2 : q⁻¹^4 * q^3 = q⁻¹ := by field_simp
    linear_combination e + (Z * (d4 * Y * q + d2 * T)) * e1 - (Z * (d4 * Y * q⁻¹ + d2 * F)) * e2
  · intro b
    unfold OMA.S_mo_459333.link2
    rw [hd1, hd2, hd3, hth, hl0, hl1]
    cases b <;> simp [OMA.S_mo_459333.writhe] <;> field_simp <;> ring
  · unfold OMA.S_mo_459333.link2
    rw [hd1, hd2, hd3]
    simp [OMA.S_mo_459333.writhe]
    try ring
  · unfold OMA.S_mo_459333.link3
    rw [hd2, hd4, mnil]
    simp [OMA.S_mo_459333.writhe, Matrix.trace_one]
    ring
  · have hA : OMA.S_mo_459333.link2 k [true, true, true] - OMA.S_mo_459333.link2 k [false, false, false]
        = ((q^12-1) * (q^16-1) * (q^8-1)) * (q^18)⁻¹ := by
      have w1 : OMA.S_mo_459333.writhe [true, true, true] = 3 := by rfl
      have w2 : OMA.S_mo_459333.writhe [false, false, false] = -3 := by rfl
      unfold OMA.S_mo_459333.link2
      rw [w1, w2, hd1, hd3, hth, hl0, hl1, neg_neg]
      simp only [_root_.zpow_neg, show (3:ℤ) = ((3:ℕ):ℤ) from rfl, zpow_natCast]
      field_simp
      ring
    have hroot : ∀ n : ℕ, q^(4*n) = 1 ↔ (k+2) ∣ n := by
      intro n
      have hprim := Complex.isPrimitiveRoot_exp (k+2) (by omega)
      have : q^4 = Complex.exp (2 * Real.pi * Complex.I / ((k+2 : ℕ) : ℂ)) := by
        rw [hq, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        field_simp
        ring
      rw [pow_mul, this]
      exact hprim.pow_eq_one_iff_dvd n
    rw [← sub_eq_zero, hA, mul_eq_zero, or_iff_left (inv_ne_zero (pow_ne_zero 18 hq0)), mul_eq_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero, sub_eq_zero, show q^12 = q^(4*3) from rfl, show q^16 = q^(4*4) from rfl,
      show q^8 = q^(4*2) from rfl, hroot, hroot, hroot]
    constructor
    · rintro ((h | h) | h) <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
    · intro h
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl (Or.inl (by norm_num))
      · exact Or.inl (Or.inr (by norm_num))
