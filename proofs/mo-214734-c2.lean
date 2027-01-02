import OMAStatements.S_mo_214734_c2
import Mathlib

namespace OMA.P_mo_214734_c2

open OMA.S_mo_214734_c2

noncomputable def Q (x : Fin 3 → ℝ) : ℝ := ∑ j, x j ^ 2

lemma Q_nonneg (x : Fin 3 → ℝ) : 0 ≤ Q x :=
  Finset.sum_nonneg (fun j _ => sq_nonneg (x j))

lemma Q_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < Q x := by
  rcases (Q_nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 h.symm
    funext j
    have := h2 j (Finset.mem_univ j)
    simpa using this

lemma len_eq (x : Fin 3 → ℝ) : len x = Real.sqrt (Q x) := rfl

lemma len_sq (x : Fin 3 → ℝ) : len x ^ 2 = Q x := Real.sq_sqrt (Q_nonneg x)

lemma len_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < len x := Real.sqrt_pos.2 (Q_pos hx)

lemma Q_contin : Continuous Q :=
  continuous_finsetSum _ (fun j _ => (continuous_apply j).pow 2)

lemma hasDerivAt_Q (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => Q (Function.update x i s)) (2 * x i) (x i) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun s : ℝ => Function.update x i s j ^ 2)
        (if j = i then 2 * x i else 0) (x i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, if_true]
      have := hasDerivAt_pow 2 (x j)
      simpa using this
    · simp only [Function.update_of_ne hj, hj, if_false]
      exact hasDerivAt_const _ _
  have := HasDerivAt.fun_sum h
  simpa [Q, Finset.sum_ite_eq'] using this

lemma hasDerivAt_sqrtQ (x : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) (h : 0 < Q x + c) :
    HasDerivAt (fun s : ℝ => Real.sqrt (Q (Function.update x i s) + c))
      (x i / Real.sqrt (Q x + c)) (x i) := by
  have h1 := ((hasDerivAt_Q x i).add_const c).sqrt (by
    simp only [Function.update_eq_self]; exact h.ne')
  simp only [Function.update_eq_self] at h1
  convert h1 using 1
  have : 0 < Real.sqrt (Q x + c) := Real.sqrt_pos.2 h
  field_simp

lemma pd_of (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (d : ℝ)
    (h : HasDerivAt (fun s : ℝ => f (Function.update x i s)) d (x i)) : pd f x i = d :=
  h.deriv

lemma meanCurv_of (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hx : x ≠ 0) (U : Set (Fin 3 → ℝ))
    (hU : IsOpen U) (hxU : x ∈ U)
    (hf : ∀ y ∈ U, ∀ i, pd f y i / gradNorm f y = y i / len y) :
    meanCurv f x = 2 / len x := by
  have hQ := Q_pos hx
  have hL := len_pos hx
  have key : ∀ i, pd (fun y => pd f y i / gradNorm f y) x i =
      (1 * len x - x i * (x i / len x)) / len x ^ 2 := by
    intro i
    have hcont : Continuous (fun s : ℝ => Function.update x i s) :=
      continuous_const.update i continuous_id
    have hmem : ∀ᶠ s in nhds (x i), Function.update x i s ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by rw [Function.update_eq_self]; exact hU.mem_nhds hxU)
    have hev : (fun s : ℝ => (fun y => pd f y i / gradNorm f y) (Function.update x i s)) =ᶠ[nhds (x i)]
        (fun s : ℝ => s / Real.sqrt (Q (Function.update x i s) + 0)) := by
      filter_upwards [hmem] with s hs
      show pd f (Function.update x i s) i / gradNorm f (Function.update x i s) = _
      rw [hf _ hs i, Function.update_self, add_zero]
      rfl
    have hd := (hasDerivAt_id' (x i)).fun_div (hasDerivAt_sqrtQ x i 0 (by simpa using hQ))
      (by simpa using (Real.sqrt_pos.2 hQ).ne')
    show deriv (fun s : ℝ => (fun y => pd f y i / gradNorm f y) (Function.update x i s)) (x i) = _
    rw [hev.deriv_eq, hd.deriv]
    simp only [add_zero, Function.update_eq_self, ← len_eq]
  unfold meanCurv
  simp only [key]
  have hs : len x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [len_sq]; simp [Q, Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  field_simp
  linear_combination hs

theorem mainProof :
    ∀ κ r₀ : ℝ, 0 < r₀ →
      (∀ x : Fin 3 → ℝ, F κ r₀ x 0 = len x - r₀ ∧ G κ r₀ x 0 = len x - r₀) ∧
      (∀ (t : ℝ) (x : Fin 3 → ℝ), 0 < r₀ ^ 2 + 4 * κ * t → x ≠ 0 →
        deriv (fun τ => F κ r₀ x τ) t + V κ r₀ x t * gradNorm (fun y => F κ r₀ y t) x = 0 ∧
        (∑ i, pd (fun y => F κ r₀ y t) x i * pd (fun y => V κ r₀ y t) x i) = 0 ∧
        (F κ r₀ x t = 0 → V κ r₀ x t = κ * meanCurv (fun y => F κ r₀ y t) x) ∧
        gradNorm (fun y => F κ r₀ y t) x = 1 ∧
        (F κ r₀ x t = 0 ↔ G κ r₀ x t = 0)) ∧
      (∀ (t : ℝ) (x : Fin 3 → ℝ), 4 * κ * t < len x ^ 2 → x ≠ 0 →
        deriv (fun τ => G κ r₀ x τ) t +
            κ * meanCurv (fun y => G κ r₀ y t) x * gradNorm (fun y => G κ r₀ y t) x = 0 ∧
        gradNorm (fun y => G κ r₀ y t) x = len x / Real.sqrt (len x ^ 2 - 4 * κ * t) ∧
        (κ * t ≠ 0 → gradNorm (fun y => G κ r₀ y t) x ≠ 1)) := by
  intro κ r₀ hr₀
  have hlen0 : ∀ y : Fin 3 → ℝ, 0 ≤ len y := fun y => Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · simp [F, Real.sqrt_sq hr₀.le]
    · simp [G, Real.sqrt_sq (hlen0 x)]
  · intro t x ht hx
    have hRpos : 0 < Real.sqrt (r₀ ^ 2 + 4 * κ * t) := Real.sqrt_pos.2 ht
    have hpdF : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∀ i,
        pd (fun z => F κ r₀ z t) y i = y i / len y := by
      intro y hy i
      apply pd_of
      have h1 := (hasDerivAt_sqrtQ y i 0 (by simpa using Q_pos hy)).sub_const
        (Real.sqrt (r₀ ^ 2 + 4 * κ * t))
      simp only [add_zero] at h1
      exact h1
    have hgF : ∀ y : Fin 3 → ℝ, y ≠ 0 → gradNorm (fun z => F κ r₀ z t) y = 1 := by
      intro y hy
      unfold gradNorm
      simp only [hpdF y hy]
      have : ∑ i, (y i / len y) ^ 2 = 1 := by
        simp only [div_pow]
        rw [← Finset.sum_div]
        change Q y / len y ^ 2 = 1
        rw [len_sq]
        exact div_self (Q_pos hy).ne'
      rw [this, Real.sqrt_one]
    have hmc : meanCurv (fun y => F κ r₀ y t) x = 2 / len x := by
      apply meanCurv_of _ x hx {y | y ≠ 0} isOpen_ne hx
      intro y hy i
      rw [hpdF y hy i, hgF y hy, div_one]
    have hdt : HasDerivAt (fun τ => F κ r₀ x τ)
        (-(4 * κ * 1 / (2 * Real.sqrt (r₀ ^ 2 + 4 * κ * t)))) t :=
      ((((hasDerivAt_id' t).const_mul (4 * κ)).const_add (r₀ ^ 2)).sqrt ht.ne').const_sub (len x)
    refine ⟨?_, ?_, ?_, hgF x hx, ?_⟩
    · rw [hdt.deriv, hgF x hx]
      unfold V
      field_simp
      ring
    · have : ∀ i, pd (fun y => V κ r₀ y t) x i = 0 := by
        intro i
        apply pd_of
        exact hasDerivAt_const _ _
      simp [this]
    · intro h0
      rw [hmc]
      unfold F at h0
      unfold V
      have : len x = Real.sqrt (r₀ ^ 2 + 4 * κ * t) := by linarith
      rw [this]
      ring
    · unfold F G
      constructor
      · intro h0
        have h1 : len x = Real.sqrt (r₀ ^ 2 + 4 * κ * t) := by linarith
        have h2 : len x ^ 2 = r₀ ^ 2 + 4 * κ * t := by rw [h1, Real.sq_sqrt ht.le]
        rw [h2, show r₀ ^ 2 + 4 * κ * t - 4 * κ * t = r₀ ^ 2 by ring, Real.sqrt_sq hr₀.le]
        ring
      · intro h0
        have h1 : Real.sqrt (len x ^ 2 - 4 * κ * t) = r₀ := by linarith
        have h3 : 0 < len x ^ 2 - 4 * κ * t := Real.sqrt_pos.1 (by rw [h1]; exact hr₀)
        have h2 : len x ^ 2 - 4 * κ * t = r₀ ^ 2 := by rw [← h1, Real.sq_sqrt h3.le]
        rw [show r₀ ^ 2 + 4 * κ * t = len x ^ 2 by linarith, Real.sqrt_sq (hlen0 x)]
        ring
  · intro t x ht hx
    have hGfun : ∀ y : Fin 3 → ℝ, ∀ i, (fun s : ℝ => G κ r₀ (Function.update y i s) t) =
        (fun s : ℝ => Real.sqrt (Q (Function.update y i s) + -(4 * κ * t)) - r₀) := by
      intro y i
      funext s
      simp only [G, len_sq, sub_eq_add_neg]
    have hpdG : ∀ y : Fin 3 → ℝ, 4 * κ * t < Q y → ∀ i,
        pd (fun z => G κ r₀ z t) y i = y i / Real.sqrt (Q y + -(4 * κ * t)) := by
      intro y hy i
      apply pd_of
      rw [hGfun y i]
      exact (hasDerivAt_sqrtQ y i _ (by linarith)).sub_const r₀
    have hgG : ∀ y : Fin 3 → ℝ, 4 * κ * t < Q y →
        gradNorm (fun z => G κ r₀ z t) y = len y / Real.sqrt (Q y + -(4 * κ * t)) := by
      intro y hy
      have hS : 0 < Real.sqrt (Q y + -(4 * κ * t)) := Real.sqrt_pos.2 (by linarith)
      unfold gradNorm
      simp only [hpdG y hy]
      have : ∑ i, (y i / Real.sqrt (Q y + -(4 * κ * t))) ^ 2 =
          Q y / Real.sqrt (Q y + -(4 * κ * t)) ^ 2 := by
        simp only [div_pow]
        rw [← Finset.sum_div]
        rfl
      rw [this, Real.sqrt_div (Q_nonneg y), Real.sqrt_sq hS.le]
      rfl
    have hxQ : 4 * κ * t < Q x := by rw [← len_sq]; exact ht
    have hS : 0 < Real.sqrt (Q x + -(4 * κ * t)) := Real.sqrt_pos.2 (by linarith)
    have hL := len_pos hx
    have hmc : meanCurv (fun y => G κ r₀ y t) x = 2 / len x := by
      apply meanCurv_of _ x hx ({y | y ≠ 0} ∩ {y | 4 * κ * t < Q y})
        (isOpen_ne.inter (isOpen_lt continuous_const Q_contin)) ⟨hx, hxQ⟩
      rintro y ⟨hy0, hy⟩ i
      change y ≠ 0 at hy0
      change 4 * κ * t < Q y at hy
      have hSy : 0 < Real.sqrt (Q y + -(4 * κ * t)) := Real.sqrt_pos.2 (by linarith)
      have hLy := len_pos hy0
      rw [hpdG y hy i, hgG y hy]
      field_simp
    have hdt : HasDerivAt (fun τ => G κ r₀ x τ)
        (-(4 * κ * 1) / (2 * Real.sqrt (len x ^ 2 - 4 * κ * t))) t :=
      ((((hasDerivAt_id' t).const_mul (4 * κ)).const_sub (len x ^ 2)).sqrt
        (by linarith)).sub_const r₀
    have hSeq : Real.sqrt (len x ^ 2 - 4 * κ * t) = Real.sqrt (Q x + -(4 * κ * t)) := by
      rw [len_sq, sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdt.deriv, hmc, hgG x hxQ, hSeq]
      field_simp
      ring
    · rw [hgG x hxQ, hSeq]
    · intro hκt h1
      rw [hgG x hxQ, div_eq_one_iff_eq hS.ne'] at h1
      have h2 : len x ^ 2 = Q x + -(4 * κ * t) := by rw [h1, Real.sq_sqrt (by linarith)]
      rw [len_sq] at h2
      apply hκt
      linarith

end OMA.P_mo_214734_c2

theorem OMA.solution : type_of% @OMA.S_mo_214734_c2.main :=
  OMA.P_mo_214734_c2.mainProof
