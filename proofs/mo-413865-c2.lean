import OMAStatements.S_mo_413865_c2
import Mathlib

namespace Y3_413865
open Matrix OMA.S_mo_413865_c2

def kr (k : Fin 3 → ℤ) : Fin 3 → ℝ := fun j => (k j : ℝ)

/-- cross product in coordinates -/
def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma pd_wave (k : Fin 3 → ℤ) (p q : Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    pd j (fun y => wave k p q y i) x =
      kr k j * (q i * Real.cos (kr k ⬝ᵥ x) - p i * Real.sin (kr k ⬝ᵥ x)) := by
  unfold pd lineDeriv
  apply HasDerivAt.deriv
  have h1 : ∀ t : ℝ, (fun j => (k j : ℝ)) ⬝ᵥ (x + t • Pi.single j (1:ℝ)) = kr k ⬝ᵥ x + t * kr k j := by
    intro t
    rw [dotProduct_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]; rfl
  simp only [wave, h1]
  have h2 : HasDerivAt (fun t : ℝ => kr k ⬝ᵥ x + t * kr k j) (kr k j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (kr k j)).const_add (kr k ⬝ᵥ x)
  have h3 := (h2.cos.const_mul (p i)).add (h2.sin.const_mul (q i))
  refine h3.congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

lemma curl_wave (k : Fin 3 → ℤ) (p q : Fin 3 → ℝ) :
    curl (wave k p q) = wave k (cr (kr k) q) (-cr (kr k) p) := by
  funext x i
  unfold curl
  simp only [pd_wave]
  have hw : (fun j => (k j : ℝ)) = kr k := rfl
  fin_cases i <;> simp [wave, cr, hw] <;> ring

/-- the coefficient equations -/
def IsODE (κ : ℝ) (k : Fin 3 → ℤ) (p q : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun s => p s i) (cr (kr k) (cr (kr k) (p t)) i - κ * cr (kr k) (q t) i) t ∧
    HasDerivAt (fun s => q s i) (cr (kr k) (cr (kr k) (q t)) i + κ * cr (kr k) (p t) i) t

lemma cr_neg (a b : Fin 3 → ℝ) : cr a (-b) = - cr a b := by
  funext i; fin_cases i <;> simp [cr] <;> ring

lemma rhs_eq (κ : ℝ) (k : Fin 3 → ℤ) (p q : Fin 3 → ℝ) (x i) :
    -(curl (curl (wave k p q)) x i) - κ * curl (wave k p q) x i =
      (cr (kr k) (cr (kr k) p) i - κ * cr (kr k) q i) * Real.cos (kr k ⬝ᵥ x) +
      (cr (kr k) (cr (kr k) q) i + κ * cr (kr k) p i) * Real.sin (kr k ⬝ᵥ x) := by
  rw [curl_wave, curl_wave, cr_neg]
  simp only [wave, Pi.neg_apply]
  change -(_ * Real.cos (kr k ⬝ᵥ x) + _ * Real.sin (kr k ⬝ᵥ x)) - κ * (_ * Real.cos (kr k ⬝ᵥ x) + _ * Real.sin (kr k ⬝ᵥ x)) = _
  ring

lemma flow_of_ode {κ : ℝ} {k : Fin 3 → ℤ} {p q : ℝ → Fin 3 → ℝ} (h : IsODE κ k p q) :
    IsFlow κ (fun t => wave k (p t) (q t)) := by
  intro t x i
  rw [rhs_eq]
  exact ((h t i).1.mul_const _).add ((h t i).2.mul_const _)

lemma kpos {k : Fin 3 → ℤ} (hk : k ≠ 0) : 1 ≤ kr k ⬝ᵥ kr k := by
  have h : (1:ℤ) ≤ k ⬝ᵥ k := by
    have h1 : 0 < k ⬝ᵥ k := by
      refine lt_of_le_of_ne ?_ (fun h => hk (dotProduct_self_eq_zero.1 h.symm))
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    omega
  have : ((k ⬝ᵥ k : ℤ) : ℝ) = kr k ⬝ᵥ kr k := by simp [dotProduct, kr]
  rw [← this]; exact_mod_cast h

lemma ode_of_flow {κ : ℝ} {k : Fin 3 → ℤ} (hk : k ≠ 0) {p q : ℝ → Fin 3 → ℝ}
    (h : IsFlow κ (fun t => wave k (p t) (q t))) : IsODE κ k p q := by
  intro t i
  have hk1 := kpos hk
  constructor
  · have := h t 0 i
    rw [rhs_eq] at this
    simpa [wave] using this
  · have := h t ((Real.pi/2/(kr k ⬝ᵥ kr k)) • kr k) i
    rw [rhs_eq] at this
    have e : kr k ⬝ᵥ ((Real.pi/2/(kr k ⬝ᵥ kr k)) • kr k) = Real.pi/2 := by
      rw [dotProduct_smul, smul_eq_mul]; field_simp
    have e' : (fun j => (k j : ℝ)) ⬝ᵥ ((Real.pi/2/(kr k ⬝ᵥ kr k)) • kr k) = Real.pi/2 := e
    simpa [wave, e, e'] using this

lemma dot3 (a b : Fin 3 → ℝ) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma freq_sq (k : Fin 3 → ℤ) : freq k ^ 2 = kr k ⬝ᵥ kr k := by
  unfold freq
  rw [Real.sq_sqrt (by positivity)]
  simp [dotProduct, kr, sq]

lemma freq_nn (k : Fin 3 → ℤ) : 0 ≤ freq k := Real.sqrt_nonneg _

lemma trans {κ : ℝ} {k : Fin 3 → ℤ} {p q : ℝ → Fin 3 → ℝ} (h : IsODE κ k p q) (t : ℝ) :
    kr k ⬝ᵥ p t = kr k ⬝ᵥ p 0 ∧ kr k ⬝ᵥ q t = kr k ⬝ᵥ q 0 := by
  constructor
  · apply is_const_of_deriv_eq_zero (f := fun t => kr k ⬝ᵥ p t)
    · intro s
      simp only [dot3]
      exact ((((h s 0).1.const_mul _).add ((h s 1).1.const_mul _)).add ((h s 2).1.const_mul _)).differentiableAt
    · intro s
      simp only [dot3]
      refine (HasDerivAt.deriv ((((h s 0).1.const_mul _).add ((h s 1).1.const_mul _)).add ((h s 2).1.const_mul _))).trans ?_
      simp [cr]; ring
  · apply is_const_of_deriv_eq_zero (f := fun t => kr k ⬝ᵥ q t)
    · intro s
      simp only [dot3]
      exact ((((h s 0).2.const_mul _).add ((h s 1).2.const_mul _)).add ((h s 2).2.const_mul _)).differentiableAt
    · intro s
      simp only [dot3]
      refine (HasDerivAt.deriv ((((h s 0).2.const_mul _).add ((h s 1).2.const_mul _)).add ((h s 2).2.const_mul _))).trans ?_
      simp [cr]; ring

lemma triple (N : ℝ) (hN : 0 ≤ N) (k0 k1 k2 p0 p1 p2 q0 q1 q2 : ℝ) (h : N^2 = k0*k0+k1*k1+k2*k2) :
    |2*(p0*(k1*q2-k2*q1)+p1*(k2*q0-k0*q2)+p2*(k0*q1-k1*q0))| ≤
      N*((p0*p0+p1*p1+p2*p2)+(q0*q0+q1*q1+q2*q2)) := by
  set T := p0*(k1*q2-k2*q1)+p1*(k2*q0-k0*q2)+p2*(k0*q1-k1*q0) with hT
  set P := p0*p0+p1*p1+p2*p2 with hP
  set Q := q0*q0+q1*q1+q2*q2 with hQ
  have P0 : 0 ≤ P := by rw [hP]; linarith [mul_self_nonneg p0, mul_self_nonneg p1, mul_self_nonneg p2]
  have Q0 : 0 ≤ Q := by rw [hQ]; linarith [mul_self_nonneg q0, mul_self_nonneg q1, mul_self_nonneg q2]
  set w := (k1*q2-k2*q1)^2+(k2*q0-k0*q2)^2+(k0*q1-k1*q0)^2 with hw
  have h1 : T^2 ≤ P * w := by
    have : P*w - T^2 = (p0*(k2*q0-k0*q2)-p1*(k1*q2-k2*q1))^2 + (p0*(k0*q1-k1*q0)-p2*(k1*q2-k2*q1))^2
      + (p1*(k0*q1-k1*q0)-p2*(k2*q0-k0*q2))^2 := by rw [hP, hw, hT]; ring
    nlinarith [sq_nonneg (p0*(k2*q0-k0*q2)-p1*(k1*q2-k2*q1)), sq_nonneg (p0*(k0*q1-k1*q0)-p2*(k1*q2-k2*q1)), sq_nonneg (p1*(k0*q1-k1*q0)-p2*(k2*q0-k0*q2))]
  have h2 : w ≤ N^2 * Q := by
    have : N^2*Q - w = (k0*q0+k1*q1+k2*q2)^2 := by rw [h, hw, hQ]; ring
    linarith [sq_nonneg (k0*q0+k1*q1+k2*q2)]
  have h3 : P * w ≤ P * (N^2*Q) := mul_le_mul_of_nonneg_left h2 P0
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h4 : 0 ≤ N^2 * (P-Q)^2 := by positivity
  have e1 : (2*T)^2 = 4*T^2 := by ring
  have e2 : (N*(P+Q))^2 = N^2*(P-Q)^2 + 4*(P*(N^2*Q)) := by ring
  rw [e1, e2]; linarith

lemma parta {κ : ℝ} {k : Fin 3 → ℤ} {p q : ℝ → Fin 3 → ℝ} (h : IsODE κ k p q)
    (hp : kr k ⬝ᵥ p 0 = 0) (hq : kr k ⬝ᵥ q 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    energy (p t) (q t) ≤ Real.exp (2 * (|κ| * freq k - freq k ^ 2) * t) * energy (p 0) (q 0) := by
  set c := 2 * (|κ| * freq k - freq k ^ 2) with hc
  have key : ∀ s, HasDerivAt (fun s => energy (p s) (q s) * Real.exp (-(c*s)))
      ((2*((p s 0 * (cr (kr k) (cr (kr k) (p s)) 0 - κ * cr (kr k) (q s) 0)
        + p s 1 * (cr (kr k) (cr (kr k) (p s)) 1 - κ * cr (kr k) (q s) 1)
        + p s 2 * (cr (kr k) (cr (kr k) (p s)) 2 - κ * cr (kr k) (q s) 2))
        + (q s 0 * (cr (kr k) (cr (kr k) (q s)) 0 + κ * cr (kr k) (p s) 0)
        + q s 1 * (cr (kr k) (cr (kr k) (q s)) 1 + κ * cr (kr k) (p s) 1)
        + q s 2 * (cr (kr k) (cr (kr k) (q s)) 2 + κ * cr (kr k) (p s) 2)))
        - c * energy (p s) (q s)) * Real.exp (-(c*s))) s := by
    intro s
    simp only [energy, dot3]
    have hE : HasDerivAt (fun s : ℝ => Real.exp (-(c*s))) (Real.exp (-(c*s)) * (-c)) s := by
      have := ((hasDerivAt_id s).const_mul c).neg.exp
      simpa using this
    have hP : ∀ i, HasDerivAt (fun s => p s i * p s i) _ s := fun i => (h s i).1.mul (h s i).1
    have hQ : ∀ i, HasDerivAt (fun s => q s i * q s i) _ s := fun i => (h s i).2.mul (h s i).2
    refine ((((hP 0).add (hP 1)).add (hP 2)).add (((hQ 0).add (hQ 1)).add (hQ 2))).mul hE |>.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hanti : Antitone (fun s => energy (p s) (q s) * Real.exp (-(c*s))) := by
    apply antitone_of_hasDerivAt_nonpos key
    intro s
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have t1 := (trans h s).1; have t2 := (trans h s).2
    rw [hp, dot3] at t1; rw [hq, dot3] at t2
    have f := freq_sq k
    rw [dot3] at f
    have tr := triple (freq k) (freq_nn k) (kr k 0) (kr k 1) (kr k 2) (p s 0) (p s 1) (p s 2) (q s 0) (q s 1) (q s 2) f
    set T := 2*(p s 0*(kr k 1*q s 2-kr k 2*q s 1)+p s 1*(kr k 2*q s 0-kr k 0*q s 2)+p s 2*(kr k 0*q s 1-kr k 1*q s 0)) with hT
    have tr2 : -(κ * T) ≤ |κ| * (freq k * energy (p s) (q s)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [energy, dot3] using tr
    have id : (p s 0 * (cr (kr k) (cr (kr k) (p s)) 0 - κ * cr (kr k) (q s) 0)
        + p s 1 * (cr (kr k) (cr (kr k) (p s)) 1 - κ * cr (kr k) (q s) 1)
        + p s 2 * (cr (kr k) (cr (kr k) (p s)) 2 - κ * cr (kr k) (q s) 2))
        + (q s 0 * (cr (kr k) (cr (kr k) (q s)) 0 + κ * cr (kr k) (p s) 0)
        + q s 1 * (cr (kr k) (cr (kr k) (q s)) 1 + κ * cr (kr k) (p s) 1)
        + q s 2 * (cr (kr k) (cr (kr k) (q s)) 2 + κ * cr (kr k) (p s) 2))
        = -(freq k ^ 2 * energy (p s) (q s)) - κ * T := by
      rw [f, hT]
      simp only [energy, dot3, cr, cons_val_zero, cons_val_one, cons_val]
      linear_combination (kr k 0 * p s 0 + kr k 1 * p s 1 + kr k 2 * p s 2) * t1 +
        (kr k 0 * q s 0 + kr k 1 * q s 1 + kr k 2 * q s 2) * t2
    rw [id, hc]
    linarith
  have := hanti ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
  linarith

lemma exPerp (k : Fin 3 → ℤ) : ∃ P : Fin 3 → ℝ, kr k ⬝ᵥ P = 0 ∧ 0 < P ⬝ᵥ P := by
  by_cases h : kr k 0 = 0 ∧ kr k 1 = 0
  · exact ⟨![1,0,0], by rw [dot3, h.1]; simp, by rw [dot3]; simp⟩
  · refine ⟨![-kr k 1, kr k 0, 0], by rw [dot3]; simp only [cons_val_zero, cons_val_one, cons_val]; ring, ?_⟩
    simp only [dot3, cons_val_zero, cons_val_one, cons_val]
    rcases not_and_or.1 h with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg (kr k 0), mul_self_nonneg (kr k 1)]

lemma partb (κ : ℝ) (k : Fin 3 → ℤ) (hk : k ≠ 0) : ∃ p q : ℝ → Fin 3 → ℝ, IsWaveSol κ k p q ∧
    0 < energy (p 0) (q 0) ∧ ∀ t : ℝ, energy (p t) (q t) =
        Real.exp (2 * (|κ| * freq k - freq k ^ 2) * t) * energy (p 0) (q 0) := by
  obtain ⟨P, hP, hP0⟩ := exPerp k
  have f := freq_sq k
  have hN : 0 < freq k := by
    have := kpos hk
    rw [← f] at this
    exact lt_of_le_of_ne (freq_nn k) (fun h => by rw [← h] at this; norm_num at this)
  obtain ⟨s, hs, hsk⟩ : ∃ s : ℝ, s * s = 1 ∧ κ * s = |κ| := by
    rcases le_total 0 κ with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  set N := freq k with hNd
  set c := |κ| * N - N^2 with hc
  set Q : Fin 3 → ℝ := fun i => s * cr (kr k) P i / N with hQ
  have a1 : ∀ i, cr (kr k) P i = s * N * Q i := by
    intro i; rw [hQ]; field_simp; linear_combination (-(cr (kr k) P i)) * hs
  rw [dot3] at hP f
  have a2 : ∀ i, cr (kr k) Q i = -(s * N * P i) := by
    have e : ∀ i, cr (kr k) Q i = s / N * cr (kr k) (cr (kr k) P) i := by
      intro i; fin_cases i <;> simp [hQ, cr] <;> ring
    have e' : ∀ i, cr (kr k) (cr (kr k) P) i = -(N^2 * P i) := by
      intro i; rw [f]
      fin_cases i <;> simp [cr]
      · linear_combination (kr k 0) * hP
      · linear_combination (kr k 1) * hP
      · linear_combination (kr k 2) * hP
    intro i; rw [e, e']; field_simp
  have crs : ∀ (r : ℝ) (v : Fin 3 → ℝ) i, cr (kr k) (fun j => r * v j) i = r * cr (kr k) v i := by
    intro r v i; fin_cases i <;> simp [cr] <;> ring
  have b1 : ∀ i, cr (kr k) (cr (kr k) P) i = -(N^2 * P i) := by
    intro i
    have : cr (kr k) P = fun j => (s * N) * Q j := funext a1
    rw [this, crs, a2]; linear_combination (-(N^2 * P i)) * hs
  have b2 : ∀ i, cr (kr k) (cr (kr k) Q) i = -(N^2 * Q i) := by
    intro i
    have : cr (kr k) Q = fun j => (-(s * N)) * P j := funext fun j => by rw [a2]; ring
    rw [this, crs, a1]; linear_combination (-(N^2 * Q i)) * hs
  have hex : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (c*t)) (Real.exp (c*t) * c) t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have crs2 : ∀ (r : ℝ) (v : Fin 3 → ℝ) i, cr (kr k) (cr (kr k) (fun j => r * v j)) i = r * cr (kr k) (cr (kr k) v) i := by
    intro r v i
    have : cr (kr k) (fun j => r * v j) = fun j => r * cr (kr k) v j := funext (crs r v)
    rw [this, crs]
  refine ⟨fun t i => Real.exp (c*t) * P i, fun t i => Real.exp (c*t) * Q i, ⟨flow_of_ode ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t i
    constructor
    · refine ((hex t).mul_const (P i)).congr_deriv ?_
      rw [crs2, crs, b1, a2, hc, ← hsk]; ring
    · refine ((hex t).mul_const (Q i)).congr_deriv ?_
      rw [crs2, crs, b2, a1, hc, ← hsk]; ring
  · change kr k ⬝ᵥ _ = 0
    simp only [dot3, mul_zero, Real.exp_zero, one_mul]; exact hP
  · change kr k ⬝ᵥ _ = 0
    simp only [dot3, mul_zero, Real.exp_zero, one_mul, hQ]
    simp [cr]; ring
  · simp only [energy, mul_zero, Real.exp_zero, one_mul]
    have : 0 ≤ (fun i => Q i) ⬝ᵥ (fun i => Q i) := by rw [dot3]; nlinarith [mul_self_nonneg (Q 0), mul_self_nonneg (Q 1), mul_self_nonneg (Q 2)]
    have h2 : 0 < (fun i => P i) ⬝ᵥ (fun i => P i) := hP0
    linarith
  · intro t
    have : Real.exp (2*c*t) = Real.exp (c*t) * Real.exp (c*t) := by rw [← Real.exp_add]; ring_nf
    rw [this]
    simp only [energy, dot3, mul_zero, Real.exp_zero, one_mul]; ring

lemma partc (κ : ℝ) : (∀ (k : Fin 3 → ℤ) (p q : ℝ → Fin 3 → ℝ), k ≠ 0 → IsWaveSol κ k p q → ∀ t : ℝ, 0 ≤ t →
      energy (p t) (q t) ≤ energy (p 0) (q 0)) ↔ |κ| ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hk : (![0,0,1] : Fin 3 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 2
    obtain ⟨p, q, h1, h2, h3⟩ := partb κ _ hk
    have h4 := h _ p q hk h1 1 zero_le_one
    have hf : freq ![0,0,1] = 1 := by simp [freq, Fin.sum_univ_three]
    rw [h3, hf] at h4
    have : 1 < Real.exp (2 * (|κ| * 1 - 1 ^ 2) * 1) := Real.one_lt_exp_iff.2 (by linarith)
    nlinarith
  · intro hκ k p q hk h t ht
    have a := parta (ode_of_flow hk h.1) h.2.1 h.2.2 t ht
    refine a.trans ?_
    have hN1 : 1 ≤ freq k := by
      have := kpos hk
      rw [← freq_sq] at this
      nlinarith [freq_nn k]
    have e0 : 0 ≤ energy (p 0) (q 0) := by
      simp only [energy, dot3]
      nlinarith [mul_self_nonneg (p 0 0), mul_self_nonneg (p 0 1), mul_self_nonneg (p 0 2), mul_self_nonneg (q 0 0), mul_self_nonneg (q 0 1), mul_self_nonneg (q 0 2)]
    have : Real.exp (2 * (|κ| * freq k - freq k ^ 2) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : |κ| * freq k - freq k ^ 2 ≤ 0 := by nlinarith
      nlinarith
    nlinarith

end Y3_413865

open Y3_413865 in
theorem OMA.solution : type_of% @OMA.S_mo_413865_c2.main := by
  intro κ
  exact ⟨fun k p q hk h t ht => parta (ode_of_flow hk h.1) h.2.1 h.2.2 t ht, partb κ, partc κ⟩
