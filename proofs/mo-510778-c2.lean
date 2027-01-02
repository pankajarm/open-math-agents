import OMAStatements.S_mo_510778_c2
import Mathlib

namespace W5G
open OMA.S_mo_510778_c2

theorem e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  rw [e, Pi.single_apply]

theorem torsion (a : V3) (ha : ∀ i, 0 < a i) (u v : V3) : nab a u v - nab a v u = br u v := by
  have h0 := (ha 0).ne'
  have h1 := (ha 1).ne'
  have h2 := (ha 2).ne'
  ext k
  fin_cases k <;> simp [nab, met, br, e_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem compat (a : V3) (ha : ∀ i, 0 < a i) (u v w : V3) :
    met a (nab a u v) w + met a v (nab a u w) = 0 := by
  have h0 := (ha 0).ne'
  have h1 := (ha 1).ne'
  have h2 := (ha 2).ne'
  simp [nab, met, br, e_apply, Fin.sum_univ_three]
  field_simp
  ring

theorem nab_eq (a : V3) (u v : V3) : nab a u v =
    ![(a 0 * (u 1 * v 2 - u 2 * v 1) + a 2 * (v 1 * u 2) - a 1 * (v 2 * u 1)
        + a 2 * (u 1 * v 2) - a 1 * (u 2 * v 1)) / (2 * a 0),
      (a 1 * (u 2 * v 0 - u 0 * v 2) + a 0 * (v 2 * u 0) - a 2 * (v 0 * u 2)
        + a 0 * (u 2 * v 0) - a 2 * (u 0 * v 2)) / (2 * a 1),
      (a 2 * (u 0 * v 1 - u 1 * v 0) + a 1 * (v 0 * u 1) - a 0 * (v 1 * u 0)
        + a 1 * (u 0 * v 1) - a 0 * (u 1 * v 0)) / (2 * a 2)] := by
  ext k
  fin_cases k <;> simp [nab, met, br, e_apply, Fin.sum_univ_three] <;> ring

theorem ric_off (a : V3) (ha : ∀ i, 0 < a i) (i j : Fin 3) (hij : i ≠ j) :
    ric a (e i) (e j) = 0 := by
  have h0 := (ha 0).ne'
  have h1 := (ha 1).ne'
  have h2 := (ha 2).ne'
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp [ric, riem, nab_eq, br, e_apply, Fin.sum_univ_three]

theorem ric_diag (a : V3) (ha : ∀ i, 0 < a i) (i : Fin 3) : ric a (e i) (e i) =
    (a i ^ 2 - (a (i + 1) - a (i + 2)) ^ 2) / (2 * a (i + 1) * a (i + 2)) := by
  have h0 := (ha 0).ne'
  have h1 := (ha 1).ne'
  have h2 := (ha 2).ne'
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [ric, riem, nab_eq, br, e_apply, Fin.sum_univ_three, e1, e2, e3, e4] <;>
    field_simp <;> ring

theorem dsq (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t * c ^ 2)) (c / (2 * x)) (x ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ => t * c ^ 2) (1 * c ^ 2) (x ^ 2) :=
    (hasDerivAt_id _).mul_const _
  have h2 := h1.sqrt (by positivity)
  have h3 : Real.sqrt (x ^ 2 * c ^ 2) = x * c := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [h3] at h2
  refine h2.congr_deriv ?_
  field_simp

theorem gradS (b : V3) (hb : ∀ i, 0 < b i) : grad S (fun k => b k ^ 2) =
    ![1 - b 1 / b 0 - b 2 / b 0, 1 - b 2 / b 1 - b 0 / b 1, 1 - b 0 / b 2 - b 1 / b 2] := by
  have key : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → ∀ K : ℝ,
      HasDerivAt (fun t : ℝ => t - 2 * (Real.sqrt (t * y ^ 2) + Real.sqrt (t * z ^ 2)) + K)
        (1 - y / x - z / x) (x ^ 2) := by
    intro x y z hx hy hz K
    have := (((hasDerivAt_id (x ^ 2)).sub
      (((dsq y hy x hx).add (dsq z hz x hx)).const_mul 2)).add_const K)
    refine this.congr_deriv ?_
    field_simp
    ring
  ext k
  fin_cases k
  · refine (((key (b 0) (b 1) (b 2) (hb 0) (hb 1) (hb 2)
      (b 1 ^ 2 + b 2 ^ 2 - 2 * Real.sqrt (b 1 ^ 2 * b 2 ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp [S, mul_comm]; ring
    · simp
  · refine (((key (b 1) (b 2) (b 0) (hb 1) (hb 2) (hb 0)
      (b 2 ^ 2 + b 0 ^ 2 - 2 * Real.sqrt (b 2 ^ 2 * b 0 ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp [S, mul_comm]; ring
    · simp
  · refine (((key (b 2) (b 0) (b 1) (hb 2) (hb 0) (hb 1)
      (b 0 ^ 2 + b 1 ^ 2 - 2 * Real.sqrt (b 0 ^ 2 * b 1 ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp [S, mul_comm]; ring
    · simp

theorem vol_sq (b : V3) (hb : ∀ i, 0 < b i) : vol (fun k => b k ^ 2) = b 0 * b 1 * b 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  rw [vol, ← mul_pow, ← mul_pow, Real.sqrt_sq (by positivity)]

theorem hje (h : V3) (hh : ∀ i, 0 < h i) : ham h (grad S h) + vol h * scal h = 0 := by
  obtain ⟨b, hb, rfl⟩ : ∃ b : V3, (∀ i, 0 < b i) ∧ h = fun k => b k ^ 2 :=
    ⟨fun k => Real.sqrt (h k), fun i => Real.sqrt_pos.2 (hh i),
      funext fun k => (Real.sq_sqrt (hh k).le).symm⟩
  have h0 := (hb 0).ne'
  have h1 := (hb 1).ne'
  have h2 := (hb 2).ne'
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  rw [ham, vol_sq b hb, gradS b hb]
  simp only [scal, ric_diag _ hh, Fin.sum_univ_three, e1, e2, e3, e4, zero_add]
  simp
  field_simp
  ring

theorem gradH (b p : V3) (hb : ∀ i, 0 < b i) (i : Fin 3) :
    grad (ham fun k => b k ^ 2) p i =
      b i ^ 2 * (2 * (b i ^ 2 * p i) - ∑ k, b k ^ 2 * p k) / (b 0 * b 1 * b 2) := by
  have key : ∀ c K L V x : ℝ, HasDerivAt
      (fun t : ℝ => (((c * t) ^ 2 + K) - (c * t + L) ^ 2 / 2) / V)
      (c * (2 * (c * x) - (c * x + L)) / V) x := by
    intro c K L V x
    have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := (((h1.pow 2).add_const K).sub (((h1.add_const L).pow 2).div_const 2)).div_const V
    refine h2.congr_deriv ?_
    simp; ring
  rw [grad]
  simp only [ham, vol_sq b hb, Fin.sum_univ_three]
  fin_cases i
  · refine (((key (b 0 ^ 2) ((b 1 ^ 2 * p 1) ^ 2 + (b 2 ^ 2 * p 2) ^ 2)
      (b 1 ^ 2 * p 1 + b 2 ^ 2 * p 2) (b 0 * b 1 * b 2) (p 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp; ring
    · simp; ring
  · refine (((key (b 1 ^ 2) ((b 0 ^ 2 * p 0) ^ 2 + (b 2 ^ 2 * p 2) ^ 2)
      (b 0 ^ 2 * p 0 + b 2 ^ 2 * p 2) (b 0 * b 1 * b 2) (p 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp; ring
    · simp; ring
  · refine (((key (b 2 ^ 2) ((b 0 ^ 2 * p 0) ^ 2 + (b 1 ^ 2 * p 1) ^ 2)
      (b 0 ^ 2 * p 0 + b 1 ^ 2 * p 1) (b 0 * b 1 * b 2) (p 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)).deriv).trans ?_
    · simp; ring
    · simp; ring

theorem speed (b : V3) (hb : ∀ i, 0 < b i) (i : Fin 3) :
    -2 * grad (ham fun k => b k ^ 2) (grad S fun k => b k ^ 2) i =
      2 * b i * (-2 * ric b (e i) (e i)) := by
  have h0 := (hb 0).ne'
  have h1 := (hb 1).ne'
  have h2 := (hb 2).ne'
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  rw [gradH b _ hb, gradS b hb, ric_diag b hb, Fin.sum_univ_three]
  fin_cases i <;> simp [e1, e2, e3, e4] <;> field_simp <;> ring

theorem flow (a : ℝ → V3) (t : ℝ) (ha : ∀ᶠ s in nhds t, ∀ i, 0 < a s i) :
    (∀ i, HasDerivAt (fun s => a s i) (-2 * ric (a t) (e i) (e i)) t) ↔
      ∀ i, HasDerivAt (fun s => a s i ^ 2)
        (-2 * grad (ham fun k => a t k ^ 2) (grad S fun k => a t k ^ 2) i) t := by
  have hat := ha.self_of_nhds
  refine forall_congr' fun i => ?_
  rw [speed (a t) hat i]
  constructor
  · intro h
    refine (h.pow 2).congr_deriv ?_
    simp
  · intro h
    have hp := hat i
    have h1 := h.sqrt (by positivity)
    have h2 : HasDerivAt (fun s => a s i) _ t := h1.congr_of_eventuallyEq (by
      filter_upwards [ha] with s hs
      exact (Real.sqrt_sq (hs i).le).symm)
    refine h2.congr_deriv ?_
    rw [Real.sqrt_sq hp.le]
    field_simp

end W5G

theorem OMA.solution : type_of% @OMA.S_mo_510778_c2.main :=
  ⟨fun a ha => ⟨W5G.torsion a ha, W5G.compat a ha, W5G.ric_off a ha, W5G.ric_diag a ha⟩,
    W5G.hje, W5G.flow⟩
