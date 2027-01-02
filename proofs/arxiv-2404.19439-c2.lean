import OMAStatements.S_arxiv_2404_19439_c2
import Mathlib

open Polynomial

lemma OMA.P2404c2.coeffD (r : ℂ[X]) (k : ℕ) : (X * derivative r).coeff k = (k : ℂ) * r.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma OMA.P2404c2.natDegD (r : ℂ[X]) : (X * derivative r).natDegree ≤ r.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [OMA.P2404c2.coeffD, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

lemma OMA.P2404c2.Dpow (a : ℕ) (g : ℂ[X]) :
    X * derivative (X ^ a * g) = C (a : ℂ) * X ^ a * g + X ^ a * (X * derivative g) := by
  rw [derivative_mul, derivative_X_pow]
  rcases a with _ | a
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; ring

lemma OMA.P2404c2.decomp (p : ℂ[X]) (hp : p ≠ 0) : ∃ a : ℕ, ∃ g : ℂ[X], p = X ^ a * g ∧ g.eval 0 ≠ 0 := by
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, g, by simpa using hg, ?_⟩
  simp only [map_zero, sub_zero, X_dvd_iff] at hnd
  rwa [← coeff_zero_eq_eval_zero]

private theorem OMA.P2404c2.parent_main : ∀ A B : ℂ,
    (∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧
      X ^ 2 * (derivative p * q - p * derivative q) = (C A + C B * X) * p * q) ↔
    (A = 0 ∧ ∃ k : ℤ, B = k) := by
  intro A B
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    have E : X * ((X * derivative p) * q - p * (X * derivative q)) = (C A + C B * X) * p * q := by
      rw [← h]; ring
    have hA : A = 0 := by
      obtain ⟨a, p1, rfl, hp1⟩ := OMA.P2404c2.decomp p hp
      obtain ⟨b, q1, rfl, hq1⟩ := OMA.P2404c2.decomp q hq
      rw [OMA.P2404c2.Dpow, OMA.P2404c2.Dpow] at E
      have E2 : X ^ (a + b) * (X * ((C (a : ℂ) - C (b : ℂ)) * p1 * q1 + (X * derivative p1) * q1
          - p1 * (X * derivative q1))) = X ^ (a + b) * ((C A + C B * X) * p1 * q1) := by
        rw [pow_add]; linear_combination E
      have E3 := mul_left_cancel₀ (pow_ne_zero (a + b) X_ne_zero) E2
      have E4 := congrArg (eval 0) E3
      simp at E4
      rcases E4 with (h | h) | h
      · exact h
      · exact absurd h hp1
      · exact absurd h hq1
    subst hA
    refine ⟨rfl, ?_⟩
    have E2 : X * ((X * derivative p) * q - p * (X * derivative q)) = X * (C B * p * q) := by
      rw [E]; simp only [map_zero, zero_add]; ring
    have E3 := mul_left_cancel₀ X_ne_zero E2
    have E4 := congrArg (fun r => r.coeff (p.natDegree + q.natDegree)) E3
    simp only [coeff_sub] at E4
    rw [coeff_mul_add_eq_of_natDegree_le (OMA.P2404c2.natDegD p) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (OMA.P2404c2.natDegD q), mul_assoc,
      coeff_C_mul, coeff_mul_degree_add_degree, OMA.P2404c2.coeffD, OMA.P2404c2.coeffD] at E4
    have hlp : p.coeff p.natDegree ≠ 0 := by simpa using hp
    have hlq : q.coeff q.natDegree ≠ 0 := by simpa using hq
    refine ⟨(p.natDegree : ℤ) - q.natDegree, ?_⟩
    have : ((p.natDegree : ℂ) - q.natDegree - B) * (p.coeff p.natDegree * q.coeff q.natDegree) = 0 := by
      simp only [leadingCoeff] at E4
      linear_combination E4
    rcases mul_eq_zero.1 this with h | h
    · push_cast; linear_combination -h
    · exact absurd h (mul_ne_zero hlp hlq)
  · rintro ⟨rfl, k, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨X ^ n, 1, pow_ne_zero _ X_ne_zero, one_ne_zero, ?_⟩
      rw [derivative_X_pow]
      rcases n with _ | n
      · simp
      · simp only [derivative_one, Nat.add_sub_cancel, pow_succ]; push_cast; simp only [map_zero, map_add, map_one, map_natCast]; ring
    · refine ⟨1, X ^ n, one_ne_zero, pow_ne_zero _ X_ne_zero, ?_⟩
      rw [derivative_X_pow]
      rcases n with _ | n
      · simp
      · simp only [derivative_one, Nat.add_sub_cancel, pow_succ]; push_cast; simp only [map_zero, map_add, map_neg, map_one, map_natCast]; ring

private theorem OMA.P2404c2.general (A B : ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f Complex.slitPlane) :
    ((∀ z ∈ Complex.slitPlane, z ^ 2 * deriv f z = (A + B * z) * f z) ↔
      ∃ c : ℂ, ∀ z ∈ Complex.slitPlane, f z = c * z ^ B * Complex.exp (-A / z)) := by
  have hfd : ∀ z ∈ Complex.slitPlane, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hf z hz).differentiableAt (Complex.isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  -- derivative of z ↦ z ^ s * exp (t / z)
  have hg : ∀ (s t : ℂ), ∀ z ∈ Complex.slitPlane,
      HasDerivAt (fun y => y ^ s * Complex.exp (t / y))
        (s * z ^ (s - 1) * Complex.exp (t / z) +
          z ^ s * (Complex.exp (t / z) * (t * (-(z ^ 2)⁻¹)))) z := by
    intro s t z hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have h1 : HasDerivAt (fun y : ℂ => y ^ s) (s * z ^ (s - 1) * 1) z :=
      (hasDerivAt_id z).cpow_const hz
    have h2 : HasDerivAt (fun y : ℂ => t / y) (t * (-(z ^ 2)⁻¹)) z := by
      have := (hasDerivAt_inv hz0).const_mul t
      simpa [div_eq_mul_inv] using this
    have h3 := h2.cexp
    have := h1.mul h3
    simp only [mul_one] at this
    exact this
  have hpow : ∀ (s : ℂ), ∀ z ∈ Complex.slitPlane, z ^ (s - 1) = z ^ s * z⁻¹ := by
    intro s z hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one, div_eq_mul_inv]
  constructor
  · intro hode
    set g : ℂ → ℂ := fun y => f y * (y ^ (-B) * Complex.exp (A / y)) with hgdef
    have hgd : ∀ z ∈ Complex.slitPlane, HasDerivAt g
        (deriv f z * (z ^ (-B) * Complex.exp (A / z)) +
          f z * ((-B) * z ^ (-B - 1) * Complex.exp (A / z) +
            z ^ (-B) * (Complex.exp (A / z) * (A * (-(z ^ 2)⁻¹))))) z := fun z hz =>
      (hfd z hz).mul (hg (-B) A z hz)
    have hzero : Set.EqOn (deriv g) 0 Complex.slitPlane := by
      intro z hz
      have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
      rw [(hgd z hz).deriv, hpow (-B) z hz, Pi.zero_apply]
      have e := hode z hz
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      have hd : deriv f z = (A + B * z) * f z / z ^ 2 := by
        rw [eq_div_iff hz2, mul_comm, e]
      rw [hd]
      field_simp
      ring
    obtain ⟨c, hc⟩ := Complex.isOpen_slitPlane.exists_is_const_of_deriv_eq_zero
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
      (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt) hzero
    refine ⟨c, fun z hz => ?_⟩
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hzB : z ^ B ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    have h := hc z hz
    simp only [hgdef] at h
    rw [← h, Complex.cpow_neg, neg_div, Complex.exp_neg]
    field_simp
  · rintro ⟨c, hc⟩ z hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have heq : f =ᶠ[nhds z] fun y => c * (y ^ B * Complex.exp (-A / y)) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
      rw [hc y hy, mul_assoc]
    rw [heq.deriv_eq, ((hg B (-A) z hz).const_mul c).deriv, hc z hz, hpow B z hz]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19439_c2.main :=
  ⟨OMA.P2404c2.parent_main, OMA.P2404c2.general⟩
