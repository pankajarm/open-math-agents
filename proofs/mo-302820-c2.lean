import OMAStatements.S_mo_302820_c2
import Mathlib

namespace W28f
open OMA.S_mo_302820_c2 Polynomial

variable {K : Type} [Field K] {D : K[X]}

lemma D_ne (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) : D ≠ 0 := by
  rintro rfl
  simp at hD

/-- No cancellation of leading terms in `u² - D v²`. -/
lemma low (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) (u v : K[X]) :
    (u * u).degree ≤ (u * u - D * v * v).degree ∧ (D * v * v).degree ≤ (u * u - D * v * v).degree := by
  have hD0 := D_ne hD
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hu : u = 0
  · subst hu; simp
  rcases lt_trichotomy (u * u).degree (D * v * v).degree with h | h | h
  · rw [degree_sub_eq_right_of_degree_lt h]; exact ⟨h.le, le_rfl⟩
  · suffices hs : (u * u).degree ≤ (u * u - D * v * v).degree from ⟨hs, h ▸ hs⟩
    have huu : u * u ≠ 0 := mul_ne_zero hu hu
    have hn := natDegree_eq_natDegree h
    rw [degree_eq_natDegree huu]
    apply le_degree_of_ne_zero
    rw [coeff_sub]
    conv_lhs => rhs; rw [hn]
    rw [coeff_natDegree, coeff_natDegree, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul]
    have hlv : v.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hv
    intro h0
    rcases hD with hD | hD
    · rw [natDegree_mul hu hu, natDegree_mul (mul_ne_zero hD0 hv) hv, natDegree_mul hD0 hv] at hn
      obtain ⟨k, hk⟩ := hD
      omega
    · apply hD
      refine ⟨u.leadingCoeff / v.leadingCoeff, ?_⟩
      field_simp
      linear_combination -h0
  · rw [degree_sub_eq_left_of_degree_lt h]; exact ⟨le_rfl, h.le⟩

lemma norm_eq (z : QuadRing K D) : QuadraticAlgebra.norm z = z.re * z.re - D * z.im * z.im := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma norm_zero_iff (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) {z : QuadRing K D}
    (h : QuadraticAlgebra.norm z = 0) : z = 0 := by
  rw [norm_eq] at h
  have := low hD z.re z.im
  rw [h, degree_zero, le_bot_iff, le_bot_iff, degree_eq_bot, degree_eq_bot] at this
  have h1 : z.re = 0 := by simpa using this.1
  have h2 : z.im = 0 := by simpa [D_ne hD] using this.2
  ext <;> simp [h1, h2]

lemma domain (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) : IsDomain (QuadRing K D) := by
  have : Nontrivial (QuadRing K D) := ⟨0, 1, fun h => by
    have := congrArg QuadraticAlgebra.norm h
    rw [QuadraticAlgebra.norm_zero, QuadraticAlgebra.norm_one] at this
    exact zero_ne_one this⟩
  have : NoZeroDivisors (QuadRing K D) := ⟨fun {x y} h => by
    have h1 := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero, mul_eq_zero] at h1
    exact h1.imp (norm_zero_iff hD) (norm_zero_iff hD)⟩
  exact NoZeroDivisors.to_isDomain _

lemma euclid (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) (h1 : D.natDegree ≤ 1) :
    NormEuclidean D := by
  intro A B hB
  have hn : QuadraticAlgebra.norm B ≠ 0 := fun h => hB (norm_zero_iff hD h)
  set n := QuadraticAlgebra.norm B with hndef
  let T := A * star B
  let Q : QuadRing K D := ⟨T.re / n, T.im / n⟩
  refine ⟨Q, A - Q * B, by ring, ?_⟩
  have hBB : B * star B = ⟨n, 0⟩ := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ext <;> simp [hndef]
  have e : (A - Q * B) * star B = ⟨T.re % n, T.im % n⟩ := by
    have : (A - Q * B) * star B = T - Q * (B * star B) := by ring
    rw [this, hBB]
    have d1 := EuclideanDomain.div_add_mod T.re n
    have d2 := EuclideanDomain.div_add_mod T.im n
    apply QuadraticAlgebra.ext
    · simp [Q]; linear_combination -d1
    · simp [Q]; linear_combination -d2
  have e2 := congrArg QuadraticAlgebra.norm e
  rw [map_mul, QuadraticAlgebra.norm_star, ← hndef, norm_eq ⟨T.re % n, T.im % n⟩] at e2
  simp only at e2
  by_cases hR : QuadraticAlgebra.norm (A - Q * B) = 0
  · rw [hR, degree_zero, bot_lt_iff_ne_bot]
    exact fun h => hn (degree_eq_bot.1 h)
  have b1 : (T.re % n).degree < n.degree := EuclideanDomain.mod_lt _ hn
  have b2 : (T.im % n).degree < n.degree := EuclideanDomain.mod_lt _ hn
  have k1 : ((T.re % n) * (T.re % n)).degree < (n * n).degree := by
    by_cases h0 : T.re % n = 0
    · rw [h0, zero_mul, degree_zero, bot_lt_iff_ne_bot]
      exact fun h => mul_ne_zero hn hn (degree_eq_bot.1 h)
    · rw [degree_eq_natDegree h0, degree_eq_natDegree hn] at b1
      rw [degree_mul, degree_mul, degree_eq_natDegree h0, degree_eq_natDegree hn]
      norm_cast at b1 ⊢
      omega
  have k2 : (D * (T.im % n) * (T.im % n)).degree < (n * n).degree := by
    by_cases h0 : T.im % n = 0
    · rw [h0, mul_zero, degree_zero, bot_lt_iff_ne_bot]
      exact fun h => mul_ne_zero hn hn (degree_eq_bot.1 h)
    · rw [degree_eq_natDegree h0, degree_eq_natDegree hn] at b2
      rw [degree_mul, degree_mul, degree_mul, degree_eq_natDegree h0, degree_eq_natDegree hn,
        degree_eq_natDegree (D_ne hD)]
      norm_cast at b2 ⊢
      omega
  have k3 := lt_of_le_of_lt (degree_sub_le _ _) (max_lt k1 k2)
  rw [← e2, degree_mul, degree_mul, degree_eq_natDegree hR, degree_eq_natDegree hn] at k3
  rw [degree_eq_natDegree hR, degree_eq_natDegree hn]
  norm_cast at k3 ⊢
  omega

lemma converse (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) (h : NormEuclidean D) :
    D.natDegree ≤ 1 := by
  by_contra hc
  push Not at hc
  have hB : (⟨X, 0⟩ : QuadRing K D) ≠ 0 := fun h => X_ne_zero (congrArg QuadraticAlgebra.re h)
  obtain ⟨Q, R, e, hR⟩ := h ⟨0, 1⟩ ⟨X, 0⟩ hB
  have e1 := congrArg QuadraticAlgebra.im e
  simp at e1
  have hi : R.im ≠ 0 := by
    intro h0
    rw [h0, add_zero] at e1
    have := congrArg (Polynomial.eval 0) e1
    simp at this
  rw [norm_eq, norm_eq] at hR
  have h2 := lt_of_le_of_lt (low hD R.re R.im).2 hR
  simp only [mul_zero, sub_zero] at h2
  rw [degree_mul, degree_mul, degree_mul, degree_X, degree_eq_natDegree hi,
    degree_eq_natDegree (D_ne hD)] at h2
  norm_cast at h2
  omega

lemma pid (hD : Odd D.natDegree ∨ ¬ IsSquare D.leadingCoeff) (h : NormEuclidean D) :
    IsPrincipalIdealRing (QuadRing K D) := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI; exact ⟨0, by simp⟩
  obtain ⟨B0, hB0, hB0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let S : Set (QuadRing K D) := {z | z ∈ I ∧ z ≠ 0}
  obtain ⟨B, hB, hmin⟩ := (measure (fun z : QuadRing K D => (QuadraticAlgebra.norm z).natDegree)).wf.has_min
    S ⟨B0, hB0, hB0'⟩
  refine ⟨B, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hB.1)⟩
  intro A hA
  obtain ⟨Q, R, e, hR⟩ := h A B hB.2
  have hRI : R ∈ I := by
    have : R = A - Q * B := by rw [e]; ring
    rw [this]
    exact I.sub_mem hA (I.mul_mem_left _ hB.1)
  by_cases hR0 : R = 0
  · rw [e, hR0, add_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self B)
  · exfalso
    refine hmin R ⟨hRI, hR0⟩ ?_
    exact natDegree_lt_natDegree (fun h => hR0 (norm_zero_iff hD h)) hR

end W28f

theorem OMA.solution : type_of% @OMA.S_mo_302820_c2.main := by
  intro K _ D hD
  exact ⟨⟨W28f.converse hD, W28f.euclid hD⟩, fun h => ⟨W28f.domain hD, W28f.pid hD (W28f.euclid hD h)⟩⟩
