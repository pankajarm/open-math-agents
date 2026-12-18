import OMAStatements.S_mo_295657
import Mathlib
-- Credit: @pankajarm

open LaurentPolynomial

namespace OMA.X242w3b

theorem coeff_nat {B : Type} [CommRing B] (f : Polynomial B) (m : ℕ) :
    (Polynomial.toLaurent f).coeff (m : ℤ) = f.coeff m := by
  rw [coeff_toLaurent]
  have := Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective f.toFinsupp.coeff m
  exact this

theorem coeff_neg {B : Type} [CommRing B] (f : Polynomial B) (m : ℕ) (hm : 0 < m) :
    (Polynomial.toLaurent f).coeff (-(m : ℤ)) = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  simp at hk
  omega

theorem eqC {B : Type} [CommRing B] (f g : Polynomial B)
    (h : Polynomial.toLaurent f = invert (Polynomial.toLaurent g)) :
    f = Polynomial.C (f.coeff 0) ∧ f.coeff 0 = g.coeff 0 := by
  have hc : ∀ n : ℤ, (Polynomial.toLaurent f).coeff n = (Polynomial.toLaurent g).coeff (-n) := by
    intro n; rw [h, invert_apply]
  refine ⟨?_, ?_⟩
  · ext n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [Polynomial.coeff_C, if_neg (by omega), ← coeff_nat, hc, coeff_neg g n hn]
  · have := hc 0
    simpa [← coeff_nat] using this

theorem frame_iff (B : Type) [CommRing B] (u : B) :
    OMA.S_mo_295657.HasFrame u ↔ u ^ 2 = 1 := by
  constructor
  · rintro ⟨f, g, hf, hg, h, h0⟩
    obtain ⟨hfC, -⟩ := eqC f g h
    have hu : IsUnit (f.coeff 0) := by
      have := hf.map (Polynomial.constantCoeff (R := B))
      simpa using this
    have h1 : g.coeff 0 = f.coeff 0 := (eqC f g h).2.symm
    rw [h1] at h0
    have : (u ^ 2 - 1) * f.coeff 0 = 0 := by rw [sub_mul, ← h0]; ring
    have := (hu.mul_left_eq_zero).1 this
    exact sub_eq_zero.1 this
  · intro h
    refine ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp [h]⟩

theorem solution' : type_of% @OMA.S_mo_295657.main := by
  refine ⟨frame_iff, ?_⟩
  intro K _ h2 A t I
  have hsq : t ^ 2 - 1 = (t - 1) ^ 2 := by
    have : (2 : A) = 0 := by
      have : (2:A) = algebraMap K A ((1:K) + 1) := by simp; norm_num
      rw [this, h2, map_zero]
    linear_combination (t - 1) * this
  refine ⟨inferInstance, isUnit_T 1, ?_, ?_, ?_⟩
  · intro J
    rw [frame_iff, ← map_pow, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, hsq,
      Ideal.span_le, Set.singleton_subset_iff]
    rfl
  · intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨c, hc⟩ := h0
    have hne : t - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have h' : (t).coeff 1 = (T 0 : A).coeff 1 := by rw [h, T_zero]
      simp only [t, T_apply] at h'
      simp at h'
    have hc' : (t - 1) * 1 = (t - 1) * ((t - 1) * c) := by rw [mul_one, ← mul_assoc, ← sq]; exact hc
    have h1 := mul_left_cancel₀ hne hc'
    have e : eval₂ (RingHom.id K) (1 : Kˣ) (T 1 : K[T;T⁻¹]) = 1 := by rw [eval₂_T]; simp
    have := congrArg (eval₂ (RingHom.id K) (1 : Kˣ)) h1
    simp only [t] at this
    rw [map_one, map_mul, map_sub, e, map_one, sub_self, zero_mul] at this
    exact one_ne_zero this
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _

end OMA.X242w3b

theorem OMA.solution : type_of% @OMA.S_mo_295657.main := OMA.X242w3b.solution'
