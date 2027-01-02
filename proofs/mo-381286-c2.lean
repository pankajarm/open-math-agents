import OMAStatements.S_mo_381286_c2
import Mathlib

namespace P381286

open OMA.S_mo_381286_c2 Polynomial

lemma P1_eq (m : ℕ) : P1 (m + 1) = X ^ m * X := by
  have h : ((m + 1 : ℕ) + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero (m + 1)
  rw [P1, P, derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul]
  have : ((m + 1 : ℕ) + 1 : ℂ)⁻¹ * ((m + 1 + 1 : ℕ) : ℂ) = 1 := by
    push_cast at h ⊢; exact inv_mul_cancel₀ h
  rw [this]; simp [pow_succ]

/-- The scalar `m + 1` and its inverse as constant polynomials. -/
noncomputable def κ (m : ℕ) : ℂ[X] := C (m + 1 : ℂ)
noncomputable def κi (m : ℕ) : ℂ[X] := C (m + 1 : ℂ)⁻¹

lemma κκ (m : ℕ) : κ m * κi m = 1 := by
  rw [κ, κi, ← C_mul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), C_1]

lemma P2_eq (m : ℕ) : P2 (m + 1) = X ^ m * κ m := by
  rw [P2, P1_eq, ← pow_succ, derivative_X_pow, κ]
  push_cast; simp [mul_comm]

lemma xm (m : ℕ) : (X ^ m : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero

/-- The first `m` coefficients. -/
noncomputable def co (m : ℕ) : ℂ[X] →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun i => lcoeff ℂ i

lemma co_zero (m : ℕ) (f : ℂ[X]) : co m f = 0 ↔ X ^ m ∣ f := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h d hd; exact congrFun h ⟨d, hd⟩
  · intro h; ext i; exact h i i.2

lemma co_surj (m : ℕ) (t : Fin m → ℂ) : ∃ f, co m f = t := by
  refine ⟨∑ i : Fin m, C (t i) * X ^ (i : ℕ), ?_⟩
  ext j
  simp only [co, LinearMap.pi_apply, lcoeff_apply, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]; intro h; exact hij (Fin.ext h.symm)
  · simp

lemma quot {V T : Type} [AddCommGroup V] [AddCommGroup T] [Module ℂ V] [Module ℂ T]
    [Module.Finite ℂ T] (S : Submodule ℂ V) (θ : V →ₗ[ℂ] T) (hs : Function.Surjective θ)
    (hk : ∀ v, θ v = 0 ↔ v ∈ S) :
    Module.Finite ℂ (V ⧸ S) ∧ Module.finrank ℂ (V ⧸ S) = Module.finrank ℂ T := by
  have hS : S = LinearMap.ker θ := by ext v; rw [LinearMap.mem_ker, hk]
  subst hS
  let e := θ.quotKerEquivOfSurjective hs
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq⟩

lemma dm1_apply (n : ℕ) (f : ℂ[X]) : dm1 n f = (P2 n * f, 0, P1 n * f) := rfl
lemma d0_apply (n : ℕ) (a b c : ℂ[X]) : d0 n (a, b, c)
  = (P1 n * a - P3 n * b - P2 n * c, -(P2 n * b), P1 n * b) := rfl
lemma d1_apply (n : ℕ) (u v w : ℂ[X]) : d1 n (u, v, w) = P1 n * v + P2 n * w := rfl

lemma ker0 (m : ℕ) (a b c : ℂ[X]) : d0 (m + 1) (a, b, c) = 0 ↔ b = 0 ∧ X * a = κ m * c := by
  rw [d0_apply, P1_eq, P2_eq]
  constructor
  · intro h
    simp only [Prod.mk_eq_zero] at h
    have hb : b = 0 := by
      rcases mul_eq_zero.1 h.2.2 with h | h
      · exact absurd h (mul_ne_zero (xm m) X_ne_zero)
      · exact h
    refine ⟨hb, mul_left_cancel₀ (xm m) ?_⟩
    have h1 := h.1
    rw [hb] at h1
    linear_combination h1
  · rintro ⟨rfl, h⟩
    simp only [Prod.mk_eq_zero]
    refine ⟨?_, by simp, by simp⟩
    linear_combination X ^ m * h

lemma ker1 (m : ℕ) (u v w : ℂ[X]) : d1 (m + 1) (u, v, w) = 0 ↔ X * v + κ m * w = 0 := by
  rw [d1_apply, P1_eq, P2_eq]
  constructor
  · intro h
    refine (mul_eq_zero.1 (?_ : X ^ m * (X * v + κ m * w) = 0)).resolve_left (xm m)
    linear_combination h
  · intro h; linear_combination X ^ m * h

lemma H0 (m : ℕ) : Module.Finite ℂ (Cohomology (dm1 (m + 1)) (d0 (m + 1))) ∧
    Module.finrank ℂ (Cohomology (dm1 (m + 1)) (d0 (m + 1))) = m := by
  have := quot ((LinearMap.range (dm1 (m + 1))).comap (LinearMap.ker (d0 (m + 1))).subtype)
    (co m ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (LinearMap.ker (d0 (m + 1))).subtype) ?_ ?_
  · simpa using this
  · intro t
    obtain ⟨a, ha⟩ := co_surj m t
    exact ⟨⟨(a, 0, κi m * (X * a)), (ker0 m _ _ _).2
      ⟨rfl, by linear_combination (-(X * a)) * κκ m⟩⟩, ha⟩
  · rintro ⟨⟨a, b, c⟩, hk⟩
    obtain ⟨hb, hac⟩ := (ker0 m a b c).1 hk
    subst hb
    change co m a = 0 ↔ (a, 0, c) ∈ LinearMap.range (dm1 (m + 1))
    rw [co_zero]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨κi m * f, ?_⟩
      rw [dm1_apply, P1_eq, P2_eq]
      have h1 : X ^ m * κ m * (κi m * f) = X ^ m * f := by linear_combination (X ^ m * f) * κκ m
      have h2 : X ^ m * X * (κi m * f) = c := by
        linear_combination κi m * hac + c * κκ m
      rw [h1, h2]
    · rintro ⟨f, hf⟩
      rw [dm1_apply, P2_eq] at hf
      have := congrArg Prod.fst hf
      simp only at this
      exact ⟨κ m * f, by rw [← this, mul_assoc]⟩

/-- `(u, v, w) ↦ (u - v', v)` modulo `X ^ m`. -/
noncomputable def θ1 (m : ℕ) : ℂ[X] × ℂ[X] × ℂ[X] →ₗ[ℂ] (Fin m → ℂ) × (Fin m → ℂ) :=
  (co m ∘ₗ (LinearMap.fst ℂ _ _ - derivative ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).prod
    (co m ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

lemma θ1_apply (m : ℕ) (u v w : ℂ[X]) : θ1 m (u, v, w) = (co m (u - derivative v), co m v) := rfl

lemma H1 (m : ℕ) : Module.Finite ℂ (Cohomology (d0 (m + 1)) (d1 (m + 1))) ∧
    Module.finrank ℂ (Cohomology (d0 (m + 1)) (d1 (m + 1))) = 2 * m := by
  have := quot ((LinearMap.range (d0 (m + 1))).comap (LinearMap.ker (d1 (m + 1))).subtype)
    (θ1 m ∘ₗ (LinearMap.ker (d1 (m + 1))).subtype) ?_ ?_
  · refine ⟨this.1, this.2.trans ?_⟩
    simp [two_mul]
  · rintro ⟨t, s⟩
    obtain ⟨r, hr⟩ := co_surj m t
    obtain ⟨v, hv⟩ := co_surj m s
    refine ⟨⟨(r + derivative v, v, -(κi m * (X * v))), (ker1 m _ _ _).2
      (by linear_combination (-(X * v)) * κκ m)⟩, ?_⟩
    change θ1 m (r + derivative v, v, _) = _
    rw [θ1_apply, add_sub_cancel_right, hr, hv]
  · rintro ⟨⟨u, v, w⟩, hk⟩
    have hvw := (ker1 m u v w).1 hk
    change θ1 m (u, v, w) = 0 ↔ (u, v, w) ∈ LinearMap.range (d0 (m + 1))
    rw [θ1_apply, Prod.mk_eq_zero, co_zero, co_zero]
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      refine ⟨(0, -(κi m * s), derivative (-(κi m * s)) - κi m * r), ?_⟩
      have hv : -(P2 (m + 1) * -(κi m * s)) = v := by
        rw [P2_eq, hs]; linear_combination (X ^ m * s) * κκ m
      have hv' := congrArg derivative hv
      rw [derivative_neg, derivative_mul] at hv'
      rw [d0_apply, hv]
      have e1 : P1 (m + 1) * 0 - P3 (m + 1) * -(κi m * s)
          - P2 (m + 1) * (derivative (-(κi m * s)) - κi m * r) = u := by
        have h3 : derivative (P2 (m + 1)) = P3 (m + 1) := rfl
        rw [h3] at hv'
        have h4 : P2 (m + 1) * (κi m * r) = X ^ m * r := by
          rw [P2_eq]; linear_combination (X ^ m * r) * κκ m
        linear_combination hv' + h4 - hr
      have e2 : P1 (m + 1) * -(κi m * s) = w := by
        rw [P1_eq]
        rw [hs] at hvw
        linear_combination (-κi m) * hvw + w * κκ m
      rw [e1, e2]
    · rintro ⟨⟨a, b, c⟩, h⟩
      rw [d0_apply] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, -⟩ := h
      constructor
      · have hv' := congrArg derivative h2
        rw [derivative_neg, derivative_mul] at hv'
        have h3 : derivative (P2 (m + 1)) = P3 (m + 1) := rfl
        rw [h3] at hv'
        refine ⟨X * a - κ m * c + κ m * derivative b, ?_⟩
        rw [P1_eq] at h1
        rw [P2_eq] at h1 hv'
        linear_combination hv' - h1
      · exact ⟨-(κ m * b), by rw [← h2, P2_eq]; ring⟩

lemma H2 (m : ℕ) : Module.Finite ℂ (ℂ[X] ⧸ LinearMap.range (d1 (m + 1))) ∧
    Module.finrank ℂ (ℂ[X] ⧸ LinearMap.range (d1 (m + 1))) = m := by
  have := quot (LinearMap.range (d1 (m + 1))) (co m) (co_surj m) ?_
  · simpa using this
  · intro f
    rw [co_zero]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(0, 0, κi m * t), ?_⟩
      rw [d1_apply, P2_eq]
      linear_combination (X ^ m * t) * κκ m
    · rintro ⟨⟨u, v, w⟩, rfl⟩
      rw [d1_apply, P1_eq, P2_eq]
      exact ⟨X * v + κ m * w, by ring⟩

end P381286

open OMA.S_mo_381286_c2 P381286 in
theorem OMA.solution : type_of% @OMA.S_mo_381286_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, ?_, ?_, H0 m, H1 m, H2 m⟩
  · refine LinearMap.ext fun f => ?_
    change d0 (m + 1) (dm1 (m + 1) f) = 0
    rw [dm1_apply, ker0, P1_eq, P2_eq]
    exact ⟨rfl, by ring⟩
  · refine LinearMap.ext fun s => ?_
    obtain ⟨a, b, c⟩ := s
    change d1 (m + 1) (d0 (m + 1) (a, b, c)) = 0
    rw [d0_apply, d1_apply]; ring
  · rw [LinearMap.ker_eq_bot']
    intro f hf
    rw [dm1_apply, P1_eq] at hf
    have h := congrArg (fun s => s.2.2) hf
    simp only [Prod.snd_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (xm m) Polynomial.X_ne_zero)
