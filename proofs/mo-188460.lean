import OMAStatements.S_mo_188460

namespace OMA.S_mo_188460.Sol5

open Polynomial

theorem step1 {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : R) (ha : a ≠ 0) (A : Subalgebra R K) (hreg : RegularPair a b A) :
    ∀ m : ℕ, ∀ u : K, algebraMap R K a * u ∈ A → algebraMap R K b ^ m * u ∈ A → u ∈ A := by
  have ha' : algebraMap R K a ≠ 0 := by
    intro h; apply ha; exact (IsFractionRing.injective R K) (by simpa using h)
  intro m
  induction m with
  | zero => intro u _ h; simpa using h
  | succ m ih =>
    intro u hau hbu
    apply ih u hau
    have h1 : algebraMap R K a * (algebraMap R K b ^ m * u) ∈ A := by
      have : algebraMap R K a * (algebraMap R K b ^ m * u) =
          algebraMap R K b ^ m * (algebraMap R K a * u) := by ring
      rw [this]; exact A.mul_mem (A.pow_mem (A.algebraMap_mem b) _) hau
    have h2 : algebraMap R K b * (algebraMap R K b ^ m * u) ∈ A := by
      have : algebraMap R K b * (algebraMap R K b ^ m * u) = algebraMap R K b ^ (m + 1) * u := by
        ring
      rw [this]; exact hbu
    obtain ⟨c, hc, hce⟩ := hreg _ h1 _ h2 (by ring)
    have : algebraMap R K b ^ m * u = c := mul_left_cancel₀ ha' hce
    rw [this]; exact hc

theorem step2 {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : R) (ha : a ≠ 0) (A : Subalgebra R K) (hreg : RegularPair a b A) (m : ℕ) :
    ∀ n : ℕ, ∀ x : K, algebraMap R K a ^ n * x ∈ A → algebraMap R K b ^ m * x ∈ A → x ∈ A := by
  intro n
  induction n with
  | zero => intro x h _; simpa using h
  | succ n ih =>
    intro x hax hbx
    apply ih x _ hbx
    apply step1 a b ha A hreg m
    · have : algebraMap R K a * (algebraMap R K a ^ n * x) = algebraMap R K a ^ (n + 1) * x := by
        ring
      rw [this]; exact hax
    · have : algebraMap R K b ^ m * (algebraMap R K a ^ n * x) =
          algebraMap R K a ^ n * (algebraMap R K b ^ m * x) := by ring
      rw [this]; exact A.mul_mem (A.pow_mem (A.algebraMap_mem a) _) hbx

theorem hullReg {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) : RegularPair a b (hull (K := K) a b) := by
  have ha' : algebraMap R K a ≠ 0 := by
    intro h; apply ha; exact (IsFractionRing.injective R K) (by simpa using h)
  have hb' : algebraMap R K b ≠ 0 := by
    intro h; apply hb; exact (IsFractionRing.injective R K) (by simpa using h)
  intro s hs t ht hst
  refine ⟨s / algebraMap R K a, ?_, by field_simp⟩
  obtain ⟨⟨n, r, hr⟩, -⟩ := hs
  obtain ⟨-, n', r', hr'⟩ := ht
  have he : s / algebraMap R K a = t / algebraMap R K b := by
    rw [div_eq_div_iff ha' hb']; linear_combination hst
  refine ⟨⟨n + 1, r, ?_⟩, n' + 1, r', ?_⟩
  · rw [← hr]; field_simp; ring
  · rw [he, ← hr']; field_simp; ring

theorem pinched_mul (f g : Polynomial (Polynomial ℚ)) (hf : IsPinched f) (hg : IsPinched g) :
    IsPinched (f * g) := by
  unfold IsPinched at *
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_mul]
  rw [Finset.Nat.antidiagonal_succ]
  simp [hf, hg]

def Bsub : Subring (Polynomial (Polynomial ℚ)) where
  carrier := {f | IsPinched f}
  mul_mem' := fun {f g} hf hg => pinched_mul f g hf hg
  one_mem' := by show IsPinched 1; simp [IsPinched, Polynomial.coeff_one]
  add_mem' := fun {f g} hf hg => by
    simp only [IsPinched, Set.mem_ofPred_eq] at *; simp [hf, hg]
  zero_mem' := by show IsPinched 0; simp [IsPinched]
  neg_mem' := fun {f} hf => by simp only [IsPinched, Set.mem_ofPred_eq] at *; simp [hf]

end OMA.S_mo_188460.Sol5

open OMA.S_mo_188460 OMA.S_mo_188460.Sol5 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_188460.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R K _ _ _ _ _ a b ha hb A
    constructor
    · rintro ⟨hle, hreg⟩
      apply le_antisymm hle
      intro x hx
      obtain ⟨⟨n, r, hr⟩, m, r', hr'⟩ := hx
      exact step2 a b ha A hreg m n x (by rw [hr]; exact A.algebraMap_mem r)
        (by rw [hr']; exact A.algebraMap_mem r')
    · rintro rfl
      exact ⟨le_rfl, hullReg a b ha hb⟩
  · intro R K _ _ _ _ _ a b ha hb x
    constructor
    · constructor
      · rintro ⟨n, y, ⟨⟨m, r, hr⟩, -⟩, hy⟩
        exact ⟨m + n, r, by rw [← hr, ← hy]; ring⟩
      · rintro ⟨n, r, hr⟩
        exact ⟨n, _, ⟨⟨0, r, by simp [hr]⟩, 0, r, by simp [hr]⟩, hr⟩
    · constructor
      · rintro ⟨n, y, ⟨-, m, r, hr⟩, hy⟩
        exact ⟨m + n, r, by rw [← hr, ← hy]; ring⟩
      · rintro ⟨n, r, hr⟩
        exact ⟨n, _, ⟨⟨0, r, by simp [hr]⟩, 0, r, by simp [hr]⟩, hr⟩
  · refine ⟨Bsub, fun f => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show IsPinched X; simp [IsPinched]
    · show IsPinched (C (X ^ 2)); simp only [IsPinched, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]; norm_num
    · refine ⟨X * C X, ?_, C (X ^ 3), ?_, ?_, ?_⟩
      · show IsPinched (X * C X); simp [IsPinched]
      · show IsPinched (C (X ^ 3)); simp only [IsPinched, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]; norm_num
      · rw [show (X : Polynomial ℚ) ^ 3 = X ^ 2 * X by ring, C_mul]; ring
      · rintro ⟨c, hc, hce⟩
        have : c = C X := (mul_left_cancel₀ Polynomial.X_ne_zero hce).symm
        subst this
        have h : IsPinched (C (X : Polynomial ℚ)) := hc
        simp [IsPinched] at h
    · intro s t h
      have hX : Prime (X : Polynomial (Polynomial ℚ)) := Polynomial.prime_X
      have hd : (X : Polynomial (Polynomial ℚ)) ∣ C (X ^ 2) * s := ⟨t, h⟩
      rcases hX.dvd_or_dvd hd with h1 | h1
      · exfalso
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at h1
        exact pow_ne_zero 2 Polynomial.X_ne_zero h1
      · exact h1
    · intro f
      set c := (f.coeff 0).coeff 1
      refine ⟨f - C (C c * X), ?_, C (C c), ?_, ?_⟩
      · show IsPinched _; simp [IsPinched, c]
      · show IsPinched _; simp [IsPinched]
      · rw [← C_mul]; ring_nf
    · intro f
      constructor
      · show IsPinched _; simp [IsPinched]
      · show IsPinched _; simp only [IsPinched, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']; norm_num
