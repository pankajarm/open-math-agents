import OMAStatements.S_mo_420098
import Mathlib

open Polynomial OMA.S_mo_420098

theorem OMA.memSyz (S : Type) [CommRing S] (v : Fin 3 → Biv S) :
    v ∈ syz S ↔ C (X ^ 2) * v 0 + X * (C (2 * X) * v 1) + X ^ 2 * v 2 = 0 := by
  unfold syz row
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul]
  constructor
  · intro h
    rw [← h]
    simp only [C_mul, C_pow, map_ofNat]
    ring
  · intro h
    rw [← h]
    simp only [C_mul, C_pow, map_ofNat]
    ring

theorem OMA.outer (S : Type) [CommRing S] (v : Fin 3 → Biv S) (hv : v ∈ syz S) :
    X ^ 2 * (v 0).coeff 0 = 0 ∧ X ^ 2 * (v 0).coeff 1 + 2 * X * (v 1).coeff 0 = 0 := by
  rw [OMA.memSyz] at hv
  have e0 := congrArg (fun p => p.coeff 0) hv
  have e1 := congrArg (fun p => p.coeff 1) hv
  have a1 : (X * (C (2 * X) * v 1)).coeff 1 = (C (2 * X) * v 1).coeff 0 := coeff_X_mul _ 0
  simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_pow_mul', coeff_zero, a1] at e0 e1
  simp at e0 e1
  exact ⟨e0, e1⟩

theorem OMA.factsZ (v : Fin 3 → Biv ℤ) (hv : v ∈ syz ℤ) :
    ((v 1).coeff 0).coeff 0 = 0 ∧ ((v 0).coeff 0).coeff 0 = 0 ∧
    ((v 0).coeff 1).coeff 0 = -2 * ((v 1).coeff 0).coeff 1 := by
  obtain ⟨e0, e1⟩ := OMA.outer ℤ v hv
  have h0 := congrArg (fun p => p.coeff 2) e0
  have h1 := congrArg (fun p => p.coeff 1) e1
  have h2 := congrArg (fun p => p.coeff 2) e1
  have a1 : ∀ q : Polynomial ℤ, (2 * X * q).coeff 1 = 2 * q.coeff 0 := by
    intro q; rw [mul_assoc, show (2 : Polynomial ℤ) = C 2 from rfl, coeff_C_mul]; exact congrArg _ (coeff_X_mul q 0)
  have a2 : ∀ q : Polynomial ℤ, (2 * X * q).coeff 2 = 2 * q.coeff 1 := by
    intro q; rw [mul_assoc, show (2 : Polynomial ℤ) = C 2 from rfl, coeff_C_mul]; exact congrArg _ (coeff_X_mul q 1)
  simp only [coeff_add, coeff_X_pow_mul', a1, a2, coeff_zero] at h0 h1 h2
  simp at h0 h1 h2
  exact ⟨h1, h0, by linarith⟩

theorem OMA.coeffTwo (S : Type) [CommRing S] (p q : Polynomial S) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]
  ring

theorem OMA.linZ (u w : Fin 3 → Biv ℤ) (hu : u ∈ syz ℤ) (hw : w ∈ syz ℤ) (a b : Biv ℤ)
    (v : Fin 3 → Biv ℤ) (hv : a • u + b • w = v) :
    ((v 1).coeff 0).coeff 1 = (a.coeff 0).coeff 0 * ((u 1).coeff 0).coeff 1
      + (b.coeff 0).coeff 0 * ((w 1).coeff 0).coeff 1 ∧
    ((v 1).coeff 1).coeff 0 = (a.coeff 0).coeff 0 * ((u 1).coeff 1).coeff 0
      + (b.coeff 0).coeff 0 * ((w 1).coeff 1).coeff 0 ∧
    ∃ k : ℤ, ((v 0).coeff 2).coeff 0 = (a.coeff 0).coeff 0 * ((u 0).coeff 2).coeff 0
      + (b.coeff 0).coeff 0 * ((w 0).coeff 2).coeff 0 + 2 * k := by
  obtain ⟨u1, u2, u3⟩ := OMA.factsZ u hu
  obtain ⟨w1, w2, w3⟩ := OMA.factsZ w hw
  subst hv
  refine ⟨?_, ?_, ⟨-((a.coeff 1).coeff 0 * ((u 1).coeff 0).coeff 1)
    - (b.coeff 1).coeff 0 * ((w 1).coeff 0).coeff 1, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_add, mul_coeff_zero, mul_coeff_one,
      u1, w1]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_add, mul_coeff_zero, mul_coeff_one,
      u1, w1]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_add, mul_coeff_zero,
      OMA.coeffTwo, u2, w2, u3, w3]
    ring

theorem OMA.det3 {R : Type} [CommRing R] (a1 b1 a2 b2 a3 b3 U1 U2 U3 W1 W2 W3 : R) :
    (a1 * U1 + b1 * W1) * ((a2 * U2 + b2 * W2) * (a3 * U3 + b3 * W3)
        - (a2 * U3 + b2 * W3) * (a3 * U2 + b3 * W2))
      - (a1 * U2 + b1 * W2) * ((a2 * U1 + b2 * W1) * (a3 * U3 + b3 * W3)
        - (a2 * U3 + b2 * W3) * (a3 * U1 + b3 * W1))
      + (a1 * U3 + b1 * W3) * ((a2 * U1 + b2 * W1) * (a3 * U2 + b3 * W2)
        - (a2 * U2 + b2 * W2) * (a3 * U1 + b3 * W1)) = 0 := by
  ring

theorem OMA.partZ : ¬ ∃ u w : Fin 3 → Biv ℤ, Submodule.span (Biv ℤ) {u, w} = syz ℤ := by
  rintro ⟨u, w, h⟩
  have hu : u ∈ syz ℤ := h ▸ Submodule.subset_span (by simp)
  have hw : w ∈ syz ℤ := h ▸ Submodule.subset_span (by simp)
  have m1 : (![2 * X, -C (X : Polynomial ℤ), 0] : Fin 3 → Biv ℤ) ∈ syz ℤ := by
    rw [OMA.memSyz]; simp [map_ofNat]; ring
  have m2 : (![0, X, -(2 * C X)] : Fin 3 → Biv ℤ) ∈ syz ℤ := by
    rw [OMA.memSyz]; simp [map_ofNat]; ring
  have m3 : (![X ^ 2, 0, -(C X ^ 2)] : Fin 3 → Biv ℤ) ∈ syz ℤ := by
    rw [OMA.memSyz]; simp [map_ofNat]; ring
  rw [← h, Submodule.mem_span_pair] at m1 m2 m3
  obtain ⟨a1, b1, e1⟩ := m1
  obtain ⟨a2, b2, e2⟩ := m2
  obtain ⟨a3, b3, e3⟩ := m3
  obtain ⟨p1, p2, k1, p3⟩ := OMA.linZ u w hu hw a1 b1 _ e1
  obtain ⟨q1, q2, k2, q3⟩ := OMA.linZ u w hu hw a2 b2 _ e2
  obtain ⟨r1, r2, k3, r3⟩ := OMA.linZ u w hu hw a3 b3 _ e3
  simp [coeff_X] at p1 p2 p3 q1 q2 q3 r1 r2 r3
  have d := OMA.det3 ((a1.coeff 0).coeff 0) ((b1.coeff 0).coeff 0) ((a2.coeff 0).coeff 0)
    ((b2.coeff 0).coeff 0) ((a3.coeff 0).coeff 0) ((b3.coeff 0).coeff 0)
    (((u 1).coeff 0).coeff 1) (((u 1).coeff 1).coeff 0) (((u 0).coeff 2).coeff 0)
    (((w 1).coeff 0).coeff 1) (((w 1).coeff 1).coeff 0) (((w 0).coeff 2).coeff 0)
  have p3' : (a1.coeff 0).coeff 0 * ((u 0).coeff 2).coeff 0
      + (b1.coeff 0).coeff 0 * ((w 0).coeff 2).coeff 0 = -2 * k1 := by linarith
  have q3' : (a2.coeff 0).coeff 0 * ((u 0).coeff 2).coeff 0
      + (b2.coeff 0).coeff 0 * ((w 0).coeff 2).coeff 0 = -2 * k2 := by linarith
  have r3' : (a3.coeff 0).coeff 0 * ((u 0).coeff 2).coeff 0
      + (b3.coeff 0).coeff 0 * ((w 0).coeff 2).coeff 0 = 1 - 2 * k3 := by linarith
  rw [← p1, ← p2, ← q1, ← q2, ← r1, ← r2, p3', q3', r3'] at d
  ring_nf at d
  omega

theorem OMA.partQ : ∃ u w : Fin 3 → Biv ℚ, Submodule.span (Biv ℚ) {u, w} = syz ℚ := by
  refine ⟨![2 * X, -C (X : Polynomial ℚ), 0], ![0, X, -(2 * C X)], le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · rw [SetLike.mem_coe, OMA.memSyz]; simp [map_ofNat]; ring
    · rw [SetLike.mem_coe, OMA.memSyz]; simp [map_ofNat]; ring
  · intro v hv
    obtain ⟨e0, -⟩ := OMA.outer ℚ v hv
    have f0 : (v 0).coeff 0 = 0 := by simpa using e0
    obtain ⟨f1, hf1⟩ := Polynomial.X_dvd_iff.mpr f0
    rw [OMA.memSyz] at hv
    have hv' : C X ^ 2 * v 0 + 2 * C X * X * v 1 + X ^ 2 * v 2 = 0 := by
      rw [← hv]; simp [map_ofNat]; ring
    have pr : Prime (C (X : Polynomial ℚ)) := Polynomial.prime_C_iff.mpr Polynomial.prime_X
    have dv : C (X : Polynomial ℚ) ∣ X ^ 2 * v 2 :=
      ⟨-(C X * v 0 + 2 * X * v 1), by linear_combination hv'⟩
    rcases pr.dvd_or_dvd dv with h | h
    · exfalso
      have h1 := pr.dvd_of_dvd_pow h
      rw [Polynomial.C_dvd_iff_dvd_coeff] at h1
      have h2 := h1 1
      rw [coeff_X_one] at h2
      exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h2)
    · obtain ⟨h1, hh1⟩ := h
      have K : C X * f1 + 2 * v 1 + X * h1 = 0 := by
        have h3 : (C X * X) * (C X * f1 + 2 * v 1 + X * h1) = 0 := by
          rw [hf1, hh1] at hv'; linear_combination hv'
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (C_ne_zero.mpr X_ne_zero) X_ne_zero)
        · exact h
      have c2 : (C (C (2⁻¹ : ℚ)) : Biv ℚ) * 2 = 1 := by
        have h4 : (C (C (2⁻¹ : ℚ)) : Biv ℚ) * C (C 2) = 1 := by
          rw [← C_mul, ← C_mul]; norm_num
        simpa [map_ofNat] using h4
      rw [Submodule.mem_span_pair]
      refine ⟨C (C (2⁻¹ : ℚ)) * f1, -(C (C (2⁻¹ : ℚ)) * h1), ?_⟩
      funext i
      fin_cases i
      · simp [hf1]; linear_combination (X * f1) * c2
      · simp; linear_combination (-(C (C (2⁻¹ : ℚ)))) * K + (v 1) * c2
      · simp [hh1]; linear_combination (C X * h1) * c2

theorem OMA.factsI (p : Biv ℚ) (hp : p ∈ Ideal.span (Set.range (row ℚ))) :
    (p.coeff 0).coeff 0 = 0 ∧ (p.coeff 0).coeff 1 = 0 ∧ (p.coeff 1).coeff 0 = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have r0 : row ℚ 0 = C (X ^ 2) := by simp [row]
    have r1 : row ℚ 1 = C (2 * X) * X := by simp [row, map_ofNat]
    have r2 : row ℚ 2 = X ^ 2 := by simp [row]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [r0]; simp [-map_pow, coeff_C, coeff_X_pow]
    · rw [r1]
      simp only [coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, mul_one, coeff_zero]
      simp
    · rw [r2]; simp [coeff_X_pow]
  | zero => simp
  | add x y _ _ hx hy =>
    obtain ⟨x1, x2, x3⟩ := hx
    obtain ⟨y1, y2, y3⟩ := hy
    simp [x1, x2, x3, y1, y2, y3]
  | smul a x _ hx =>
    obtain ⟨x1, x2, x3⟩ := hx
    simp [mul_coeff_zero, mul_coeff_one, x1, x2, x3]

theorem OMA.linQ (p q : Biv ℚ) (hp : p ∈ Ideal.span (Set.range (row ℚ)))
    (hq : q ∈ Ideal.span (Set.range (row ℚ))) (a b v : Biv ℚ) (hv : a * p + b * q = v) :
    (v.coeff 0).coeff 2 = (a.coeff 0).coeff 0 * (p.coeff 0).coeff 2
      + (b.coeff 0).coeff 0 * (q.coeff 0).coeff 2 ∧
    (v.coeff 1).coeff 1 = (a.coeff 0).coeff 0 * (p.coeff 1).coeff 1
      + (b.coeff 0).coeff 0 * (q.coeff 1).coeff 1 ∧
    (v.coeff 2).coeff 0 = (a.coeff 0).coeff 0 * (p.coeff 2).coeff 0
      + (b.coeff 0).coeff 0 * (q.coeff 2).coeff 0 := by
  obtain ⟨p1, p2, p3⟩ := OMA.factsI p hp
  obtain ⟨q1, q2, q3⟩ := OMA.factsI q hq
  subst hv
  refine ⟨?_, ?_, ?_⟩
  · simp only [coeff_add, mul_coeff_zero, OMA.coeffTwo, p1, p2, q1, q2]
    ring
  · simp only [coeff_add, mul_coeff_one, p1, p2, p3, q1, q2, q3]
    ring
  · simp only [coeff_add, mul_coeff_zero, OMA.coeffTwo, p1, p3, q1, q3]
    ring

theorem OMA.partI : ¬ ∃ p q : Biv ℚ, Ideal.span {p, q} = Ideal.span (Set.range (row ℚ)) := by
  rintro ⟨p, q, h⟩
  have hp : p ∈ Ideal.span (Set.range (row ℚ)) := h ▸ Ideal.subset_span (by simp)
  have hq : q ∈ Ideal.span (Set.range (row ℚ)) := h ▸ Ideal.subset_span (by simp)
  have m1 : row ℚ 0 ∈ Ideal.span {p, q} := h ▸ Ideal.subset_span ⟨0, rfl⟩
  have m2 : row ℚ 1 ∈ Ideal.span {p, q} := h ▸ Ideal.subset_span ⟨1, rfl⟩
  have m3 : row ℚ 2 ∈ Ideal.span {p, q} := h ▸ Ideal.subset_span ⟨2, rfl⟩
  rw [Ideal.mem_span_pair] at m1 m2 m3
  obtain ⟨a1, b1, e1⟩ := m1
  obtain ⟨a2, b2, e2⟩ := m2
  obtain ⟨a3, b3, e3⟩ := m3
  obtain ⟨p1, p2, p3⟩ := OMA.linQ p q hp hq a1 b1 _ e1
  obtain ⟨q1, q2, q3⟩ := OMA.linQ p q hp hq a2 b2 _ e2
  obtain ⟨r1, r2, r3⟩ := OMA.linQ p q hp hq a3 b3 _ e3
  have r0 : row ℚ 0 = C (X ^ 2) := by simp [row]
  rw [r0] at p1 p2 p3
  simp [-map_pow, coeff_C, coeff_X_pow] at p1 p2 p3
  simp [row, coeff_X] at q1 q2 q3 r1 r2 r3
  have d := OMA.det3 ((a1.coeff 0).coeff 0) ((b1.coeff 0).coeff 0) ((a2.coeff 0).coeff 0)
    ((b2.coeff 0).coeff 0) ((a3.coeff 0).coeff 0) ((b3.coeff 0).coeff 0)
    ((p.coeff 0).coeff 2) ((p.coeff 1).coeff 1) ((p.coeff 2).coeff 0)
    ((q.coeff 0).coeff 2) ((q.coeff 1).coeff 1) ((q.coeff 2).coeff 0)
  rw [← p1, ← p2, ← p3, ← q1, ← q2, ← q3, ← r1, ← r2, ← r3] at d
  norm_num at d

theorem OMA.solution : type_of% @OMA.S_mo_420098.main :=
  ⟨OMA.partI, OMA.partQ, OMA.partZ⟩
