import OMAStatements.S_arxiv_2409_09793_c2

open OMA.S_arxiv_2409_09793_c2 Complex

namespace OMA.S_arxiv_2409_09793_c2.Proof

/-! ### Part 1: Exponential helpers and parent theorem (`r = 2, 3`) -/

private noncomputable def th (N : ℕ) (t : ℤ) : ℝ := t * Real.pi / N

private noncomputable def E (N : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (2 * (th N t : ℂ) * Complex.I)

private theorem q1 (N : ℕ) (s t : ℤ) : th N (s + t) = th N s + th N t := by
  unfold th; push_cast; ring

private theorem q2 (N : ℕ) (s t : ℤ) : E N (s + t) = E N s * E N t := by
  unfold E
  rw [← Complex.exp_add, q1]
  congr 1
  push_cast
  ring

private theorem q3 (N : ℕ) (n : ℕ) : ω N ^ n = E N n := by
  unfold ω E th
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem E_zero (N : ℕ) : E N 0 = 1 := by
  unfold E th
  simp

private theorem E_mul_nat (N : ℕ) (t : ℤ) (k : ℕ) : E N t ^ k = E N (k * t) := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← q2]
    congr 1
    push_cast
    ring

private theorem E_eq_one_of_dvd (N : ℕ) (hN : 0 < N) (t : ℤ) (hdvd : (N : ℤ) ∣ t) :
    E N t = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  unfold E th
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have harg : 2 * ((((N : ℤ) * k : ℤ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hN']
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem star_E (N : ℕ) (t : ℤ) : star (E N t) = E N (-t) := by
  rw [Complex.star_def]
  unfold E th
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem q4 (N : ℕ) (t : ℤ) :
    E N t - 1 = 2 * Complex.I * (Real.sin (th N t) : ℂ) * Complex.exp ((th N t : ℂ) * Complex.I) := by
  unfold E
  rw [Complex.ofReal_sin, Complex.sin]
  set z : ℂ := (th N t : ℂ)
  have h1 : Complex.exp (2 * z * Complex.I) = Complex.exp (z * Complex.I) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-z * Complex.I) * Complex.exp (z * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  linear_combination (-(Complex.I ^ 2)) * h2 + (Complex.exp (z * Complex.I) ^ 2 - 1) * Complex.I_sq

private theorem q5 (N : ℕ) (hN : 0 < N) (t : ℤ) (h : ¬ (N : ℤ) ∣ t) : Real.sin (th N t) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  apply h
  refine ⟨n, ?_⟩
  unfold th at hn
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (t : ℝ) = N * n := by
    field_simp at hn
    nlinarith [Real.pi_pos, hn]
  exact_mod_cast this

private theorem E_sub_one_ne_zero (N : ℕ) (hN : 0 < N) (t : ℤ) (h : ¬ (N : ℤ) ∣ t) :
    E N t - 1 ≠ 0 := by
  rw [q4]
  have hs := q5 N hN t h
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero h2 (by exact_mod_cast hs)) (Complex.exp_ne_zero _)

private theorem q6 (N : ℕ) (hsq : Squarefree N) (p : ℤ) (hp : p ≠ 0) (hlt : p.natAbs < N) :
    ¬ (N : ℤ) ∣ p ^ 2 := by
  intro h
  rw [Int.natCast_dvd, Int.natAbs_pow] at h
  have := (Squarefree.dvd_pow_iff_dvd hsq (by norm_num : (2 : ℕ) ≠ 0)).1 h
  have hpos : 0 < p.natAbs := Int.natAbs_pos.2 hp
  have := Nat.le_of_dvd hpos this
  omega

private theorem q7 (N : ℕ) (t : ℤ) : E N t ≠ 0 := Complex.exp_ne_zero _

private theorem q8 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (p : ℤ) (hp : p ≠ 0)
    (hlt : p.natAbs < N) : E N (p ^ 2) - 1 ≠ 0 :=
  E_sub_one_ne_zero N hN (p ^ 2) (q6 N hsq p hp hlt)

private theorem q9 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (x y : ℕ) (hx : x < N) (hy : y < N)
    (hxy : x ≠ y) :
    E N (x * x) * E N (y * y) - E N (x * y) * E N (y * x) ≠ 0 := by
  have key : E N (x * x) * E N (y * y) - E N (x * y) * E N (y * x) =
      E N (2 * x * y) * (E N (((y : ℤ) - x) ^ 2) - 1) := by
    rw [← q2, ← q2, mul_sub, ← q2, mul_one]
    congr 2 <;> ring
  rw [key]
  refine mul_ne_zero (q7 _ _) (q8 N hN hsq _ ?_ ?_)
  · omega
  · omega

private theorem q10 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (x y z : ℕ) (hx : x < N) (hy : y < N)
    (hz : z < N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    E N (x * x) * E N (y * y) * E N (z * z) - E N (x * x) * E N (y * z) * E N (z * y) -
      E N (x * y) * E N (y * x) * E N (z * z) + E N (x * y) * E N (y * z) * E N (z * x) +
      E N (x * z) * E N (y * x) * E N (z * y) - E N (x * z) * E N (y * y) * E N (z * x) ≠ 0 := by
  set p : ℤ := (y : ℤ) - x
  set q : ℤ := (z : ℤ) - x
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hpq0 : p - q ≠ 0 := by omega
  have hpl : p.natAbs < N := by omega
  have hql : q.natAbs < N := by omega
  have hpql : (p - q).natAbs < N := by omega
  set A : ℤ := (x : ℤ) * (2 * y + 2 * z - x)
  have key : E N (x * x) * E N (y * y) * E N (z * z) - E N (x * x) * E N (y * z) * E N (z * y) -
      E N (x * y) * E N (y * x) * E N (z * z) + E N (x * y) * E N (y * z) * E N (z * x) +
      E N (x * z) * E N (y * x) * E N (z * y) - E N (x * z) * E N (y * y) * E N (z * x) =
      E N A * ((E N (p ^ 2) - 1) * (E N (q ^ 2) - 1) - (E N (p * q) - 1) ^ 2) := by
    have e1 : E N (x * x) * E N (y * y) * E N (z * z) = E N A * E N (p ^ 2) * E N (q ^ 2) := by
      rw [← q2, ← q2, ← q2, ← q2]; congr 1; ring
    have e2 : E N (x * x) * E N (y * z) * E N (z * y) = E N A * E N (p * q) * E N (p * q) := by
      rw [← q2, ← q2, ← q2, ← q2]; congr 1; ring
    have e3 : E N (x * y) * E N (y * x) * E N (z * z) = E N A * E N (q ^ 2) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e4 : E N (x * y) * E N (y * z) * E N (z * x) = E N A * E N (p * q) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e5 : E N (x * z) * E N (y * x) * E N (z * y) = E N A * E N (p * q) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e6 : E N (x * z) * E N (y * y) * E N (z * x) = E N A * E N (p ^ 2) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    rw [e1, e2, e3, e4, e5, e6]
    ring
  rw [key]
  refine mul_ne_zero (q7 _ _) ?_
  intro hD
  rw [q4, q4, q4] at hD
  set sP := Real.sin (th N (p ^ 2))
  set sQ := Real.sin (th N (q ^ 2))
  set sR := Real.sin (th N (p * q))
  have hthm : th N (p ^ 2) + th N (q ^ 2) = 2 * th N (p * q) + th N ((p - q) ^ 2) := by
    unfold th; push_cast; ring
  set eP := Complex.exp ((th N (p ^ 2) : ℂ) * Complex.I)
  set eQ := Complex.exp ((th N (q ^ 2) : ℂ) * Complex.I)
  set eR := Complex.exp ((th N (p * q) : ℂ) * Complex.I)
  set em := Complex.exp ((th N ((p - q) ^ 2) : ℂ) * Complex.I)
  have hexp : eP * eQ = eR ^ 2 * em := by
    have l : eP * eQ = Complex.exp (((th N (p ^ 2) + th N (q ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have r : eR ^ 2 * em =
        Complex.exp (((2 * th N (p * q) + th N ((p - q) ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [pow_two eR, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [l, r, hthm]
  have hD' : eR ^ 2 * (((sP * sQ : ℝ) : ℂ) * em - ((sR ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination (-1 / 4 : ℂ) * hD - (sP : ℂ) * sQ * hexp +
      ((sP : ℂ) * sQ * eP * eQ - (sR : ℂ) ^ 2 * eR ^ 2) * Complex.I_sq
  have h3 : Complex.ofReal (sP * sQ) * em = Complex.ofReal (sR ^ 2) := by
    have := (mul_eq_zero.1 hD').resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
    push_cast at this ⊢
    linear_combination this
  have h4 := congrArg Complex.im h3
  rw [Complex.im_ofReal_mul, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im] at h4
  have h4' : (sP = 0 ∨ sQ = 0) ∨ Real.sin (th N ((p - q) ^ 2)) = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact Or.inl (mul_eq_zero.1 h)
    · exact Or.inr h
  have hsP : sP ≠ 0 := q5 N hN _ (q6 N hsq p hp0 hpl)
  have hsQ : sQ ≠ 0 := q5 N hN _ (q6 N hsq q hq0 hql)
  have hsm := q5 N hN _ (q6 N hsq (p - q) hpq0 hpql)
  rcases h4' with (h | h) | h
  · exact hsP h
  · exact hsQ h
  · exact hsm h

private theorem part1 :
    ∀ N : ℕ, 4 ≤ N → Squarefree N → ∀ K : Finset (Fin N),
      (K.card = 2 ∨ K.card = 3) → (fourierPrincipal N K).det ≠ 0 := by
  intro N hN4 hsq K hK
  have hN : 0 < N := by omega
  have hval : ∀ (i j : K), (fourierPrincipal N K) i j =
      E N ((((i : Fin N) : ℕ) : ℤ) * (((j : Fin N) : ℕ) : ℤ)) := by
    intro i j
    unfold fourierPrincipal
    rw [Matrix.of_apply, q3]
    push_cast; rfl
  have hinj : ∀ (i j : K), i ≠ j → ((i : Fin N) : ℕ) ≠ ((j : Fin N) : ℕ) := by
    intro i j hij h
    exact hij (Subtype.ext (Fin.ext h))
  rcases hK with h2 | h3
  · let e := (K.orderIsoOfFin h2).toEquiv
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hval]
    have h01 : e 0 ≠ e 1 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    exact q9 N hN hsq _ _ ((e 0 : Fin N).isLt) ((e 1 : Fin N).isLt) (hinj _ _ h01)
  · let e := (K.orderIsoOfFin h3).toEquiv
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hval]
    have h01 : e 0 ≠ e 1 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have h02 : e 0 ≠ e 2 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have h12 : e 1 ≠ e 2 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    exact q10 N hN hsq _ _ _ ((e 0 : Fin N).isLt) ((e 1 : Fin N).isLt) ((e 2 : Fin N).isLt)
      (hinj _ _ h01) (hinj _ _ h02) (hinj _ _ h12)

/-! ### Part 2: Disproof of the headline conjecture at `N = 210` (`29 × 29` singular minor) -/

private theorem squarefree_210 : Squarefree (210 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hle : p * p ≤ 210 := Nat.le_of_dvd (by decide) hdiv
  have hplt : p ≤ 14 := by nlinarith
  interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hdiv (by decide)

private def crtFin (t : Fin 2 × Fin 3 × Fin 5 × Fin 7) : Fin 210 :=
  ⟨(105 * t.1.1 + 70 * t.2.1.1 + 126 * t.2.2.1.1 + 120 * t.2.2.2.1) % 210,
    Nat.mod_lt _ (by decide)⟩

private theorem crtFin_injective : Function.Injective crtFin := by
  rintro ⟨⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a5, ha5⟩, ⟨a7, ha7⟩⟩
    ⟨⟨b2, hb2⟩, ⟨b3, hb3⟩, ⟨b5, hb5⟩, ⟨b7, hb7⟩⟩ h
  have hv : (105 * a2 + 70 * a3 + 126 * a5 + 120 * a7) % 210 =
      (105 * b2 + 70 * b3 + 126 * b5 + 120 * b7) % 210 := congrArg Fin.val h
  have h2 : a2 = b2 := by omega
  have h3 : a3 = b3 := by omega
  have h5 : a5 = b5 := by omega
  have h7 : a7 = b7 := by omega
  subst h2; subst h3; subst h5; subst h7; rfl

private def S2_0 : Finset (Fin 2) := {0}
private def S2_1 : Finset (Fin 2) := {1}
private def S3_0 : Finset (Fin 3) := {0}
private def S3_1 : Finset (Fin 3) := {1, 2}
private def S5_0 : Finset (Fin 5) := {0}
private def S5_1 : Finset (Fin 5) := {1, 2, 3, 4}
private def S7_0 : Finset (Fin 7) := {0}
private def S7_1 : Finset (Fin 7) := {1, 2, 4}
private def S7_2 : Finset (Fin 7) := {3, 5, 6}

private def T0 : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7) := S2_0 ×ˢ S3_0 ×ˢ S5_0 ×ˢ S7_0
private def T1 : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7) := S2_0 ×ˢ S3_0 ×ˢ S5_1 ×ˢ S7_0
private def T2 : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7) := S2_1 ×ˢ S3_0 ×ˢ S5_1 ×ˢ S7_1
private def T3 : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7) := S2_0 ×ˢ S3_1 ×ˢ S5_0 ×ˢ S7_2
private def T4 : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7) := S2_1 ×ˢ S3_1 ×ˢ S5_0 ×ˢ S7_2

private def B0 : Finset (Fin 210) := T0.image crtFin
private def B1 : Finset (Fin 210) := T1.image crtFin
private def B2 : Finset (Fin 210) := T2.image crtFin
private def B3 : Finset (Fin 210) := T3.image crtFin
private def B4 : Finset (Fin 210) := T4.image crtFin

private def K210 : Finset (Fin 210) := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4

private theorem disjoint_image_crtFin {U V : Finset (Fin 2 × Fin 3 × Fin 5 × Fin 7)}
    (h : Disjoint U V) : Disjoint (U.image crtFin) (V.image crtFin) := by
  rw [Finset.disjoint_left]
  intro x hxU hxV
  rcases Finset.mem_image.1 hxU with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.1 hxV with ⟨v, hv, hvu⟩
  have huv : v = u := crtFin_injective hvu
  subst huv
  exact Finset.disjoint_left.1 h hu hv

private theorem d01 : Disjoint B0 B1 := disjoint_image_crtFin (by decide)
private theorem d02 : Disjoint B0 B2 := disjoint_image_crtFin (by decide)
private theorem d03 : Disjoint B0 B3 := disjoint_image_crtFin (by decide)
private theorem d04 : Disjoint B0 B4 := disjoint_image_crtFin (by decide)
private theorem d12 : Disjoint B1 B2 := disjoint_image_crtFin (by decide)
private theorem d13 : Disjoint B1 B3 := disjoint_image_crtFin (by decide)
private theorem d14 : Disjoint B1 B4 := disjoint_image_crtFin (by decide)
private theorem d23 : Disjoint B2 B3 := disjoint_image_crtFin (by decide)
private theorem d24 : Disjoint B2 B4 := disjoint_image_crtFin (by decide)
private theorem d34 : Disjoint B3 B4 := disjoint_image_crtFin (by decide)

private theorem K210_card : K210.card = 29 := by
  have c0 : B0.card = 1 := by
    rw [B0, Finset.card_image_of_injective _ crtFin_injective]; decide
  have c1 : B1.card = 4 := by
    rw [B1, Finset.card_image_of_injective _ crtFin_injective]; decide
  have c2 : B2.card = 12 := by
    rw [B2, Finset.card_image_of_injective _ crtFin_injective]; decide
  have c3 : B3.card = 6 := by
    rw [B3, Finset.card_image_of_injective _ crtFin_injective]; decide
  have c4 : B4.card = 6 := by
    rw [B4, Finset.card_image_of_injective _ crtFin_injective]; decide
  have h012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_union_left.2 ⟨d02, d12⟩
  have h0123 : Disjoint (B0 ∪ B1 ∪ B2) B3 :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩
  have h01234 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4 :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d04, d14⟩, d24⟩, d34⟩
  rw [K210, Finset.card_union_of_disjoint h01234, Finset.card_union_of_disjoint h0123,
    Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint d01, c0, c1, c2, c3, c4]

private noncomputable def w2 : ℂ := E 210 105
private noncomputable def w3 : ℂ := E 210 70
private noncomputable def w5 : ℂ := E 210 126
private noncomputable def w7 : ℂ := E 210 30
private noncomputable def gaussA : ℂ := w7 + w7 ^ 2 + w7 ^ 4

private theorem w2_eq : w2 = -1 := by
  unfold w2 E th
  have harg : 2 * (((105 : ℤ) * Real.pi / (210 : ℕ) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

private theorem w3_pow : w3 ^ 3 = 1 := by
  rw [w3, E_mul_nat]
  exact E_eq_one_of_dvd 210 (by decide) _ (by decide)

private theorem w3_sum : 1 + w3 + w3 ^ 2 = 0 := by
  have hne : w3 - 1 ≠ 0 := E_sub_one_ne_zero 210 (by decide) 70 (by decide)
  have hmul : (w3 - 1) * (1 + w3 + w3 ^ 2) = 0 := by
    linear_combination w3_pow
  exact (mul_eq_zero.1 hmul).resolve_left hne

private theorem w5_pow : w5 ^ 5 = 1 := by
  rw [w5, E_mul_nat]
  exact E_eq_one_of_dvd 210 (by decide) _ (by decide)

private theorem w5_sum : 1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4 = 0 := by
  have hne : w5 - 1 ≠ 0 := E_sub_one_ne_zero 210 (by decide) 126 (by decide)
  have hmul : (w5 - 1) * (1 + w5 + w5 ^ 2 + w5 ^ 3 + w5 ^ 4) = 0 := by
    linear_combination w5_pow
  exact (mul_eq_zero.1 hmul).resolve_left hne

private theorem w7_pow : w7 ^ 7 = 1 := by
  rw [w7, E_mul_nat]
  exact E_eq_one_of_dvd 210 (by decide) _ (by decide)

private theorem w7_sum : 1 + w7 + w7 ^ 2 + w7 ^ 3 + w7 ^ 4 + w7 ^ 5 + w7 ^ 6 = 0 := by
  have hne : w7 - 1 ≠ 0 := E_sub_one_ne_zero 210 (by decide) 30 (by decide)
  have hmul : (w7 - 1) * (1 + w7 + w7 ^ 2 + w7 ^ 3 + w7 ^ 4 + w7 ^ 5 + w7 ^ 6) = 0 := by
    linear_combination w7_pow
  exact (mul_eq_zero.1 hmul).resolve_left hne

private theorem gaussA_sq : gaussA ^ 2 + gaussA + 2 = 0 := by
  unfold gaussA
  linear_combination 2 * w7_sum + w7 * w7_pow

private theorem E210_eq_of_mod_eq {m k : ℕ} (h : m % 210 = k % 210) :
    E 210 m = E 210 k := by
  have hdvd : (210 : ℤ) ∣ ((m : ℤ) - k) := by omega
  have h1 : E 210 ((m : ℤ) - k) = 1 := E_eq_one_of_dvd 210 (by decide) _ hdvd
  have h2 : E 210 m = E 210 ((m : ℤ) - k) * E 210 k := by
    rw [← q2]; congr 1; ring
  rw [h2, h1, one_mul]

private theorem E210_crt_mul (x y : Fin 2 × Fin 3 × Fin 5 × Fin 7) :
    ω 210 ^ ((crtFin x).1 * (crtFin y).1) =
      w2 ^ (x.1.1 * y.1.1) * w3 ^ (x.2.1.1 * y.2.1.1) *
        w5 ^ (x.2.2.1.1 * y.2.2.1.1) * (w7 ^ 4) ^ (x.2.2.2.1 * y.2.2.2.1) := by
  rw [q3]
  have hmod :
      ((crtFin x).1 * (crtFin y).1) % 210 =
        (105 * (x.1.1 * y.1.1) + 70 * (x.2.1.1 * y.2.1.1) +
          126 * (x.2.2.1.1 * y.2.2.1.1) + 120 * (x.2.2.2.1 * y.2.2.2.1)) % 210 := by
    simp only [crtFin]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    set a2 := x.1.1; set a3 := x.2.1.1; set a5 := x.2.2.1.1; set a7 := x.2.2.2.1
    set b2 := y.1.1; set b3 := y.2.1.1; set b5 := y.2.2.1.1; set b7 := y.2.2.2.1
    have hid :
        (105 * a2 + 70 * a3 + 126 * a5 + 120 * a7) *
            (105 * b2 + 70 * b3 + 126 * b5 + 120 * b7) =
          (105 * (a2 * b2) + 70 * (a3 * b3) + 126 * (a5 * b5) + 120 * (a7 * b7)) +
            210 * (52 * a2 * b2 + 23 * a3 * b3 + 75 * a5 * b5 + 68 * a7 * b7 +
              35 * (a2 * b3 + a3 * b2) + 63 * (a2 * b5 + a5 * b2) +
              60 * (a2 * b7 + a7 * b2) + 42 * (a3 * b5 + a5 * b3) +
              40 * (a3 * b7 + a7 * b3) + 72 * (a5 * b7 + a7 * b5)) := by
      ring
    rw [hid, Nat.add_mul_mod_self_left]
  rw [E210_eq_of_mod_eq hmod]
  simp only [w2, w3, w5, w7, E_mul_nat]
  rw [← q2, ← q2, ← q2]
  congr 1
  push_cast
  ring

private theorem sum_crtBlock (x : Fin 2 × Fin 3 × Fin 5 × Fin 7)
    (A2 : Finset (Fin 2)) (A3 : Finset (Fin 3)) (A5 : Finset (Fin 5)) (A7 : Finset (Fin 7)) :
    ∑ y ∈ (A2 ×ˢ A3 ×ˢ A5 ×ˢ A7).image crtFin, ω 210 ^ ((crtFin x).1 * y.1) =
      (∑ y2 ∈ A2, w2 ^ (x.1.1 * y2.1)) *
      (∑ y3 ∈ A3, w3 ^ (x.2.1.1 * y3.1)) *
      (∑ y5 ∈ A5, w5 ^ (x.2.2.1.1 * y5.1)) *
      (∑ y7 ∈ A7, (w7 ^ 4) ^ (x.2.2.2.1 * y7.1)) := by
  rw [Finset.sum_image (fun _ _ _ _ h => crtFin_injective h)]
  simp only [E210_crt_mul, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]

private theorem sum_S2_0 (x2 : Fin 2) : ∑ y2 ∈ S2_0, w2 ^ (x2.1 * y2.1) = 1 := by
  simp [S2_0]

private theorem sum_S2_1_zero : ∑ y2 ∈ S2_1, w2 ^ ((0 : Fin 2).1 * y2.1) = 1 := by
  simp [S2_1]

private theorem sum_S2_1_one : ∑ y2 ∈ S2_1, w2 ^ ((1 : Fin 2).1 * y2.1) = -1 := by
  simp [S2_1, w2_eq]

private theorem sum_S3_0 (x3 : Fin 3) : ∑ y3 ∈ S3_0, w3 ^ (x3.1 * y3.1) = 1 := by
  simp [S3_0]

private theorem sum_S3_1_zero : ∑ y3 ∈ S3_1, w3 ^ ((0 : Fin 3).1 * y3.1) = 2 := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  simp [S3_1, Finset.sum_pair hne]
  norm_num

private theorem sum_S3_1_nz {x3 : Fin 3} (hx : x3 ∈ S3_1) :
    ∑ y3 ∈ S3_1, w3 ^ (x3.1 * y3.1) = -1 := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  rw [S3_1, Finset.sum_pair hne]
  fin_cases x3
  · exact absurd hx (by decide)
  · norm_num; linear_combination w3_sum
  · norm_num; linear_combination w3_sum + w3 * w3_pow

private theorem sum_S5_0 (x5 : Fin 5) : ∑ y5 ∈ S5_0, w5 ^ (x5.1 * y5.1) = 1 := by
  simp [S5_0]

private theorem sum_S5_1_zero : ∑ y5 ∈ S5_1, w5 ^ ((0 : Fin 5).1 * y5.1) = 4 := by
  simp [S5_1]

private theorem w5_pow_mod (k : ℕ) : w5 ^ k = w5 ^ (k % 5) := by
  have h := Nat.div_add_mod k 5
  conv_lhs => rw [← h]
  rw [pow_add, pow_mul, w5_pow, one_pow, one_mul]

private theorem w5_pow_mul_mod (a b : ℕ) : w5 ^ (a * b) = w5 ^ ((a * b) % 5) :=
  w5_pow_mod (a * b)

private theorem sum_S5_1_nz {x5 : Fin 5} (hx : x5 ∈ S5_1) :
    ∑ y5 ∈ S5_1, w5 ^ (x5.1 * y5.1) = -1 := by
  simp only [S5_1, Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_singleton, w5_pow_mul_mod]
  fin_cases x5
  · exact absurd hx (by decide)
  · norm_num; linear_combination w5_sum
  · norm_num; linear_combination w5_sum
  · norm_num; linear_combination w5_sum
  · norm_num; linear_combination w5_sum

private theorem sum_S7_0 (x7 : Fin 7) : ∑ y7 ∈ S7_0, (w7 ^ 4) ^ (x7.1 * y7.1) = 1 := by
  simp [S7_0]

private theorem sum_S7_1_zero : ∑ y7 ∈ S7_1, (w7 ^ 4) ^ ((0 : Fin 7).1 * y7.1) = 3 := by
  simp [S7_1]

private theorem sum_S7_2_zero : ∑ y7 ∈ S7_2, (w7 ^ 4) ^ ((0 : Fin 7).1 * y7.1) = 3 := by
  simp [S7_2]

private theorem w7_pow_mod (k : ℕ) : w7 ^ k = w7 ^ (k % 7) := by
  have h := Nat.div_add_mod k 7
  conv_lhs => rw [← h]
  rw [pow_add, pow_mul, w7_pow, one_pow, one_mul]

private theorem w7_four_pow (k : ℕ) : (w7 ^ 4) ^ k = w7 ^ ((4 * k) % 7) := by
  rw [← pow_mul, w7_pow_mod]

private theorem sum_S7_1_in_1 {x7 : Fin 7} (hx : x7 ∈ S7_1) :
    ∑ y7 ∈ S7_1, (w7 ^ 4) ^ (x7.1 * y7.1) = gaussA := by
  simp only [S7_1, Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 4} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7) ∉ ({4} : Finset (Fin 7))),
    Finset.sum_singleton, w7_four_pow]
  unfold gaussA
  fin_cases x7
  · exact absurd hx (by decide)
  · norm_num; ring
  · norm_num; ring
  · exact absurd hx (by decide)
  · norm_num; ring
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)

private theorem sum_S7_1_in_2 {x7 : Fin 7} (hx : x7 ∈ S7_2) :
    ∑ y7 ∈ S7_1, (w7 ^ 4) ^ (x7.1 * y7.1) = -1 - gaussA := by
  simp only [S7_1, Finset.sum_insert (by decide : (1 : Fin 7) ∉ ({2, 4} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7) ∉ ({4} : Finset (Fin 7))),
    Finset.sum_singleton, w7_four_pow]
  unfold gaussA
  fin_cases x7
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)
  · norm_num; linear_combination w7_sum
  · exact absurd hx (by decide)
  · norm_num; linear_combination w7_sum
  · norm_num; linear_combination w7_sum

private theorem sum_S7_2_in_1 {x7 : Fin 7} (hx : x7 ∈ S7_1) :
    ∑ y7 ∈ S7_2, (w7 ^ 4) ^ (x7.1 * y7.1) = -1 - gaussA := by
  simp only [S7_2, Finset.sum_insert (by decide : (3 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
    Finset.sum_singleton, w7_four_pow]
  unfold gaussA
  fin_cases x7
  · exact absurd hx (by decide)
  · norm_num; linear_combination w7_sum
  · norm_num; linear_combination w7_sum
  · exact absurd hx (by decide)
  · norm_num; linear_combination w7_sum
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)

private theorem sum_S7_2_in_2 {x7 : Fin 7} (hx : x7 ∈ S7_2) :
    ∑ y7 ∈ S7_2, (w7 ^ 4) ^ (x7.1 * y7.1) = gaussA := by
  simp only [S7_2, Finset.sum_insert (by decide : (3 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
    Finset.sum_singleton, w7_four_pow]
  unfold gaussA
  fin_cases x7
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)
  · norm_num; ring
  · exact absurd hx (by decide)
  · norm_num; ring
  · norm_num; ring

private noncomputable def c0 : ℂ := 18 * gaussA + 30
private noncomputable def c1 : ℂ := -3 * (gaussA + 2)
private noncomputable def c2 : ℂ := gaussA + 2
private noncomputable def c3 : ℂ := 3 * (1 - gaussA)
private noncomputable def c4 : ℂ := -8

private noncomputable def kerVec (j : K210) : ℂ :=
  if j.1 ∈ B0 then c0
  else if j.1 ∈ B1 then c1
  else if j.1 ∈ B2 then c2
  else if j.1 ∈ B3 then c3
  else c4

private theorem kerVec_ne_zero : kerVec ≠ 0 := by
  let t4 : Fin 2 × Fin 3 × Fin 5 × Fin 7 := (1, 1, 0, 3)
  have ht4 : t4 ∈ T4 := by decide
  have hb4 : crtFin t4 ∈ B4 := Finset.mem_image.2 ⟨t4, ht4, rfl⟩
  have hk : crtFin t4 ∈ K210 := by
    simp only [K210, Finset.mem_union]
    exact Or.inr hb4
  intro h0
  have hv := congrFun h0 ⟨crtFin t4, hk⟩
  have hnot0 : crtFin t4 ∉ B0 := fun h => Finset.disjoint_left.1 d04 h hb4
  have hnot1 : crtFin t4 ∉ B1 := fun h => Finset.disjoint_left.1 d14 h hb4
  have hnot2 : crtFin t4 ∉ B2 := fun h => Finset.disjoint_left.1 d24 h hb4
  have hnot3 : crtFin t4 ∉ B3 := fun h => Finset.disjoint_left.1 d34 h hb4
  simp only [kerVec, hnot0, hnot1, hnot2, hnot3, if_false, c4, Pi.zero_apply] at hv
  norm_num at hv

private theorem mulVec_kerVec_split (i : K210) :
    ((fourierPrincipal 210 K210).mulVec kerVec) i =
      c0 * (∑ y ∈ B0, ω 210 ^ (i.1.1 * y.1)) +
      c1 * (∑ y ∈ B1, ω 210 ^ (i.1.1 * y.1)) +
      c2 * (∑ y ∈ B2, ω 210 ^ (i.1.1 * y.1)) +
      c3 * (∑ y ∈ B3, ω 210 ^ (i.1.1 * y.1)) +
      c4 * (∑ y ∈ B4, ω 210 ^ (i.1.1 * y.1)) := by
  rw [Matrix.mulVec, dotProduct]
  let f : Fin 210 → ℂ := fun y =>
    ω 210 ^ (i.1.1 * y.1) *
      (if y ∈ B0 then c0 else if y ∈ B1 then c1 else if y ∈ B2 then c2
       else if y ∈ B3 then c3 else c4)
  have hsub : ∑ j : K210, fourierPrincipal 210 K210 i j * kerVec j = ∑ y ∈ K210, f y := by
    rw [← Finset.sum_attach K210 f]
    rfl
  rw [hsub]
  have h012 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_union_left.2 ⟨d02, d12⟩
  have h0123 : Disjoint (B0 ∪ B1 ∪ B2) B3 :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩
  have h01234 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4 :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d04, d14⟩, d24⟩, d34⟩
  have hKeq : ∑ y ∈ K210, f y = ∑ y ∈ B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4, f y := rfl
  rw [hKeq, Finset.sum_union h01234, Finset.sum_union h0123,
    Finset.sum_union h012, Finset.sum_union d01]
  have s0 : ∑ y ∈ B0, f y = c0 * ∑ y ∈ B0, ω 210 ^ (i.1.1 * y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [f, hy, mul_comm]
  have s1 : ∑ y ∈ B1, f y = c1 * ∑ y ∈ B1, ω 210 ^ (i.1.1 * y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h0 : y ∉ B0 := fun h => Finset.disjoint_left.1 d01 h hy
    simp [f, h0, hy, mul_comm]
  have s2 : ∑ y ∈ B2, f y = c2 * ∑ y ∈ B2, ω 210 ^ (i.1.1 * y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h0 : y ∉ B0 := fun h => Finset.disjoint_left.1 d02 h hy
    have h1 : y ∉ B1 := fun h => Finset.disjoint_left.1 d12 h hy
    simp [f, h0, h1, hy, mul_comm]
  have s3 : ∑ y ∈ B3, f y = c3 * ∑ y ∈ B3, ω 210 ^ (i.1.1 * y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h0 : y ∉ B0 := fun h => Finset.disjoint_left.1 d03 h hy
    have h1 : y ∉ B1 := fun h => Finset.disjoint_left.1 d13 h hy
    have h2 : y ∉ B2 := fun h => Finset.disjoint_left.1 d23 h hy
    simp [f, h0, h1, h2, hy, mul_comm]
  have s4 : ∑ y ∈ B4, f y = c4 * ∑ y ∈ B4, ω 210 ^ (i.1.1 * y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h0 : y ∉ B0 := fun h => Finset.disjoint_left.1 d04 h hy
    have h1 : y ∉ B1 := fun h => Finset.disjoint_left.1 d14 h hy
    have h2 : y ∉ B2 := fun h => Finset.disjoint_left.1 d24 h hy
    have h3 : y ∉ B3 := fun h => Finset.disjoint_left.1 d34 h hy
    simp [f, h0, h1, h2, h3, mul_comm]
  rw [s0, s1, s2, s3, s4]

private theorem mulVec_kerVec_eq_zero :
    (fourierPrincipal 210 K210).mulVec kerVec = 0 := by
  funext i
  rw [Pi.zero_apply, mulVec_kerVec_split]
  have hi : i.1 ∈ B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 := i.2
  simp only [Finset.mem_union] at hi
  rcases hi with (((h0 | h1) | h2) | h3) | h4
  · rcases Finset.mem_image.1 h0 with ⟨x, hx, hxeq⟩
    rw [← hxeq]
    simp only [B0, B1, B2, B3, B4, T0, T1, T2, T3, T4, sum_crtBlock]
    rcases x with ⟨x2, x3, x5, x7⟩
    simp only [T0, Finset.mem_product, S2_0, S3_0, S5_0, S7_0, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩
    rw [sum_S2_0, sum_S2_1_zero, sum_S3_0, sum_S3_1_zero, sum_S5_0, sum_S5_1_zero,
      sum_S7_0, sum_S7_1_zero, sum_S7_2_zero]
    unfold c0 c1 c2 c3 c4
    ring
  · rcases Finset.mem_image.1 h1 with ⟨x, hx, hxeq⟩
    rw [← hxeq]
    simp only [B0, B1, B2, B3, B4, T0, T1, T2, T3, T4, sum_crtBlock]
    rcases x with ⟨x2, x3, x5, x7⟩
    simp only [T1, Finset.mem_product, S2_0, S3_0, S7_0, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, rfl, hx5, rfl⟩
    rw [sum_S2_0, sum_S2_1_zero, sum_S3_0, sum_S3_1_zero, sum_S5_0, sum_S5_1_nz hx5,
      sum_S7_0, sum_S7_1_zero, sum_S7_2_zero]
    unfold c0 c1 c2 c3 c4
    ring
  · rcases Finset.mem_image.1 h2 with ⟨x, hx, hxeq⟩
    rw [← hxeq]
    simp only [B0, B1, B2, B3, B4, T0, T1, T2, T3, T4, sum_crtBlock]
    rcases x with ⟨x2, x3, x5, x7⟩
    simp only [T2, Finset.mem_product, S2_1, S3_0, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, rfl, hx5, hx7⟩
    rw [sum_S2_0, sum_S2_1_one, sum_S3_0, sum_S3_1_zero, sum_S5_0, sum_S5_1_nz hx5,
      sum_S7_0, sum_S7_1_in_1 hx7, sum_S7_2_in_1 hx7]
    unfold c0 c1 c2 c3 c4
    linear_combination 7 * gaussA_sq
  · rcases Finset.mem_image.1 h3 with ⟨x, hx, hxeq⟩
    rw [← hxeq]
    simp only [B0, B1, B2, B3, B4, T0, T1, T2, T3, T4, sum_crtBlock]
    rcases x with ⟨x2, x3, x5, x7⟩
    simp only [T3, Finset.mem_product, S2_0, S5_0, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, hx3, rfl, hx7⟩
    rw [sum_S2_0, sum_S2_1_zero, sum_S3_0, sum_S3_1_nz hx3, sum_S5_0, sum_S5_1_zero,
      sum_S7_0, sum_S7_1_in_2 hx7, sum_S7_2_in_2 hx7]
    unfold c0 c1 c2 c3 c4
    linear_combination -1 * gaussA_sq
  · rcases Finset.mem_image.1 h4 with ⟨x, hx, hxeq⟩
    rw [← hxeq]
    simp only [B0, B1, B2, B3, B4, T0, T1, T2, T3, T4, sum_crtBlock]
    rcases x with ⟨x2, x3, x5, x7⟩
    simp only [T4, Finset.mem_product, S2_1, S5_0, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, hx3, rfl, hx7⟩
    rw [sum_S2_0, sum_S2_1_one, sum_S3_0, sum_S3_1_nz hx3, sum_S5_0, sum_S5_1_zero,
      sum_S7_0, sum_S7_1_in_2 hx7, sum_S7_2_in_2 hx7]
    unfold c0 c1 c2 c3 c4
    linear_combination 7 * gaussA_sq

private theorem det_fourierPrincipal_K210 : (fourierPrincipal 210 K210).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨kerVec, kerVec_ne_zero, mulVec_kerVec_eq_zero⟩

private theorem part2 :
    (¬ ∀ N : ℕ, 1 ≤ N → Squarefree N → ∀ K : Finset (Fin N),
      (fourierPrincipal N K).det ≠ 0) ∧
    Squarefree (210 : ℕ) ∧
    ∃ K : Finset (Fin 210), K.card = 29 ∧ (fourierPrincipal 210 K).det = 0 := by
  refine ⟨?_, squarefree_210, ⟨K210, K210_card, det_fourierPrincipal_K210⟩⟩
  intro hall
  exact hall 210 (by decide) squarefree_210 K210 det_fourierPrincipal_K210

/-! ### Part 3: Unitary complementarity, `r ∈ {N - 2, N - 3}`, and non-square-free minors -/

private noncomputable def fullFourier (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ω N ^ (i.1 * j.1)

private theorem fullFourier_conjTranspose_mul (N : ℕ) (hN : 0 < N) :
    (fullFourier N).conjTranspose * fullFourier N =
      (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : Fin N,
      (fullFourier N).conjTranspose i k * fullFourier N k j =
        E N ((k.1 : ℤ) * ((j.1 : ℤ) - i.1)) := by
    intro k
    rw [Matrix.conjTranspose_apply, fullFourier, Matrix.of_apply, Matrix.of_apply,
      q3, q3, star_E, ← q2]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp [E_zero]
  · simp only [if_neg hij, mul_zero]
    let r : ℂ := E N ((j.1 : ℤ) - i.1)
    have hpow : ∑ k : Fin N, E N ((k.1 : ℤ) * ((j.1 : ℤ) - i.1)) =
        ∑ k ∈ Finset.range N, r ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => r ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (E_mul_nat N ((j.1 : ℤ) - i.1) k.1).symm
    rw [hpow]
    have hndvd : ¬ (N : ℤ) ∣ ((j.1 : ℤ) - i.1) := by
      intro hdvd
      have habs : ((j.1 : ℤ) - i.1).natAbs < N := by omega
      have hpos : 0 < ((j.1 : ℤ) - i.1).natAbs := by
        have hne : (j.1 : ℤ) - i.1 ≠ 0 := by
          intro h0
          exact hij (Fin.ext (by omega))
        exact Int.natAbs_pos.2 hne
      rw [Int.natCast_dvd] at hdvd
      have := Nat.le_of_dvd hpos hdvd
      omega
    have hrne : r - 1 ≠ 0 := E_sub_one_ne_zero N hN _ hndvd
    have hrN : r ^ N = 1 := by
      rw [E_mul_nat]
      exact E_eq_one_of_dvd N hN _ (dvd_mul_right (N : ℤ) _)
    have hmul : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrN, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right hrne

private theorem det_fourierPrincipal_compl_of_zero {N : ℕ} (hN : 0 < N) (K : Finset (Fin N))
    (hdet : (fourierPrincipal N K).det = 0) :
    (fourierPrincipal N Kᶜ).det = 0 := by
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let v : Fin N → ℂ := fun j => if h : j ∈ K then u ⟨j, h⟩ else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hu_ne
    funext ⟨j, hj⟩
    have := congrFun h0 j
    simp [v, hj] at this
    exact this
  let w : Fin N → ℂ := (fullFourier N).mulVec v
  have hw_zero_K : ∀ i ∈ K, w i = 0 := by
    intro i hi
    have hsum : w i = ((fourierPrincipal N K).mulVec u) ⟨i, hi⟩ := by
      simp only [w, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ K)]
      · rw [← Finset.sum_attach K (fun j => fullFourier N i j * v j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [v, j.2, fullFourier, fourierPrincipal]
      · intro j _ hj
        simp [v, hj]
    rw [hsum, hu_ker]
    rfl
  have hFw : (fullFourier N).conjTranspose.mulVec w = (N : ℂ) • v := by
    simp only [w, Matrix.mulVec_mulVec, fullFourier_conjTranspose_mul N hN,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hFw
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have : v = 0 := by
      funext j
      have hj := congrFun hFw.symm j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.1 hj).resolve_left hN'
    exact hv_ne this
  let u' : ↥(Kᶜ) → ℂ := fun j => star (w j.1)
  have hu'_ne : u' ≠ 0 := by
    intro h0
    apply hw_ne
    funext j
    by_cases hj : j ∈ K
    · exact hw_zero_K j hj
    · have hjc : j ∈ Kᶜ := Finset.mem_compl.2 hj
      have := congrFun h0 ⟨j, hjc⟩
      simp only [u', Pi.zero_apply, star_eq_zero] at this
      exact this
  have hu'_ker : (fourierPrincipal N Kᶜ).mulVec u' = 0 := by
    funext ⟨i, hi⟩
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ j : ↥(Kᶜ), fourierPrincipal N Kᶜ ⟨i, hi⟩ j * u' j =
        ∑ j : Fin N, fullFourier N i j * star (w j) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Kᶜ)]
      · rw [← Finset.sum_attach Kᶜ (fun j => fullFourier N i j * star (w j))]
        rfl
      · intro j _ hjc
        have hj : j ∈ K := by
          by_contra hnot
          exact hjc (Finset.mem_compl.2 hnot)
        simp [hw_zero_K j hj]
    rw [h1]
    have h2 : ∑ j : Fin N, fullFourier N i j * star (w j) =
        star (((fullFourier N).conjTranspose.mulVec w) i) := by
      rw [Matrix.mulVec, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Matrix.conjTranspose_apply, star_star]
      have hsym : fullFourier N j i = fullFourier N i j := by
        simp [fullFourier, mul_comm]
      rw [hsym]
    rw [h2, hFw]
    have hnot : i ∉ K := Finset.mem_compl.1 hi
    simp [v, hnot]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨u', hu'_ne, hu'_ker⟩

private theorem det_fourierPrincipal_eq_zero_iff_compl {N : ℕ} (hN : 0 < N) (K : Finset (Fin N)) :
    (fourierPrincipal N K).det = 0 ↔ (fourierPrincipal N Kᶜ).det = 0 := by
  constructor
  · exact det_fourierPrincipal_compl_of_zero hN K
  · intro h
    have := det_fourierPrincipal_compl_of_zero hN Kᶜ h
    rwa [compl_compl] at this

private theorem part3a :
    ∀ N : ℕ, 4 ≤ N → Squarefree N → ∀ K : Finset (Fin N),
      (K.card = N - 2 ∨ K.card = N - 3) → (fourierPrincipal N K).det ≠ 0 := by
  intro N hN4 hsq K hK hdet
  have hN : 0 < N := by omega
  have hdetc : (fourierPrincipal N Kᶜ).det = 0 :=
    (det_fourierPrincipal_eq_zero_iff_compl hN K).1 hdet
  have hcard : Kᶜ.card = 2 ∨ Kᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact part1 N hN4 hsq Kᶜ hcard hdetc

private theorem non_squarefree_low {N p m r : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hN : N = p * p * m) (hr2 : 2 ≤ r) (hrhi : r ≤ p * m) :
    ∃ K : Finset (Fin N), K.card = r ∧ (fourierPrincipal N K).det = 0 := by
  have hNpos : 0 < N := by nlinarith
  let M : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => p ∣ j.1)
  have hMcard : M.card = p * m := by
    let g : Fin (p * m) → Fin N := fun k =>
      ⟨p * k.1, by
        have hk := k.2
        nlinarith⟩
    have hginj : Function.Injective g := by
      intro a b h
      have hv : p * a.1 = p * b.1 := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hv)
    have hMeq : M = Finset.univ.image g := by
      ext j
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨q, hq⟩
        have hqlt : q < p * m := by nlinarith [j.2]
        exact ⟨⟨q, hqlt⟩, Fin.ext hq.symm⟩
      · rintro ⟨k, rfl⟩
        exact dvd_mul_right p k.1
    rw [hMeq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  let x0 : Fin N := ⟨0, hNpos⟩
  let x1 : Fin N := ⟨p * m, by nlinarith⟩
  have hx0M : x0 ∈ M := by simp [M, x0]
  have hx1M : x1 ∈ M := by simp [M, x1]
  have hx01 : x0 ≠ x1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [x0, x1] at hv
    nlinarith
  let M' : Finset (Fin N) := (M.erase x0).erase x1
  have hx1_er : x1 ∈ M.erase x0 := Finset.mem_erase.2 ⟨hx01.symm, hx1M⟩
  have hM'card : r - 2 ≤ M'.card := by
    rw [Finset.card_erase_of_mem hx1_er, Finset.card_erase_of_mem hx0M, hMcard]
    omega
  obtain ⟨S, hSM', hScard⟩ := Finset.exists_subset_card_eq hM'card
  have hx0S : x0 ∉ S := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hSM' h)).2).1 rfl
  have hx1S : x1 ∉ S := fun h => (Finset.mem_erase.1 (hSM' h)).1 rfl
  let K : Finset (Fin N) := insert x0 (insert x1 S)
  have hKcard : K.card = r := by
    have hx0_ins : x0 ∉ insert x1 S := by
      simp [hx01, hx0S]
    rw [Finset.card_insert_of_notMem hx0_ins, Finset.card_insert_of_notMem hx1S, hScard]
    omega
  have hx0K : x0 ∈ K := Finset.mem_insert_self _ _
  have hx1K : x1 ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hKM : K ⊆ M := by
    intro j hj
    simp only [K, Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hjS
    · exact hx0M
    · exact hx1M
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hSM' hjS)).2).2
  let v : K → ℂ := fun j =>
    if j.1 = x0 then 1 else if j.1 = x1 then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨x0, hx0K⟩
    simp [v] at this
  have hv_ker : (fourierPrincipal N K).mulVec v = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : K, fourierPrincipal N K i j * v j =
        fourierPrincipal N K i ⟨x0, hx0K⟩ * 1 + fourierPrincipal N K i ⟨x1, hx1K⟩ * (-1) := by
      let j0 : K := ⟨x0, hx0K⟩
      let j1 : K := ⟨x1, hx1K⟩
      have hj01 : j0 ≠ j1 := fun h => hx01 (congrArg Subtype.val h)
      have hsupp : ∀ j : K, j ∉ ({j0, j1} : Finset K) → fourierPrincipal N K i j * v j = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.1 ≠ x0 := fun h => hj.1 (Subtype.ext h)
        have h2 : j.1 ≠ x1 := fun h => hj.2 (Subtype.ext h)
        simp [v, h1, h2]
      rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset K)) (fun j _ hj => hsupp j hj)]
      rw [Finset.sum_pair hj01]
      simp [v, j0, j1, hx01.symm]
    rw [hsum]
    have hiM : p ∣ i.1.1 := (Finset.mem_filter.1 (hKM i.2)).2
    rcases hiM with ⟨q, hq⟩
    have hdvd : (N : ℤ) ∣ ((i.1.1 * x1.1 : ℕ) : ℤ) := by
      refine ⟨q, ?_⟩
      simp only [x1, hq, hN]
      push_cast
      ring
    have he1 : ω N ^ (i.1.1 * x1.1) = 1 := by
      rw [q3]
      exact E_eq_one_of_dvd N hNpos _ hdvd
    have he0 : ω N ^ (i.1.1 * x0.1) = 1 := by
      simp [x0]
    simp only [fourierPrincipal, Matrix.of_apply, he0, he1, Pi.zero_apply]
    ring
  exact ⟨K, hKcard, Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hv_ker⟩⟩

private theorem non_squarefree_mid {N p m r : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hN : N = p * p * m) (hrlo : p ≤ r) (hrhi : r ≤ N - p * m) :
    ∃ K : Finset (Fin N), K.card = r ∧ (fourierPrincipal N K).det = 0 := by
  have hNpos : 0 < N := by nlinarith
  let hMap : Fin p → Fin N := fun k =>
    ⟨k.1 * (p * m), by
      have hk := k.2
      nlinarith⟩
  have hhInj : Function.Injective hMap := by
    intro a b h
    have hv : a.1 * (p * m) = b.1 * (p * m) := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by nlinarith) hv)
  let H : Finset (Fin N) := Finset.univ.image hMap
  have hHcard : H.card = p := by
    rw [Finset.card_image_of_injective _ hhInj, Finset.card_univ, Fintype.card_fin]
  let U : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 % p ≠ 1)
  have hHU : H ⊆ U := by
    intro j hj
    rcases Finset.mem_image.1 hj with ⟨k, _, rfl⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hMap]
    have hmod : (k.1 * (p * m)) % p = 0 := by
      rw [show k.1 * (p * m) = p * (k.1 * m) by ring, Nat.mul_mod_right]
    rw [hmod]
    omega
  have hUcard : U.card = N - p * m := by
    let Uc : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 % p = 1)
    have hUc_eq : Uc = Uᶜ := by
      ext j
      simp [Uc, U]
    have hUccard : Uc.card = p * m := by
      let g : Fin (p * m) → Fin N := fun k =>
        ⟨p * k.1 + 1, by
          have hk : k.1 + 1 ≤ p * m := k.2
          have hmul : p * (k.1 + 1) ≤ p * (p * m) := Nat.mul_le_mul_left p hk
          nlinarith⟩
      have hginj : Function.Injective g := by
        intro a b h
        have hv : p * a.1 + 1 = p * b.1 + 1 := congrArg Fin.val h
        have : p * a.1 = p * b.1 := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) this)
      have hEq : Uc = Finset.univ.image g := by
        ext j
        simp only [Uc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hmod
          have hdm := Nat.div_add_mod j.1 p
          have hqlt : j.1 / p < p * m := by nlinarith [j.2]
          exact ⟨⟨j.1 / p, hqlt⟩, Fin.ext (by simp [g]; omega)⟩
        · rintro ⟨k, rfl⟩
          simp only [g]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hEq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hcomp := Finset.card_compl U
    rw [Fintype.card_fin, ← hUc_eq, hUccard] at hcomp
    have : U.card ≤ N := by
      simpa using Finset.card_le_univ U
    omega
  have hdiff : r - p ≤ (U \ H).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hHU, hUcard, hHcard]
    omega
  obtain ⟨S, hSUH, hScard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint H S := Finset.disjoint_left.2 fun x hxH hxS =>
    (Finset.mem_sdiff.1 (hSUH hxS)).2 hxH
  let K : Finset (Fin N) := H ∪ S
  have hKcard : K.card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hHcard, hScard]
    omega
  have hHK : H ⊆ K := Finset.subset_union_left
  have hKU : K ⊆ U := Finset.union_subset hHU (hSUH.trans Finset.sdiff_subset)
  let v : K → ℂ := fun j => if j.1 ∈ H then E N (-(j.1.1 : ℤ)) else 0
  have hv_ne : v ≠ 0 := by
    have h0H : hMap ⟨0, by omega⟩ ∈ H := Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    intro h0
    have := congrFun h0 ⟨hMap ⟨0, by omega⟩, hHK h0H⟩
    have hval : (hMap ⟨0, by omega⟩).1 = 0 := zero_mul _
    simp only [v, h0H, if_true, hval, Nat.cast_zero, neg_zero, E_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  have hv_ker : (fourierPrincipal N K).mulVec v = 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : K, fourierPrincipal N K i j * v j =
        ∑ k : Fin p, E N ((k.1 : ℤ) * (((i.1.1 : ℤ) - 1) * (p * m))) := by
      have h1 : ∑ j : K, fourierPrincipal N K i j * v j =
          ∑ j ∈ H, ω N ^ (i.1.1 * j.1) * E N (-(j.1 : ℤ)) := by
        let g : Fin N → ℂ := fun j =>
          ω N ^ (i.1.1 * j.1) * (if j ∈ H then E N (-(j.1 : ℤ)) else 0)
        have hstep : ∑ j : K, fourierPrincipal N K i j * v j = ∑ j ∈ K, g j := by
          rw [← Finset.sum_attach K g]
          rfl
        rw [hstep, ← Finset.sum_subset hHK]
        · refine Finset.sum_congr rfl fun j hj => by simp [g, hj]
        · intro j _ hjH
          simp [g, hjH]
      rw [h1, Finset.sum_image (fun a _ b _ h => hhInj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [q3, ← q2]
      congr 1
      simp only [hMap]
      push_cast
      ring
    rw [hsum]
    let z : ℂ := E N (((i.1.1 : ℤ) - 1) * (p * m))
    have hpow : ∑ k : Fin p, E N ((k.1 : ℤ) * (((i.1.1 : ℤ) - 1) * (p * m))) =
        ∑ k ∈ Finset.range p, z ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
      refine Finset.sum_congr rfl fun k _ => (E_mul_nat N _ k.1).symm
    rw [hpow]
    have hN' : (N : ℤ) = (p : ℤ) * p * m := by exact_mod_cast hN
    have hz_pow : z ^ p = 1 := by
      rw [E_mul_nat]
      apply E_eq_one_of_dvd N hNpos
      refine ⟨(i.1.1 : ℤ) - 1, ?_⟩
      rw [hN']
      ring
    have hz_ne : z - 1 ≠ 0 := by
      apply E_sub_one_ne_zero N hNpos
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hiU : i.1.1 % p ≠ 1 := (Finset.mem_filter.1 (hKU i.2)).2
      have hdivp : (p : ℤ) ∣ ((i.1.1 : ℤ) - 1) := by
        refine ⟨q, ?_⟩
        have hpm_ne : ((p * m : ℕ) : ℤ) ≠ 0 := by positivity
        have hq' : ((i.1.1 : ℤ) - 1) * ((p * m : ℕ) : ℤ) =
            ((p : ℤ) * q) * ((p * m : ℕ) : ℤ) := by
          rw [hN'] at hq
          push_cast at hq ⊢
          linarith
        exact mul_right_cancel₀ hpm_ne hq'
      rcases hdivp with ⟨t, ht⟩
      have hmod : i.1.1 % p = 1 := by
        have ht0 : 0 ≤ t := by nlinarith
        have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
        rw [← htn] at ht
        have hnat : i.1.1 = p * t.toNat + 1 := by
          zify
          linarith
        rw [hnat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact hiU hmod
    have hmul : (∑ k ∈ Finset.range p, z ^ k) * (z - 1) = 0 := by
      rw [geom_sum_mul, hz_pow, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right hz_ne
  exact ⟨K, hKcard, Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hv_ker⟩⟩

private theorem part3b :
    ∀ N : ℕ, 4 ≤ N → ¬ Squarefree N → ∀ r : ℕ, 2 ≤ r → r ≤ N - 2 →
      ∃ K : Finset (Fin N), K.card = r ∧ (fourierPrincipal N K).det = 0 := by
  intro N hN4 hnsq r hr2 hrhi
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hdvd⟩ := hnsq
  rcases hdvd with ⟨m, hN⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hm : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  have hNpos : 0 < N := by omega
  by_cases h1 : r ≤ p * m
  · exact non_squarefree_low hp2 hm hN hr2 h1
  · by_cases h2 : r ≤ N - p * m
    · have hrp : p ≤ r := by nlinarith
      exact non_squarefree_mid hp2 hm hN hrp h2
    · have hnr2 : 2 ≤ N - r := by omega
      have hnrhi : N - r ≤ p * m := by omega
      obtain ⟨L, hLcard, hLdet⟩ := non_squarefree_low hp2 hm hN hnr2 hnrhi
      refine ⟨Lᶜ, ?_, (det_fourierPrincipal_eq_zero_iff_compl hNpos L).1 hLdet⟩
      rw [Finset.card_compl, Fintype.card_fin, hLcard]
      omega

end OMA.S_arxiv_2409_09793_c2.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_09793_c2.main :=
  ⟨OMA.S_arxiv_2409_09793_c2.Proof.part1,
   OMA.S_arxiv_2409_09793_c2.Proof.part2,
   ⟨OMA.S_arxiv_2409_09793_c2.Proof.part3a,
    OMA.S_arxiv_2409_09793_c2.Proof.part3b⟩⟩
