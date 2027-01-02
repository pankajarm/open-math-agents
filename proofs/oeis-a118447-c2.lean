import OMAStatements.S_oeis_a118447_c2
import Mathlib

/-!
# A118447, completing edition: the Catalan branch, the existence of the o.g.f., and a closed form

The first conjunct is the parent statement word for word; its proof (parent_main below) is the
upstream derivation of proofs/oeis-a118447.lean, credited there to @ivillar, with the namespace
renamed. Everything after it is new: the square root branch is identified with the Catalan series,
the pair required by the parent hypotheses is shown to exist, and the coefficients of every such
o.g.f. are computed in closed form.
-/

namespace OMA.P_oeis_a118447_c2

open PowerSeries OMA.S_oeis_a118447_c2

/-! ## The parent conjunct -/

theorem parent_main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    8 * S ^ 5 * G = (S - 1) ^ 2 * (S + 1) * (S + 3) →
    ∀ n : ℕ, 2 ≤ n →
      (2 - 5 * (n : ℚ) + 4 * (n : ℚ) ^ 2 - (n : ℚ) ^ 3) * coeff n G + (20 * (n : ℚ) - 26 * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) * coeff (n - 1) G +
        (-24 * (n : ℚ) + 40 * (n : ℚ) ^ 2 - 16 * (n : ℚ) ^ 3) * coeff (n - 2) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-64 + 1280*X - 10240*X^2 + 40960*X^3 - 81920*X^4 + 65536*X^5)*G = 64*X - 768*X^2 + 3072*X^3 - 4096*X^4 + (-64*X + 384*X^2 - 2048*X^4)*S := by
    linear_combination ((-8 + 64*X - 128*X^2)*S)*h2 + (64*X - 512*X^2 + 1024*X^3 + (64 - 1024*X + 6144*X^2 - 16384*X^3 + 16384*X^4)*G + (24 - 160*X + 128*X^2 + 512*X^3)*S + (-16 + 128*X - 256*X^2)*S^2 + (64 - 768*X + 3072*X^2 - 4096*X^3)*S^2*G + (-8 + 64*X - 128*X^2)*S^3 + (64 - 512*X + 1024*X^2)*S^4*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 10*X^2 + 24*X^3 + 32*X^4 - 128*X^5) + G * (-1 - 2*X + 60*X^2 - 128*X^3 - 64*X^4) = 4*X^2 - 4*X^3 :=
    mul_left_cancel₀ (show (8192 - 163840*X + 1310720*X^2 - 5242880*X^3 + 10485760*X^4 - 8388608*X^5 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-128*X + 1280*X^2 - 3072*X^3 - 4096*X^4 + 16384*X^5)*e2 - (-128 + 2304*X - 7680*X^2 - 16384*X^3 + 73728*X^4)*hD + (4096*X^2 - 49152*X^3 + 147456*X^4 + 262144*X^5 - 1572864*X^6 + 4194304*X^8)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (-X^3 + 8*X^4 - 16*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (X^2 + 22*X^3 - 104*X^4) + d⁄dX ℚ G * (-2*X - 2*X^2 - 128*X^3) + G * (2 + 2*X - 16*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 4*X - 12*X^2 + 32*X^3 + 64*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2 + 6*X + 48*X^2)*h + (2*X - 6*X^2 - 32*X^3)*d1 + (-X^2 + 2*X^3 + 8*X^4)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

/-! ## The Catalan branch of the square root -/

theorem catQ_coeff (n : ℕ) : coeff n catQ = (catalan n : ℚ) := by simp [catQ]

theorem catQ_map : catQ = PowerSeries.map (Nat.castRingHom ℚ) catalanSeries := by
  ext n
  simp [catQ, coeff_map]

theorem catQ_eq : catQ ^ 2 * X + 1 = catQ := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  rw [catQ_map]
  exact h

/-- The branch of sqrt(1 - 4X) with constant term 1. -/
noncomputable def rt : ℚ⟦X⟧ := 1 - 2 * X * catQ

theorem rt_sq : rt ^ 2 = 1 - 4 * X := by
  unfold rt
  linear_combination (4 * X) * catQ_eq

theorem rt_coeff0 : coeff 0 rt = 1 := by simp [rt]

theorem rt_unique (S : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X) (h0 : coeff 0 S = 1) : S = rt := by
  have hfac : (S - rt) * (S + rt) = 0 := by linear_combination h1 - rt_sq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hc : coeff 0 S + coeff 0 rt = 0 := by
      have := congrArg (coeff 0) h
      simpa using this
    rw [h0, rt_coeff0] at hc
    norm_num at hc

/-! ## Existence of the pair the parent hypotheses ask for -/

theorem rt_const : constantCoeff (8 * rt ^ 5) ≠ (0 : ℚ) := by
  have h : constantCoeff rt = (1 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact rt_coeff0
  rw [map_mul, map_pow, h]
  simp [← map_ofNat (C : ℚ →+* _)]

/-- The o.g.f. of the entry, as the quotient by the unit 8 S^5. -/
noncomputable def gf : ℚ⟦X⟧ := (rt - 1) ^ 2 * (rt + 1) * (rt + 3) * (8 * rt ^ 5)⁻¹

theorem gf_spec : 8 * rt ^ 5 * gf = (rt - 1) ^ 2 * (rt + 1) * (rt + 3) := by
  have hinv : (8 * rt ^ 5) * (8 * rt ^ 5)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ rt_const
  calc 8 * rt ^ 5 * gf
      = ((8 * rt ^ 5) * (8 * rt ^ 5)⁻¹) * ((rt - 1) ^ 2 * (rt + 1) * (rt + 3)) := by
        unfold gf; ring
    _ = (rt - 1) ^ 2 * (rt + 1) * (rt + 3) := by rw [hinv, one_mul]

/-! ## The coefficients of the o.g.f. -/

theorem eight_ne : (8 : ℚ⟦X⟧) ≠ 0 := fun h => by
  simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h

theorem key (S G : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X)
    (h2 : 8 * S ^ 5 * G = (S - 1) ^ 2 * (S + 1) * (S + 3)) :
    G * (1 - 4 * X) ^ 3 = X * (1 + 2 * X) * S - X * (1 - 4 * X) := by
  have p3 : S ^ 3 = S - 4 * X * S := by linear_combination S * h1
  have p4 : S ^ 4 = (1 - 4 * X) ^ 2 := by linear_combination (S ^ 2 + (1 - 4 * X)) * h1
  have p5 : S ^ 5 = S * (1 - 4 * X) ^ 2 := by
    linear_combination (S ^ 3 + S * (1 - 4 * X)) * h1
  have hA : 8 * (S * (1 - 4 * X) ^ 2) * G =
      (1 - 4 * X) ^ 2 + 2 * (S - 4 * X * S) - 4 * (1 - 4 * X) - 2 * S + 3 := by
    linear_combination h2 - 8 * G * p5 + p4 + 2 * p3 - 4 * h1
  have key8 : 8 * (G * (1 - 4 * X) ^ 3) = 8 * (X * (1 + 2 * X) * S - X * (1 - 4 * X)) := by
    linear_combination S * hA - (8 * (1 - 4 * X) ^ 2 * G + 8 * X) * h1
  exact mul_left_cancel₀ eight_ne key8

theorem shifted (G : ℚ⟦X⟧) (h2 : 8 * rt ^ 5 * G = (rt - 1) ^ 2 * (rt + 1) * (rt + 3)) :
    G = C (12 : ℚ) * (X * G) - C (48 : ℚ) * (X ^ 2 * G) + C (64 : ℚ) * (X ^ 3 * G)
      + C (6 : ℚ) * X ^ 2 - C (2 : ℚ) * (X ^ 2 * catQ) - C (4 : ℚ) * (X ^ 3 * catQ) := by
  have hk := key rt G rt_sq h2
  simp only [map_ofNat]
  unfold rt at hk
  linear_combination hk

theorem step (G : ℚ⟦X⟧)
    (h2 : 8 * rt ^ 5 * G = (rt - 1) ^ 2 * (rt + 1) * (rt + 3)) (n : ℕ) :
    coeff (n + 3) G = 12 * coeff (n + 2) G - 48 * coeff (n + 1) G + 64 * coeff n G
      - 2 * (catalan (n + 1) : ℚ) - 4 * (catalan n : ℚ) := by
  have h := congrArg (coeff (n + 3)) (shifted G h2)
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, catQ_coeff,
    show (2 : ℕ) ≤ n + 3 from by omega, show (3 : ℕ) ≤ n + 3 from by omega, if_true] at h
  simp only [show n + 3 - 2 = n + 1 from by omega, show n + 3 - 3 = n from by omega,
    coeff_X_pow, show ¬ (n + 3 = 2) from by omega, if_false] at h
  linarith [h]

theorem base (G : ℚ⟦X⟧)
    (h2 : 8 * rt ^ 5 * G = (rt - 1) ^ 2 * (rt + 1) * (rt + 3)) :
    coeff 0 G = 0 ∧ coeff 1 G = 0 ∧ coeff 2 G = 4 := by
  have hs := shifted G h2
  have h0 := congrArg (coeff 0) hs
  have h1 := congrArg (coeff 1) hs
  have h2' := congrArg (coeff 2) hs
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, catQ_coeff,
    coeff_X_pow, coeff_zero_X_mul] at h0 h1 h2'
  norm_num [catalan_zero] at h0 h1 h2'
  have hz0 : coeff 0 G = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h0
  have hz1 : coeff 1 G = 0 := by rw [h1, h0]; ring
  have hz2 : coeff 2 G = 4 := by rw [h2', hz1, h0]; norm_num
  exact ⟨hz0, hz1, hz2⟩

/-! ## The closed form -/

noncomputable def f (n : ℕ) : ℚ := 2 * (n : ℚ) ^ 2 * (n.centralBinom : ℚ) - (n : ℚ) * 4 ^ n

theorem cb_step (n : ℕ) :
    ((n : ℚ) + 1) * ((n + 1).centralBinom : ℚ) = 2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at this
  linarith

theorem cat_cb (n : ℕ) : ((n : ℚ) + 1) * (catalan n : ℚ) = (n.centralBinom : ℚ) := by
  have h := succ_mul_catalan_eq_centralBinom n
  have := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at this
  linarith

theorem frec (n : ℕ) : f (n + 3) =
    12 * f (n + 2) - 48 * f (n + 1) + 64 * f n - 8 * (catalan (n + 1) : ℚ)
      - 16 * (catalan n : ℚ) := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hn3 : ((n : ℚ) + 3) ≠ 0 := by positivity
  have e1 := cb_step n
  have e2 := cb_step (n + 1)
  have e3 := cb_step (n + 2)
  have e4 := cat_cb n
  have e5 := cat_cb (n + 1)
  push_cast at e2 e3 e5
  have b1 : ((n + 1).centralBinom : ℚ)
      = 2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) / ((n : ℚ) + 1) := by
    field_simp; linarith [e1]
  have b2 : ((n + 2).centralBinom : ℚ)
      = 2 * (2 * (n : ℚ) + 3) * ((n + 1).centralBinom : ℚ) / ((n : ℚ) + 2) := by
    field_simp; linarith [e2]
  have b3 : ((n + 3).centralBinom : ℚ)
      = 2 * (2 * (n : ℚ) + 5) * ((n + 2).centralBinom : ℚ) / ((n : ℚ) + 3) := by
    field_simp; linarith [e3]
  have c0 : (catalan n : ℚ) = (n.centralBinom : ℚ) / ((n : ℚ) + 1) := by
    field_simp; linarith [e4]
  have c1 : (catalan (n + 1) : ℚ) = ((n + 1).centralBinom : ℚ) / ((n : ℚ) + 2) := by
    field_simp; linarith [e5]
  unfold f
  rw [c0, c1, b3, b2, b1]
  push_cast
  field_simp
  ring

theorem closed (G : ℚ⟦X⟧)
    (h2 : 8 * rt ^ 5 * G = (rt - 1) ^ 2 * (rt + 1) * (rt + 3)) :
    ∀ n : ℕ, 4 * coeff n G = f n := by
  obtain ⟨z0, z1, z2⟩ := base G h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [z0]; norm_num [f, Nat.centralBinom, Nat.choose]
    | 1 => rw [z1]; norm_num [f, Nat.centralBinom, Nat.choose]
    | 2 => rw [z2]; norm_num [f, Nat.centralBinom, Nat.choose]
    | (m + 3) =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have hs := step G h2 m
      have hf := frec m
      rw [hs, hf]
      linarith

end OMA.P_oeis_a118447_c2

open OMA.S_oeis_a118447_c2 OMA.P_oeis_a118447_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a118447_c2.main := by
  refine ⟨parent_main, ⟨rt, gf, rt_sq, rt_coeff0, gf_spec⟩, ?_⟩
  intro S G h1 h0 h2
  have hS : S = rt := rt_unique S h1 h0
  subst hS
  exact ⟨rfl, closed G h2⟩
