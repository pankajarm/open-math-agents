import OMAStatements.S_arxiv_2206_00642_c2
import Mathlib

namespace W27Sch
open PowerSeries OMA.S_arxiv_2206_00642_c2

section ring
variable {R : Type} [CommRing R]

/-- `D - 1` on power series. -/
noncomputable def E (u : PowerSeries R) : PowerSeries R := PowerSeries.mk fun n => ((n : R) - 1) * coeff n u

noncomputable def P (y : R) (u : PowerSeries R) : PowerSeries R :=
  4 * (2 * E (E (E u)) * E u - 3 * E (E u) ^ 2) * u ^ 2 * (u - X) ^ 2 +
    E u ^ 4 * (4 * u ^ 2 - (5 - 4 * C y) * X * u + 4 * (1 - C y) * X ^ 2)

/-- `a = a' + c X ^ N` up to higher order, and `a'` starts with `a0`. -/
def Rel (N : ℕ) (a a' : PowerSeries R) (a0 c : R) : Prop :=
  (∃ r, a = a' + C c * X ^ N + X ^ (N + 1) * r) ∧ ∃ s, a' = C a0 + X * s

private lemma rel_const (N : ℕ) (k : R) : Rel N (C k) (C k) k 0 := ⟨⟨0, by simp⟩, 0, by simp⟩
private lemma rel_X (N : ℕ) : Rel N (X : PowerSeries R) X 0 0 := ⟨⟨0, by simp⟩, 1, by simp⟩

private lemma Rel.add {N : ℕ} {a a' b b' : PowerSeries R} {a0 b0 c d : R} (h : Rel N a a' a0 c) (k : Rel N b b' b0 d) :
    Rel N (a + b) (a' + b') (a0 + b0) (c + d) := by
  obtain ⟨⟨r, hr⟩, s, hs⟩ := h
  obtain ⟨⟨t, ht⟩, v, hv⟩ := k
  exact ⟨⟨r + t, by rw [hr, ht, map_add]; ring⟩, s + v, by rw [hs, hv, map_add]; ring⟩

private lemma Rel.mul {N : ℕ} (hN : N ≠ 0) {a a' b b' : PowerSeries R} {a0 b0 c d : R} (h : Rel N a a' a0 c)
    (k : Rel N b b' b0 d) : Rel N (a * b) (a' * b') (a0 * b0) (a0 * d + c * b0) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨⟨r, hr⟩, s, hs⟩ := h
  obtain ⟨⟨t, ht⟩, v, hv⟩ := k
  refine ⟨⟨s * C d + v * C c + a' * t + b' * r + X ^ M * (C c + X * r) * (C d + X * t), ?_⟩,
    s * C b0 + C a0 * v + X * s * v, by rw [hs, hv, map_mul]; ring⟩
  rw [hr, ht, map_add, map_mul, map_mul, hs, hv]; simp only [Nat.succ_eq_add_one]; ring

private lemma Rel.sub {N : ℕ} (hN : N ≠ 0) {a a' b b' : PowerSeries R} {a0 b0 c d : R} (h : Rel N a a' a0 c)
    (k : Rel N b b' b0 d) : Rel N (a - b) (a' - b') (a0 - b0) (c - d) := by
  have := h.add ((rel_const N (-1)).mul hN k)
  convert this using 1 <;> simp [sub_eq_add_neg]

private lemma Rel.pow {N : ℕ} (hN : N ≠ 0) {a a' : PowerSeries R} {a0 c : R} (h : Rel N a a' a0 c) :
    ∀ n : ℕ, Rel N (a ^ (n + 1)) (a' ^ (n + 1)) (a0 ^ (n + 1)) ((n + 1) * a0 ^ n * c)
  | 0 => by simpa using h
  | (n + 1) => by
    have := (Rel.pow hN h n).mul hN h
    rw [← pow_succ, ← pow_succ, ← pow_succ] at this
    convert this using 1
    push_cast; ring

private lemma coeff_E (n : ℕ) (u : PowerSeries R) : coeff n (E u) = ((n : R) - 1) * coeff n u := by
  rw [E, coeff_mk]

private lemma rel_iff {N : ℕ} {a a' : PowerSeries R} {c : R} (h : ∀ k < N, coeff k a = coeff k a')
    (hc : coeff N a = coeff N a' + c) : ∃ r, a = a' + C c * X ^ N + X ^ (N + 1) * r := by
  have : X ^ (N + 1) ∣ a - (a' + C c * X ^ N) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_add, coeff_C_mul, coeff_X_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | h1
    · rw [h m h1, if_neg h1.ne]; ring
    · subst h1; rw [hc, if_pos rfl]; ring
  obtain ⟨r, hr⟩ := this
  exact ⟨r, by rw [← hr]; ring⟩

private lemma Rel.coeff_eq {N : ℕ} {a a' : PowerSeries R} {a0 c : R} (h : Rel N a a' a0 c) :
    coeff N a = coeff N a' + c := by
  obtain ⟨⟨r, rfl⟩, -⟩ := h
  rw [map_add, map_add, coeff_C_mul, coeff_X_pow, if_pos rfl, coeff_X_pow_mul', if_neg (by omega)]; ring

private lemma Rel.coeff_lt {N : ℕ} {a a' : PowerSeries R} {a0 c : R} (h : Rel N a a' a0 c) {k : ℕ} (hk : k < N) :
    coeff k a = coeff k a' := by
  obtain ⟨⟨r, rfl⟩, -⟩ := h
  rw [map_add, map_add, coeff_C_mul, coeff_X_pow, if_neg hk.ne, coeff_X_pow_mul', if_neg (by omega)]; ring

private lemma start {a : PowerSeries R} {a0 : R} (h : coeff 0 a = a0) : ∃ s, a = C a0 + X * s := by
  have : X ∣ a - C a0 := by
    rw [X_dvd_iff]; simp [← h]
  obtain ⟨s, hs⟩ := this
  exact ⟨s, by rw [← hs]; ring⟩

private lemma Rel.E {N : ℕ} (_hN : N ≠ 0) {a a' : PowerSeries R} {a0 c : R} (h : Rel N a a' a0 c) :
    Rel N (E a) (E a') (-a0) (((N : R) - 1) * c) := by
  refine ⟨rel_iff (fun k hk => by rw [coeff_E, coeff_E, h.coeff_lt hk]) ?_, start ?_⟩
  · rw [coeff_E, coeff_E, h.coeff_eq]; ring
  · obtain ⟨-, s, rfl⟩ := h
    rw [coeff_E]; simp

private lemma rel_P {N : ℕ} (hN : N ≠ 0) (y : R) {u v : PowerSeries R} {c : R} (h : Rel N u v 1 c) :
    Rel N (P y u) (P y v) 0 (-8 * (N : R) ^ 3 * c) := by
  have e1 := h.E hN
  have e2 := e1.E hN
  have e3 := e2.E hN
  have k := fun r : R => rel_const N r
  have x := rel_X (R := R) N
  have f1 := (((k 4).mul hN ((((k 2).mul hN e3).mul hN e1).sub hN ((k 3).mul hN (e2.pow hN 1)))).mul hN
    (h.pow hN 1)).mul hN ((h.sub hN x).pow hN 1)
  have f2 := (e1.pow hN 3).mul hN ((((k 4).mul hN (h.pow hN 1)).sub hN
    ((((k 5).sub hN ((k 4).mul hN (k y))).mul hN x).mul hN h)).add
    (((k 4).mul hN ((k 1).sub hN (k y))).mul hN (x.pow hN 1)))
  have f := f1.add f2
  simp only [map_ofNat, map_one] at f
  have g : ∀ w : PowerSeries R, P y w = 4 * (2 * W27Sch.E (W27Sch.E (W27Sch.E w)) * W27Sch.E w
      - 3 * W27Sch.E (W27Sch.E w) ^ (1 + 1)) * w ^ (1 + 1) * (w - X) ^ (1 + 1) +
      W27Sch.E w ^ (3 + 1) * (4 * w ^ (1 + 1) - (5 - 4 * C y) * X * w + 4 * (1 - C y) * X ^ (1 + 1)) := fun w => rfl
  rw [← g, ← g] at f
  convert f using 1
  · norm_num
  · push_cast; ring

private lemma rel_of {N : ℕ} {u v : PowerSeries R} (hv : coeff 0 v = 1) (h : ∀ k < N, coeff k u = coeff k v) :
    Rel N u v 1 (coeff N u - coeff N v) := ⟨rel_iff h (by ring), start hv⟩

private lemma P_zero (y : R) {u : PowerSeries R} (hu : coeff 0 u = 1) : coeff 0 (P y u) = 0 := by
  have h0 : constantCoeff u = 1 := by simpa using hu
  have h1 : constantCoeff (E u) = -1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_E, hu]; simp
  have h2 : constantCoeff (E (E u)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_E, coeff_zero_eq_constantCoeff_apply, h1]; simp
  have h3 : constantCoeff (E (E (E u))) = -1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_E, coeff_zero_eq_constantCoeff_apply, h2]; simp
  rw [coeff_zero_eq_constantCoeff_apply, P]
  simp only [map_add, map_mul, map_sub, map_pow, h0, h1, h2, h3, constantCoeff_X, map_ofNat, constantCoeff_C, map_one]
  ring

private lemma explicit (y b c : R) : P y (1 + C b * X + C c * X ^ 2) = C (-8*b + 4*y + 3) * X ^ 1 + C (-20*b^2 + 4*b*y + 19*b - 64*c - 4*y) * X ^ 2 + C (-16*b^3 + 24*b^2 - 232*b*c - 8*b - 12*c*y + 119*c) * X ^ 3 + C (-4*b^4 + 8*b^3 - 304*b^2*c - 4*b^2 - 16*b*c*y + 308*b*c - 192*c^2 + 16*c*y - 64*c) * X ^ 4 + C (-176*b^3*c + 264*b^2*c - 528*b*c^2 - 88*b*c + 8*c^2*y + 262*c^2) * X ^ 5 + C (-40*b^4*c + 80*b^3*c - 504*b^2*c^2 - 40*b^2*c + 24*b*c^2*y + 498*b*c^2 - 256*c^3 - 24*c^2*y - 64*c^2) * X ^ 6 + C (-176*b^3*c^2 + 264*b^2*c^2 - 528*b*c^3 - 88*b*c^2 + 8*c^3*y + 262*c^3) * X ^ 7 + C (-4*b^4*c^2 + 8*b^3*c^2 - 304*b^2*c^3 - 4*b^2*c^2 - 16*b*c^3*y + 308*b*c^3 - 192*c^4 + 16*c^3*y - 64*c^3) * X ^ 8 + C (-16*b^3*c^3 + 24*b^2*c^3 - 232*b*c^4 - 8*b*c^3 - 12*c^4*y + 119*c^4) * X ^ 9 + C (-20*b^2*c^4 + 4*b*c^4*y + 19*b*c^4 - 64*c^5 - 4*c^4*y) * X ^ 10 + C (-8*b*c^5 + 4*c^5*y + 3*c^5) * X ^ 11 := by
  have e0 : ∀ r s t : R, E (C r + C s * X + C t * X ^ 2) = C (-r) + C 0 * X + C t * X ^ 2 := by
    intro r s t
    ext n
    rw [coeff_E]
    simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp; ring
    · simp
  rw [show (1 : PowerSeries R) + C b * X + C c * X ^ 2 = C 1 + C b * X + C c * X ^ 2 by rw [map_one], P, e0, e0, e0]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero]
  ring

private lemma map_P {S : Type} [CommRing S] (f : R →+* S) (y : R) (u : PowerSeries R) :
    PowerSeries.map f (P y u) = P (f y) (PowerSeries.map f u) := by
  have hE : ∀ w : PowerSeries R, PowerSeries.map f (E w) = E (PowerSeries.map f w) := by
    intro w; ext n; rw [coeff_map, coeff_E, coeff_E, coeff_map]; simp
  simp only [P, map_add, map_sub, map_mul, map_pow, hE, map_ofNat, map_one, PowerSeries.map_X, PowerSeries.map_C]
end ring

/-! Uniqueness over a field. -/
section field
variable {K : Type} [Field K] [CharZero K]

private lemma uniq {y : K} {u v : PowerSeries K} (hu : coeff 0 u = 1) (hv : coeff 0 v = 1) (M : ℕ)
    (h : ∀ k ≤ M, coeff k (P y u) = coeff k (P y v)) : ∀ k ≤ M, coeff k u = coeff k v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [hu, hv]
  have r := (rel_P h0.ne' y (rel_of hv fun j hj => ih j hj (by omega))).coeff_eq
  rw [h k hk] at r
  have h1 : (-8 * (k : K) ^ 3) ≠ 0 := by
    have : (k : K) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 this)
  have h2 : -8 * (k : K) ^ 3 * (coeff k u - coeff k v) = 0 := by linear_combination -r
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h1)
end field

/-! The universal solution over `ℚ[y]`. -/

abbrev Q := Polynomial ℚ

noncomputable def U : ℕ → PowerSeries Q
  | 0 => 1
  | (n + 1) => U n + C (Polynomial.C (1 / (8 * ((n : ℚ) + 1) ^ 3)) * coeff (n + 1) (P Polynomial.X (U n))) * X ^ (n + 1)

noncomputable def uu : PowerSeries Q := PowerSeries.mk fun n => coeff n (U n)

private lemma U_coeff (n : ℕ) : ∀ j k, k ≤ n → coeff k (U (n + j)) = coeff k (U n)
  | 0, _, _ => rfl
  | (j + 1), k, hk => by
    rw [← add_assoc, U, map_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero, U_coeff n j k hk]

private lemma uu_coeff {k n : ℕ} (h : k ≤ n) : coeff k uu = coeff k (U n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uu, coeff_mk, U_coeff k j k le_rfl]

private lemma U0 (n : ℕ) : coeff 0 (U n) = 1 := by
  rw [← uu_coeff (Nat.zero_le n), uu_coeff le_rfl]; simp [U]

private lemma uu0 : coeff 0 uu = 1 := by rw [uu_coeff le_rfl, U0]

private lemma uu_sol : P Polynomial.X uu = 0 := by
  ext1 n
  rw [map_zero]
  rcases n with _ | n
  · exact P_zero _ uu0
  · have r1 := (rel_P (N := n + 2) (by omega) Polynomial.X
      (rel_of (U0 (n + 1)) fun k hk => uu_coeff (by omega))).coeff_lt (k := n + 1) (by omega)
    have r2 := (rel_P (N := n + 1) (by omega) Polynomial.X
      (rel_of (u := U (n + 1)) (U0 n) fun k hk => U_coeff n 1 k (by omega))).coeff_eq
    have r3 : coeff (n + 1) (U (n + 1)) - coeff (n + 1) (U n) =
        Polynomial.C (1 / (8 * ((n : ℚ) + 1) ^ 3)) * coeff (n + 1) (P Polynomial.X (U n)) := by
      rw [U, map_add, coeff_C_mul, coeff_X_pow, if_pos rfl]; ring
    have r4 : (8 : Q) * ((n + 1 : ℕ) : Q) ^ 3 * Polynomial.C (1 / (8 * ((n : ℚ) + 1) ^ 3)) = 1 := by
      have : (8 : Q) * ((n + 1 : ℕ) : Q) ^ 3 = Polynomial.C (8 * ((n : ℚ) + 1) ^ 3) := by
        simp; left; exact (map_ofNat Polynomial.C 8).symm
      rw [this, ← Polynomial.C_mul, mul_one_div_cancel (by positivity), Polynomial.C_1]
    rw [r1, r2, r3]
    linear_combination (-coeff (n + 1) (P Polynomial.X (U n))) * r4

/-- Power series whose `n`-th coefficient has degree at most `n`. -/
def W : Subring (PowerSeries Q) where
  carrier := {f | ∀ n, (coeff n f).natDegree ≤ n}
  mul_mem' := by
    intro a b ha hb n
    rw [coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact Polynomial.natDegree_mul_le.trans (by have := ha p.1; have := hb p.2; omega)
  one_mem' := by
    intro n; rw [coeff_one]; split_ifs <;> simp
  add_mem' := by
    intro a b ha hb n
    rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le (ha n) (hb n))
  zero_mem' := by intro n; simp
  neg_mem' := by intro a ha n; rw [map_neg, Polynomial.natDegree_neg]; exact ha n

private lemma W_E {u : PowerSeries Q} (h : u ∈ W) : E u ∈ W := by
  intro n
  rw [coeff_E]
  have : ((n : Q) - 1) = Polynomial.C ((n : ℚ) - 1) := by simp
  rw [this]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (h n)

private lemma W_X : (X : PowerSeries Q) ∈ W := by
  intro n; rw [coeff_X]; split_ifs <;> simp

private lemma W_yX : (C Polynomial.X * X : PowerSeries Q) ∈ W := by
  intro n; rw [coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma W_P {u : PowerSeries Q} (h : u ∈ W) : P Polynomial.X u ∈ W := by
  have e : P Polynomial.X u = 4 * (2 * E (E (E u)) * E u - 3 * E (E u) ^ 2) * u ^ 2 * (u - X) ^ 2 +
    E u ^ 4 * (4 * u ^ 2 - (5 * X - 4 * (C Polynomial.X * X)) * u + 4 * (X - C Polynomial.X * X) * X) := by
    rw [P]; ring
  have h1 := W_E h
  have h2 := W_E h1
  have h3 := W_E h2
  have n : ∀ k : ℕ, (k : PowerSeries Q) ∈ W := fun k => natCast_mem W k
  rw [e]
  refine W.add_mem (W.mul_mem (W.mul_mem (W.mul_mem (n 4) (W.sub_mem (W.mul_mem (W.mul_mem (n 2) h3) h1)
    (W.mul_mem (n 3) (W.pow_mem h2 2)))) (W.pow_mem h 2)) (W.pow_mem (W.sub_mem h W_X) 2))
    (W.mul_mem (W.pow_mem h1 4) (W.add_mem (W.sub_mem (W.mul_mem (n 4) (W.pow_mem h 2))
      (W.mul_mem (W.sub_mem (W.mul_mem (n 5) W_X) (W.mul_mem (n 4) W_yX)) h))
      (W.mul_mem (W.mul_mem (n 4) (W.sub_mem W_X W_yX)) W_X)))

private lemma W_U : ∀ n, U n ∈ W
  | 0 => W.one_mem
  | (n + 1) => by
    refine W.add_mem (W_U n) fun k => ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h; rw [mul_one]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (W_P (W_U n) _)
    · simp

private lemma uu_deg (n : ℕ) : (coeff n uu).natDegree ≤ n := by
  rw [uu_coeff le_rfl]; exact W_U n n

/-! The polynomials. -/

/-- `b n` is the coefficient of `X ^ n` in `J`, as a polynomial in `y = 1 / m ^ 2`. -/
noncomputable def b (n : ℕ) : Q := coeff (n + 1) uu

noncomputable def R (n : ℕ) : Q := ∑ k ∈ Finset.range (n + 2), Polynomial.C ((b n).coeff k) * Polynomial.X ^ (n + 1 - k)

noncomputable def A (n : ℕ) : Q := (R n).comp (Polynomial.X ^ 2)

private lemma b_deg (n : ℕ) : (b n).natDegree ≤ n + 1 := uu_deg (n + 1)

private lemma R_deg (n : ℕ) : (R n).natDegree ≤ n + 1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma A_deg (n : ℕ) : (A n).natDegree ≤ 2 * n + 2 := by
  rw [A, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have := R_deg n; omega

private lemma R_eval (n : ℕ) {x : ℚ} (hx : x ≠ 0) : (R n).eval x = x ^ (n + 1) * (b n).eval (1 / x) := by
  rw [R, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (b_deg n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n + 1 := by have := Finset.mem_range.1 hk; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk'
  rw [hj, show k + j - k = j by omega]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [one_div, inv_pow, pow_add]
  field_simp

private lemma A_eval (n : ℕ) {x : ℚ} (hx : x ≠ 0) : (A n).eval x = x ^ (2 * n + 2) * (b n).eval (1 / x ^ 2) := by
  rw [A, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, R_eval n (pow_ne_zero 2 hx)]; ring

/-- The solution at a given `m`. -/
noncomputable def sol (K : Type) [Field K] [CharZero K] (y : ℚ) : PowerSeries K :=
  PowerSeries.map ((algebraMap ℚ K).comp (Polynomial.evalRingHom y)) uu

section
variable {K : Type} [Field K] [CharZero K]

private lemma sol0 (y : ℚ) : coeff 0 (sol K y) = 1 := by rw [sol, coeff_map, uu0, map_one]

private lemma sol_P (y : ℚ) : P (y : K) (sol K y) = 0 := by
  have := map_P ((algebraMap ℚ K).comp (Polynomial.evalRingHom y)) Polynomial.X uu
  rw [uu_sol, map_zero] at this
  rw [sol, this]; simp

private lemma sol_coeff (y : ℚ) (n : ℕ) : coeff (n + 1) (sol K y) = (((b n).eval y : ℚ) : K) := by
  rw [sol, coeff_map]; rfl

private lemma sol_uniq {y : ℚ} {u : PowerSeries K} (h0 : coeff 0 u = 1) (h : P (y : K) u = 0) : u = sol K y := by
  ext n
  exact uniq h0 (sol0 y) n (fun k _ => by rw [h, sol_P]) n le_rfl
end

private lemma low (y : ℚ) : (b 0).eval y = (4 * y + 3) / 8 ∧ (b 1).eval y = (69 - 8 * y - 48 * y ^ 2) / 1024 := by
  have h0 : coeff 0 (1 + C ((4 * y + 3) / 8) * X + C ((69 - 8 * y - 48 * y ^ 2) / 1024) * X ^ 2 : PowerSeries ℚ) = 1 := by
    simp
  have key := uniq (y := y) (sol0 (K := ℚ) y) h0 2 (by
    intro k hk
    have := sol_P (K := ℚ) y
    rw [Rat.cast_id] at this
    rw [this, explicit, map_zero]
    have ha : ∀ a b : PowerSeries ℚ, coeff k (a + b) = coeff k a + coeff k b := fun a b => map_add _ a b
    simp only [ha, coeff_C_mul, coeff_X_pow]
    interval_cases k
    · norm_num
    · norm_num; ring
    · norm_num; ring)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  rw [show (1 : ℕ) = 0 + 1 from rfl, sol_coeff] at k1
  rw [show (2 : ℕ) = 1 + 1 from rfl, sol_coeff] at k2
  constructor
  · rw [Rat.cast_id] at k1; rw [k1]; simp [coeff_one, coeff_X_pow]
  · rw [Rat.cast_id] at k2; rw [k2]; simp [coeff_one, coeff_X_pow]

private lemma at_two (n : ℕ) (hn : 2 ≤ n) : (b n).eval (1 / 4) = 0 := by
  have h0 : coeff 0 (1 + C (1 / 2) * X + C (1 / 16) * X ^ 2 : PowerSeries ℚ) = 1 := by simp
  have := sol_uniq (K := ℚ) (y := 1 / 4) h0 (by rw [Rat.cast_id, explicit]; norm_num)
  have k := congrArg (coeff (n + 1)) this
  rw [sol_coeff, Rat.cast_id] at k
  rw [← k]
  simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

private lemma poly_ext {p q : Q} (h : ∀ x : ℚ, x ≠ 0 → p.eval x = q.eval x) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {x | x ≠ 0}) (fun x hx => h x hx) ?_)
  exact (Set.finite_singleton (0 : ℚ)).infinite_compl

private lemma A_dvd (n : ℕ) (hn : 2 ≤ n) : (Polynomial.X - 2 : Q) * (Polynomial.X + 2) ∣ A n := by
  have h : (R n).IsRoot 4 := by
    rw [Polynomial.IsRoot, R_eval n (by norm_num), at_two n hn, mul_zero]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 h
  refine ⟨q.comp (Polynomial.X ^ 2), ?_⟩
  rw [A, hq, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    show (Polynomial.C 4 : Q) = 4 from map_ofNat Polynomial.C 4]
  ring

/-! Laurent series. -/

private lemma coeff_D (f : LaurentSeries ℂ) (k : ℤ) : (D f).coeff k = k * f.coeff k := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := LaurentSeries.derivative ℂ f) (a := k - 1) (b := (1 : ℤ))
  rw [sub_add_cancel, one_mul] at h
  rw [D, h, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

/-- `u / X`. -/
noncomputable def L (u : PowerSeries ℂ) : LaurentSeries ℂ := HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ ℂ u

private lemma coeff_L (u : PowerSeries ℂ) (k : ℤ) : (L u).coeff k = if k + 1 < 0 then 0 else coeff (k + 1).natAbs u := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := HahnSeries.ofPowerSeries ℤ ℂ u) (a := k + 1) (b := (-1 : ℤ))
  rw [add_neg_cancel_right, one_mul] at h
  rw [L, h]; exact PowerSeries.coeff_coe u (k + 1)

private lemma D_L (u : PowerSeries ℂ) : D (L u) = L (E u) := by
  ext k
  rw [coeff_D, coeff_L, coeff_L]
  split_ifs with h
  · simp
  · rw [coeff_E]
    congr 1
    have : (((k + 1).natAbs : ℤ) : ℂ) = ((k + 1 : ℤ) : ℂ) := by
      congr 1; omega
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; ring

private lemma norm_L {u : PowerSeries ℂ} (h : coeff 0 u = 1) : Normalized (L u) := by
  refine ⟨by rw [coeff_L]; simpa using h, fun k hk => by rw [coeff_L, if_pos (by omega)]⟩

private lemma exists_L {F : LaurentSeries ℂ} (h : Normalized F) : ∃ u, coeff 0 u = 1 ∧ F = L u := by
  refine ⟨PowerSeries.mk fun n => F.coeff ((n : ℤ) - 1), by rw [coeff_mk]; simpa using h.1, ?_⟩
  ext k
  rw [coeff_L]
  split_ifs with hk
  · exact h.2 k (by omega)
  · rw [coeff_mk]; congr 1; omega

private lemma alg {F : Type} [Field F] [CharZero F] {u0 u1 u2 u3 x y : F} (hx : x ≠ 0) (n0 : u0 ≠ 0) (n1 : u1 ≠ 0)
    (n2 : u0 - x ≠ 0) :
    x⁻¹ * u3 / (x⁻¹ * u1) - 3 / 2 * (x⁻¹ * u2 / (x⁻¹ * u1)) ^ 2 +
      (x⁻¹ * u1) ^ 2 * ((1 - y) / (2 * (x⁻¹ * u0) ^ 2) + (1 - 1 / 4) / (2 * (x⁻¹ * u0 - 1) ^ 2) +
        (y + 1 / 4 - 1) / (2 * (x⁻¹ * u0) * (x⁻¹ * u0 - 1))) = 0 ↔
    4 * (2 * u3 * u1 - 3 * u2 ^ 2) * u0 ^ 2 * (u0 - x) ^ 2 +
      u1 ^ 4 * (4 * u0 ^ 2 - (5 - 4 * y) * x * u0 + 4 * (1 - y) * x ^ 2) = 0 := by
  have n3 : x⁻¹ * u0 - 1 = (u0 - x) / x := by field_simp
  have key : ∀ T B : F, B ≠ 0 → ∀ S, S * B = T → (S = 0 ↔ T = 0) := by
    intro T B hB S hS
    rw [← hS, mul_eq_zero, or_iff_left hB]
  rw [n3]
  refine key _ (8 * u1 ^ 2 * u0 ^ 2 * (u0 - x) ^ 2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n1)) (pow_ne_zero 2 n0)) (pow_ne_zero 2 n2)) _ ?_
  field_simp
  ring

set_option maxHeartbeats 1000000 in
private lemma schwarz_iff {m : ℕ} (hm : m ≠ 0) {u : PowerSeries ℂ} (h : coeff 0 u = 1) :
    Schwarz m (L u) ↔ P (((1 / (m : ℚ) ^ 2 : ℚ)) : ℂ) u = 0 := by
  have : CharZero (LaurentSeries ℂ) := charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  have inj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ) := HahnSeries.ofPowerSeries_injective
  have ne : ∀ v : PowerSeries ℂ, coeff 0 v ≠ 0 → HahnSeries.ofPowerSeries ℤ ℂ v ≠ 0 := by
    intro v hv h0
    rw [← map_zero (HahnSeries.ofPowerSeries ℤ ℂ)] at h0
    rw [inj h0] at hv; simp at hv
  have n0 := ne u (by rw [h]; exact one_ne_zero)
  have n1 := ne (E u) (by rw [coeff_E, h]; simp)
  have n2 := ne (u - X) (by rw [map_sub, h]; simp)
  have hx : HahnSeries.ofPowerSeries ℤ ℂ X ≠ 0 := by
    rw [HahnSeries.ofPowerSeries_X]; simp
  have hinv : (HahnSeries.single (-1) 1 : LaurentSeries ℂ) = (HahnSeries.ofPowerSeries ℤ ℂ X)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv₀ hx, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]; simp
  have hmm : (m : LaurentSeries ℂ) ≠ 0 := by
    have : (m : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (C (m : ℂ)) := by simp
    rw [this]; refine ne _ ?_; simpa using hm
  have hy : HahnSeries.ofPowerSeries ℤ ℂ (C (((1 / (m : ℚ) ^ 2 : ℚ)) : ℂ)) = 1 / (m : LaurentSeries ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hmm)]
    have : (m : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (C (m : ℂ)) := by simp
    rw [this, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [show (((1 / (m : ℚ) ^ 2 : ℚ)) : ℂ) * (m : ℂ) ^ 2 = 1 by push_cast; field_simp]; simp
  rw [← inj.eq_iff, map_zero, P, Schwarz, D_L, D_L, D_L]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, hy, L, hinv] at n2 ⊢
  generalize HahnSeries.ofPowerSeries ℤ ℂ (E (E (E u))) = u3
  generalize HahnSeries.ofPowerSeries ℤ ℂ (E (E u)) = u2
  generalize HahnSeries.ofPowerSeries ℤ ℂ (E u) = u1 at *
  generalize HahnSeries.ofPowerSeries ℤ ℂ u = u0 at *
  generalize HahnSeries.ofPowerSeries ℤ ℂ X = x at *
  generalize 1 / (m : LaurentSeries ℂ) ^ 2 = y
  exact alg hx n0 n1 n2

end W27Sch

open W27Sch OMA.S_arxiv_2206_00642_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642_c2.main := by
  have hco : ∀ m : ℕ, 3 ≤ m → ∀ n : ℕ, (m : ℂ) ^ (2 * n + 2) * (L (sol ℂ (1 / (m : ℚ) ^ 2))).coeff n =
      (((A n).eval (m : ℚ) : ℚ) : ℂ) := by
    intro m hm n
    rw [coeff_L, if_neg (by omega), show ((n : ℤ) + 1).natAbs = n + 1 by omega, sol_coeff,
      A_eval n (Nat.cast_ne_zero.2 (by omega))]
    push_cast; ring
  have a0 : A 0 = Polynomial.C (1 / 8) * (3 * Polynomial.X ^ 2 + 4) := by
    refine poly_ext fun x hx => ?_
    rw [A_eval 0 hx, (low _).1]; simp; field_simp; ring
  have a1 : A 1 = Polynomial.C (1 / 1024) * (69 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 - 48) := by
    refine poly_ext fun x hx => ?_
    rw [A_eval 1 hx, (low _).2]; simp; field_simp
  refine ⟨fun m => L (sol ℂ (1 / (m : ℚ) ^ 2)), A, fun m hm F => ⟨?_, ?_⟩, hco, fun n => ⟨A_deg n, ?_⟩, a0, a1,
    fun n => 2 ^ (6 * n + 6) * Polynomial.X ^ (n + 1) * A n, ?_, fun n => rfl, fun n => ⟨?_, fun hn => ?_⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := exists_L h1
    rw [schwarz_iff (by omega) hu] at h2
    rw [sol_uniq hu h2]
  · rintro rfl
    exact ⟨norm_L (sol0 _), (schwarz_iff (by omega) (sol0 _)).2 (sol_P _)⟩
  · rw [A, Polynomial.comp_assoc]; simp
  · intro m hm n
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    have e : (2 : ℂ) ^ (6 * n + 6) = (2 ^ 6) ^ (n + 1) := by rw [← pow_mul]; congr 1
    rw [Rat.cast_mul, ← hco m hm n]
    push_cast
    rw [e]; ring
  · intro h
    by_contra hn
    have h2 : Polynomial.eval (2 : ℚ) (2 ^ (6 * n + 6) * Polynomial.X ^ (n + 1) * A n) = 0 := by
      obtain ⟨q, hq⟩ := h
      dsimp only at hq
      rw [hq]; simp
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · rw [a0] at h2; norm_num at h2
    · rw [a1] at h2; norm_num at h2
  · obtain ⟨q, hq⟩ := A_dvd n hn
    exact ⟨2 ^ (6 * n + 6) * q, by dsimp only; rw [hq]; ring⟩
