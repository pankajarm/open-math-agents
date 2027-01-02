import OMAStatements.S_oeis_a026571_c2
import Mathlib

/-!
Part (i) is the proof of the recurrence now on upstream main (proofs/oeis-a026571.lean), copied
with the namespace renamed. Part (ii): the generating functions G k of the strings ending at k
satisfy G k = [k = 0] + x * (sum of G j over the allowed predecessors j of k). The family
G (2m) = P^|m| / S, G (2m+1) = x * (G (2m) + G (2m+2)) solves this system, where S is the square
root of R and P = (1 - x - 2x^2 - S) / (2x^2) solves x^2 P^2 - (1 - x - 2x^2) P + x^2 = 0. Since the
system determines each coefficient from the lower ones, the coefficients count the strings, and
G 2 = P / S is the entry's series shifted by x^4.
-/

namespace A026571C2Aux

open PowerSeries OMA.S_oeis_a026571_c2

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

lemma hasSubst_R : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

lemma sq_S : S ^ 2 = R := by
  have u := hasSubst_R
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

/-- The recurrence (i), with the proof now on upstream main. -/
theorem part_one : ∀ n : ℕ, 7 ≤ n →
    ((n : ℚ) + 2) * a n + (-3 * (n : ℚ) - 3) * a (n - 1) + (-3 * (n : ℚ)) * a (n - 2)
      + (11 * (n : ℚ) - 11) * a (n - 3) + (2 * (n : ℚ) - 12) * a (n - 4)
      + (-8 * (n : ℚ) + 28) * a (n - 5) = 0 := by
  have s : S ^ 2 = R := sq_S
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      C 4 * D A * X - C 12 * D A * X ^ 2 - C 12 * D A * X ^ 3 + C 44 * D A * X ^ 4
        + C 8 * D A * X ^ 5 - C 32 * D A * X ^ 6 - C 8 * A + C 24 * A * X + C 24 * A * X ^ 2
        - C 88 * A * X ^ 3 - C 48 * A * X ^ 4 + C 80 * A * X ^ 5 =
      C 16 * X ^ 6 - C 8 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (C 1 * X - C 2 * X ^ 2 - C 3 * X ^ 3 + C 4 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 1) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (X ^ 2 - X ^ 3 - 2 * X ^ 4)
      (A * (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3) - (-X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - 4 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat, map_one] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 11)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

lemma const_S : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have h0 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 :=
    constantCoeff_subst_eq_zero hR _ (by simp)
  have h1 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    rw [← coe_substAlgHom hasSubst_R, map_sub, map_one, coe_substAlgHom]; rfl
  rw [h1, map_sub, map_one, sub_eq_zero] at h0
  exact h0

lemma coeff0_S : coeff 0 S = 1 := by simpa using const_S

lemma coeff1_S : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) sq_S
  rw [sq, coeff_mul] at h
  simp [Finset.Nat.antidiagonal_succ, R, coeff0_S, ← map_ofNat C, coeff_C_mul, coeff_X_pow] at h
  linarith

/-- The polynomial 1 - x - 2x^2. -/
noncomputable def a0 : ℚ⟦X⟧ := 1 - X - 2 * X ^ 2

noncomputable def Q : ℚ⟦X⟧ := mk fun n => coeff (n + 2) (a0 - S)

lemma X2Q : X ^ 2 * Q = a0 - S := by
  ext m
  rw [coeff_X_pow_mul']
  split_ifs with hm
  · simp only [Q, coeff_mk]; rw [Nat.sub_add_cancel hm]
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · simp [a0, const_S]
    · simp [a0, coeff1_S, ← map_ofNat C, coeff_C_mul, coeff_X_pow]

/-- The first-passage series: P = Q / 2. -/
noncomputable def P : ℚ⟦X⟧ := C (1 / 2 : ℚ) * Q

lemma h2 : 2 * X ^ 2 * P = a0 - S := by
  rw [← X2Q, P, show (2 : ℚ⟦X⟧) = C 2 by simp [map_ofNat]]
  have : C (2 : ℚ) * C (1 / 2) = 1 := by rw [← map_mul]; norm_num
  linear_combination X ^ 2 * Q * this

lemma hq : X ^ 2 * P ^ 2 - a0 * P + X ^ 2 = 0 := by
  have s := sq_S
  have h := h2
  have h4 : (4 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne (coeff 2) (by
    simp [← map_ofNat C, coeff_C_mul, coeff_X_pow])
  refine (mul_eq_zero.1 ?_).resolve_left h4
  simp only [R, a0] at s h ⊢
  linear_combination (2 * X ^ 2 * P - (1 - X - 2 * X ^ 2) - S) * h + s

noncomputable def Dn : ℚ⟦X⟧ := S⁻¹

lemma DS : Dn * S = 1 := PowerSeries.inv_mul_cancel _ (by rw [const_S]; norm_num)

noncomputable def E (m : ℤ) : ℚ⟦X⟧ := Dn * P ^ m.natAbs

lemma hE (m : ℤ) : E m = (if m = 0 then 1 else 0) + (X + 2 * X ^ 2) * E m
    + X ^ 2 * (E (m - 1) + E (m + 1)) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨j, e0, e1, e2⟩ : ∃ j : ℕ, m.natAbs = j + 1 ∧ (m - 1).natAbs = j + 2 ∧
        (m + 1).natAbs = j := ⟨m.natAbs - 1, by omega, by omega, by omega⟩
    simp only [E, e0, e1, e2, if_neg hm.ne]
    have := hq; simp only [a0] at this
    linear_combination (-Dn * P ^ j) * this
  · simp only [E]
    norm_num
    have := h2; have d := DS; simp only [a0] at this
    linear_combination (-Dn) * this + d
  · obtain ⟨j, e0, e1, e2⟩ : ∃ j : ℕ, m.natAbs = j + 1 ∧ (m - 1).natAbs = j ∧
        (m + 1).natAbs = j + 2 := ⟨m.natAbs - 1, by omega, by omega, by omega⟩
    simp only [E, e0, e1, e2, if_neg hm.ne']
    have := hq; simp only [a0] at this
    linear_combination (-Dn * P ^ j) * this

noncomputable def G (k : ℤ) : ℚ⟦X⟧ :=
  if k % 2 = 0 then E (k / 2) else X * (E (k / 2) + E (k / 2 + 1))

def preds (k : ℤ) : Finset ℤ := if k % 2 = 0 then {k - 1, k, k + 1} else {k - 1, k + 1}

lemma hG (k : ℤ) : G k = (if k = 0 then 1 else 0) + X * ∑ j ∈ preds k, G j := by
  by_cases hk : k % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [preds, if_pos hk, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have e1 : (2 * m - 1) % 2 ≠ 0 := by omega
    have e2 : (2 * m + 1) % 2 ≠ 0 := by omega
    have e3 : (2 * m - 1) / 2 = m - 1 := by omega
    have e4 : (2 * m + 1) / 2 = m := by omega
    have e5 : 2 * m / 2 = m := by omega
    simp only [G, if_pos hk, if_neg e1, if_neg e2, e3, e4, e5, sub_add_cancel]
    have h0 : (if 2 * m = 0 then (1 : ℚ⟦X⟧) else 0) = if m = 0 then 1 else 0 := by
      by_cases hm : m = 0 <;> simp [hm]
    rw [h0]
    linear_combination hE m
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [preds, if_neg hk, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    have e1 : (2 * m + 1 - 1) % 2 = 0 := by omega
    have e2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have e3 : (2 * m + 1 - 1) / 2 = m := by omega
    have e4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have e5 : (2 * m + 1) / 2 = m := by omega
    have h0 : 2 * m + 1 ≠ 0 := by omega
    simp only [G, if_neg hk, if_pos e1, if_pos e2, e3, e4, e5, if_neg h0]
    ring

lemma coeff_G2 (n : ℕ) : coeff n (G 2) = a n := by
  have hC : constantCoeff (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    simp [map_ofNat]
  have key : X ^ 4 * (Dn * P) = (-X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - 4 * X ^ 5
      + (X ^ 2 - X ^ 3 - 2 * X ^ 4) * S) * (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hC]
    have s := sq_S; have h := h2; have d := DS
    simp only [R, a0] at s h
    linear_combination (X ^ 2 * Dn * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3)) * h
      - (X ^ 2 * Dn * (1 - X - 2 * X ^ 2 - S)) * s
      + (X ^ 2 * S * (1 - X - 2 * X ^ 2 - S)) * d - X ^ 2 * s
  have g2 : G 2 = Dn * P := by simp [G, E]
  rw [a, ← key, coeff_X_pow_mul, g2]

/-- The strings of the entry with s(0) = 0 and s(n) = k. -/
def Adm (n : ℕ) (k : ℤ) (s : Fin (n + 1) → ℤ) : Prop :=
  s 0 = 0 ∧ s (Fin.last n) = k ∧ ∀ i : Fin n, Step (s i.castSucc) (s i.succ)

lemma step_iff (j k : ℤ) : Step j k ↔ j ∈ preds k := by
  simp only [Step, preds, Int.even_iff]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, abs_le,
    abs_eq (zero_le_one' ℤ)] <;> omega

/-- Cutting off the last value. -/
def eqv (n : ℕ) (k : ℤ) : {s : Fin (n + 2) → ℤ // Adm (n + 1) k s} ≃
    Σ j : {j // j ∈ preds k}, {t : Fin (n + 1) → ℤ // Adm n j t} where
  toFun s := ⟨⟨s.1 (Fin.last n).castSucc, (step_iff _ _).1 (by
      have := s.2.2.2 (Fin.last n); rwa [Fin.succ_last, s.2.2.1] at this)⟩,
    ⟨Fin.init s.1, by
      refine ⟨show s.1 (Fin.castSucc 0) = 0 by rw [Fin.castSucc_zero]; exact s.2.1, rfl, fun i => ?_⟩
      have := s.2.2.2 i.castSucc
      rw [Fin.succ_castSucc] at this
      exact this⟩⟩
  invFun x := ⟨Fin.snoc x.2.1 k, by
    refine ⟨?_, by simp, fun i => ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact x.2.2.1
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, x.2.2.2.1]
        exact (step_iff _ _).2 x.1.2
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact x.2.2.2.2 i⟩
  left_inv s := by
    apply Subtype.ext
    have h : s.1 (Fin.last (n + 1)) = k := s.2.2.1
    show Fin.snoc (Fin.init s.1) k = s.1
    calc Fin.snoc (Fin.init s.1) k = Fin.snoc (Fin.init s.1) (s.1 (Fin.last (n + 1))) := by
          rw [h]
      _ = s.1 := Fin.snoc_init_self s.1
  right_inv x := by
    rcases x with ⟨⟨j, hj⟩, ⟨t, ht⟩⟩
    obtain rfl : j = t (Fin.last n) := ht.2.1.symm
    refine Sigma.subtype_ext ?_ ?_
    · exact Subtype.ext (Fin.snoc_castSucc (α := fun _ => ℤ) k t (Fin.last n))
    · exact Fin.init_snoc (α := fun _ => ℤ) k t

lemma count (n : ℕ) : ∀ k : ℤ, Finite {s : Fin (n + 1) → ℤ // Adm n k s} ∧
    (Nat.card {s : Fin (n + 1) → ℤ // Adm n k s} : ℚ) = coeff n (G k) := by
  induction n with
  | zero =>
    intro k
    have sub : Subsingleton {s : Fin 1 → ℤ // Adm 0 k s} :=
      ⟨fun x y => Subtype.ext (funext fun i => by
        rw [Subsingleton.elim i 0, x.2.1, y.2.1])⟩
    refine ⟨Finite.of_subsingleton, ?_⟩
    rw [hG k]
    by_cases hk : k = 0
    · subst hk
      rw [Nat.card_eq_one_iff_unique.2 ⟨sub, ⟨⟨fun _ => 0, rfl, rfl, fun i => i.elim0⟩⟩⟩]
      simp
    · have : IsEmpty {s : Fin 1 → ℤ // Adm 0 k s} :=
        ⟨fun x => hk (x.2.2.1.symm.trans x.2.1)⟩
      rw [Nat.card_of_isEmpty]
      simp [hk]
  | succ n ih =>
    intro k
    have : ∀ j, Finite {t : Fin (n + 1) → ℤ // Adm n j t} := fun j => (ih j).1
    refine ⟨Finite.of_equiv _ (eqv n k).symm, ?_⟩
    rw [Nat.card_congr (eqv n k), Nat.card_sigma]
    push_cast
    rw [Finset.sum_coe_sort (preds k) (fun j => (Nat.card {t : Fin (n + 1) → ℤ // Adm n j t} : ℚ))]
    simp_rw [(ih _).2]
    rw [hG k, map_add, coeff_succ_X_mul, map_sum]
    split_ifs <;> simp

end A026571C2Aux

open A026571C2Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a026571_c2.main := by
  refine ⟨part_one, fun n => ?_⟩
  have := (count n 2).2
  rw [coeff_G2] at this
  exact this
