import OMAStatements.S_oeis_a026031_c2
import Mathlib

namespace OMA.P_oeis_a026031_c2

open OMA.S_oeis_a026031_c2 PowerSeries

lemma R_nil (h : ℕ) : Reach h [] ↔ h = 7 := by simp [Reach]

lemma R_up (h : ℕ) (p : List Bool) : Reach h (true :: p) ↔ Reach (h + 1) p := by simp [Reach]

lemma R_dn0 (p : List Bool) : ¬ Reach 0 (false :: p) := by simp [Reach]

lemma R_dn (h : ℕ) (p : List Bool) : Reach (h + 1) (false :: p) ↔ Reach h p := by simp [Reach]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Bool)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons true) ++ (ws n).map (List.cons false)

lemma mem_ws : ∀ (n : ℕ) (p : List Bool), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]

open Classical in
/-- The number of step lists of length `m` with `Reach h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (Reach h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 7 then 1 else 0 := by
  classical
  by_cases hh : h = 7 <;> simp [g, ws, R_nil, hh]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = g m (h + 1) + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : (fun p => decide (Reach h (true :: p))) = fun p => decide (Reach (h + 1) p) := by
    funext p
    simp [R_up]
  have e2 : List.countP (fun p => decide (Reach h (false :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (Reach (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [R_dn0]
    · simp [R_dn]
  rw [e1, e2]

/-- Two steps at a time, at the odd heights 2j + 1. -/
lemma g_two (m j : ℕ) :
    g (m + 2) (2 * j + 1) = g m (2 * (j + 1) + 1) + 2 * g m (2 * j + 1) +
      (if j = 0 then 0 else g m (2 * (j - 1) + 1)) := by
  rw [g_succ, g_succ, g_succ]
  rcases j with _ | j
  · simp
    omega
  · simp only [show ¬ (2 * (j + 1) + 1 = 0) by omega, show ¬ (2 * (j + 1) + 1 + 1 = 0) by omega,
      show ¬ (2 * (j + 1) + 1 - 1 = 0) by omega, if_false, show ¬ (j + 1 = 0) by omega]
    have e1 : 2 * (j + 1) + 1 + 1 + 1 = 2 * (j + 1 + 1) + 1 := by ring
    have e2 : 2 * (j + 1) + 1 + 1 - 1 = 2 * (j + 1) + 1 := by omega
    have e3 : 2 * (j + 1) + 1 - 1 + 1 = 2 * (j + 1) + 1 := by omega
    have e4 : 2 * (j + 1) + 1 - 1 - 1 = 2 * (j + 1 - 1) + 1 := by omega
    rw [e1, e2, e3, e4]
    ring

lemma g_odd_zero_len (j : ℕ) : g 0 (2 * j + 1) = if j = 3 then 1 else 0 := by
  by_cases hj : j = 3
  · subst hj
    rw [g_zero]
    simp
  · rw [g_zero, if_neg (by omega), if_neg hj]

/-- The generating function (in x, one x for two steps) of the walks from height 2j + 1. -/
noncomputable def Φ (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (g (2 * n) (2 * j + 1) : ℚ)

noncomputable def c2 (j : ℕ) : ℚ⟦X⟧ := if j = 0 then 0 else 1
noncomputable def δ (j : ℕ) : ℚ⟦X⟧ := if j = 3 then 1 else 0

lemma Φ_rec (j : ℕ) :
    Φ j = δ j + X * (Φ (j + 1) + 2 * Φ j + c2 j * Φ (j - 1)) := by
  ext n
  rcases n with _ | n
  · have h0 : coeff 0 (Φ j) = if j = 3 then 1 else 0 := by
      simp only [Φ, coeff_mk, Nat.mul_zero, g_odd_zero_len]
      split_ifs <;> simp
    rw [h0]
    by_cases hj : j = 3 <;> simp [δ, hj]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (n + 1) (δ j) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ, zero_add]
    have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
    simp only [Φ, coeff_mk, h2]
    rw [g_two]
    by_cases h0 : j = 0
    · simp [c2, h0, ← map_ofNat PowerSeries.C]
    · simp [c2, h0, ← map_ofNat PowerSeries.C]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ j, D j = X * (D (j + 1) + 2 * D j + c2 j * D (j - 1))) :
    ∀ j, D j = 0 := by
  have hd : ∀ n : ℕ, ∀ j, X ^ n ∣ D j := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [hD j, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (j + 1)) (Dvd.dvd.mul_left (ih j) _))
        (Dvd.dvd.mul_left (ih (j - 1)) _)
  intro j
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) j)) n (by omega)
  simpa using this

section Sol

variable (T : ℚ⟦X⟧)

/-- The Green's function factor 1/(1 - 2xT). -/
noncomputable def K : ℚ⟦X⟧ := (1 - 2 * X * T)⁻¹

lemma K_mul : K T * (1 - 2 * X * T) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The candidate solution K (t^|3 - j| - t^(j + 5)) with t = x T^2. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => K T * ((X * T ^ 2) ^ 3 - (X * T ^ 2) ^ 5)
  | 1 => K T * ((X * T ^ 2) ^ 2 - (X * T ^ 2) ^ 6)
  | 2 => K T * ((X * T ^ 2) - (X * T ^ 2) ^ 7)
  | 3 => K T * (1 - (X * T ^ 2) ^ 8)
  | (k + 4) => K T * ((X * T ^ 2) ^ (k + 1) - (X * T ^ 2) ^ (k + 9))

lemma Ψ_rec (hT : T = 1 + X * T ^ 2) (j : ℕ) :
    Ψ T j = δ j + X * (Ψ T (j + 1) + 2 * Ψ T j + c2 j * Ψ T (j - 1)) := by
  have hK := K_mul T
  -- t = x (1 + t)^2 for t = x T^2
  have ht : X * T ^ 2 = X * (1 + X * T ^ 2) ^ 2 := by rw [← hT]
  rcases j with _ | _ | _ | _ | _ | k
  · simp only [Ψ, δ, c2, if_true, show ¬ ((0 : ℕ) = 3) by omega, if_false]
    linear_combination (K T * (X * T ^ 2) ^ 2 * (1 - (X * T ^ 2) ^ 2)) * ht
  · simp only [Ψ, δ, c2, show ¬ ((0 + 1 : ℕ) = 3) by omega, show ¬ ((0 + 1 : ℕ) = 0) by omega,
      if_false, show (0 + 1 - 1 : ℕ) = 0 by omega]
    linear_combination (K T * (X * T ^ 2) * (1 - (X * T ^ 2) ^ 4)) * ht
  · simp only [Ψ, δ, c2, show ¬ ((0 + 1 + 1 : ℕ) = 3) by omega,
      show ¬ ((0 + 1 + 1 : ℕ) = 0) by omega, if_false, show (0 + 1 + 1 - 1 : ℕ) = 1 by omega]
    linear_combination (K T * (1 - (X * T ^ 2) ^ 6)) * ht
  · simp only [Ψ, δ, c2, show ((0 + 1 + 1 + 1 : ℕ) = 3) by omega,
      show ¬ ((0 + 1 + 1 + 1 : ℕ) = 0) by omega, if_false, if_true,
      show (0 + 1 + 1 + 1 - 1 : ℕ) = 2 by omega]
    linear_combination hK + (2 * X * K T) * hT - (K T * (X * T ^ 2) ^ 7) * ht
  · simp only [Ψ, δ, c2, show ¬ ((0 + 1 + 1 + 1 + 1 : ℕ) = 3) by omega,
      show ¬ ((0 + 1 + 1 + 1 + 1 : ℕ) = 0) by omega, if_false,
      show (0 + 1 + 1 + 1 + 1 - 1 : ℕ) = 3 by omega]
    linear_combination (K T * (1 - (X * T ^ 2) ^ 8)) * ht
  · simp only [Ψ, δ, c2, show ¬ ((k + 1 + 1 + 1 + 1 + 1 : ℕ) = 3) by omega,
      show ¬ ((k + 1 + 1 + 1 + 1 + 1 : ℕ) = 0) by omega, if_false,
      show (k + 1 + 1 + 1 + 1 + 1 : ℕ) = (k + 1) + 4 by omega,
      show (k + 1 + 4 - 1 : ℕ) = k + 4 by omega]
    linear_combination (K T * (X * T ^ 2) ^ (k + 1) * (1 - (X * T ^ 2) ^ 8)) * ht


lemma Φ_eq_Ψ (hT : T = 1 + X * T ^ 2) (j : ℕ) : Φ j = Ψ T j := by
  have := uniq (fun j => Φ j - Ψ T j) (fun j => by
    have e1 := Φ_rec j
    have e2 := Ψ_rec T hT j
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this j)

lemma Ψ_one (hT : T = 1 + X * T ^ 2) : Ψ T 1 = X ^ 2 * (1 + X ^ 2 * T ^ 4) * T ^ 6 := by
  have hK := K_mul T
  simp only [Ψ]
  linear_combination (K T * (T ^ 10 * X ^ 5 - T ^ 9 * X ^ 4 - T ^ 8 * X ^ 4 + T ^ 6 * X ^ 3
    - T ^ 5 * X ^ 2 - T ^ 4 * X ^ 2)) * hT + (X ^ 2 * (1 + X ^ 2 * T ^ 4) * T ^ 6) * hK

end Sol

lemma a_eq_g (n : ℕ) : a n = g (2 * n) 3 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (Reach 3 p))
  have e : {p : List Bool // p.length = 2 * n ∧ Reach 3 p} ≃ {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

theorem part1 (T : ℚ⟦X⟧) (hT : T = 1 + X * T ^ 2) (n : ℕ) :
    (a n : ℚ) = coeff n (X ^ 2 * (1 + X ^ 2 * T ^ 4) * T ^ 6) := by
  rw [← Ψ_one T hT, ← Φ_eq_Ψ T hT, a_eq_g]
  simp [Φ]

/-! The former edition's series and its recurrence (the argument follows the proof of
oeis-a026031 on upstream main, by the former edition). -/

noncomputable def R : PowerSeries ℚ := 1 - 4 * X

noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

noncomputable def pa (n : ℕ) : ℚ :=
  coeff (n + 6)
    ((1 - 10 * X + 36 * X ^ 2 - 56 * X ^ 3 + 34 * X ^ 4 - 4 * X ^ 5 + (-1 + 8 * X - 22 * X ^ 2 + 24 * X ^ 3 - 8 * X ^ 4) * S)
      * (2 : PowerSeries ℚ)⁻¹)

noncomputable abbrev Dd := d⁄dX ℚ

lemma radical_derivative (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem pa_rec : ∀ n : ℕ, 6 ≤ n →
    ((n : ℚ) + 6) * pa n + (-10 * (n : ℚ) - 40) * pa (n - 1) + (34 * (n : ℚ) + 64) * pa (n - 2)
      + (-44 * (n : ℚ) + 16) * pa (n - 3) + (16 * (n : ℚ) - 40) * pa (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have ha := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have h := radical_derivative S _ _ (sub_eq_of_eq_add' ha)
  have q : (4 - 40*X + 136*X^2 - 176*X^3 + 64*X^4)*Dd A +
      (40 - 288*X + 592*X^2 - 288*X^3)*A = 32*X^7 - 64*X^8 := by
    apply mul_left_cancel₀ (show (2*X - 1 : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa using congrArg constantCoeff hz)
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h
  have c := congrArg (coeff (k + 11)) q
  simp [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative] at c ⊢
  linarith

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

/-- The Catalan g.f.: (1 - S)/(2x). -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 2 * (X * lam) := by
  rw [X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_eq : lam = 1 + X * lam ^ 2 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (lam - 1 - X * lam ^ 2)) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · linear_combination h''

lemma pa_eq (n : ℕ) : pa n = (a n : ℚ) := by
  have h2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hl := lam_eq
  have hS := S_eq
  have key : (1 - 10 * X + 36 * X ^ 2 - 56 * X ^ 3 + 34 * X ^ 4 - 4 * X ^ 5 +
      (-1 + 8 * X - 22 * X ^ 2 + 24 * X ^ 3 - 8 * X ^ 4) * S) * (2 : PowerSeries ℚ)⁻¹ =
      X ^ 6 * (X ^ 2 * (1 + X ^ 2 * lam ^ 4) * lam ^ 6) := by
    linear_combination ((2 : PowerSeries ℚ)⁻¹ * (-1 + 8 * X - 22 * X ^ 2 + 24 * X ^ 3 - 8 * X ^ 4)) * hS +
      ((2 : PowerSeries ℚ)⁻¹ * 2 * (lam ^ 8 * X ^ 9 + lam ^ 7 * X ^ 8 - lam ^ 6 * X ^ 8 + lam ^ 6 * X ^ 7
        - 2 * lam ^ 5 * X ^ 7 + lam ^ 5 * X ^ 6 + 2 * lam ^ 4 * X ^ 7 - 3 * lam ^ 4 * X ^ 6
        + lam ^ 4 * X ^ 5 + 4 * lam ^ 3 * X ^ 6 - 4 * lam ^ 3 * X ^ 5 + lam ^ 3 * X ^ 4
        - 2 * lam ^ 2 * X ^ 6 + 7 * lam ^ 2 * X ^ 5 - 5 * lam ^ 2 * X ^ 4 + lam ^ 2 * X ^ 3
        - 6 * lam * X ^ 5 + 11 * lam * X ^ 4 - 6 * lam * X ^ 3 + lam * X ^ 2 + 2 * X ^ 5
        - 13 * X ^ 4 + 16 * X ^ 3 - 7 * X ^ 2 + X)) * hl +
      (X ^ 6 * (X ^ 2 * (1 + X ^ 2 * lam ^ 4) * lam ^ 6)) * h2
  rw [pa, key, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, part1 lam lam_eq]

end OMA.P_oeis_a026031_c2

open OMA.P_oeis_a026031_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026031_c2.main := by
  refine ⟨part1, fun n hn => ?_⟩
  simp only [← pa_eq]
  exact pa_rec n hn
