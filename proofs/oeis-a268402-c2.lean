import OMAStatements.S_oeis_a268402_c2
import Mathlib

namespace OMA.P_oeis_a268402_c2

open OMA.S_oeis_a268402_c2 PowerSeries

/-! ## Step lists and the bounce counter -/

/-- All step lists of length `m`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (m + 1) => (ws m).map (List.cons Step.E) ++ (ws m).map (List.cons Step.N)

lemma mem_ws : ∀ (m : ℕ) (w : List Step), w ∈ ws m ↔ w.length = m
  | 0, w => by cases w <;> simp [ws]
  | (m + 1), [] => by simp [ws]
  | (m + 1), (s :: q) => by
    have ih := mem_ws m q
    cases s <;> simp [ws, ih]

theorem nodup_ws : ∀ m, (ws m).Nodup
  | 0 => by simp [ws]
  | (m + 1) => by
    have h0 := nodup_ws m
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]

/-- Height from `h`: `h` plus the number of east steps minus the number of north steps. -/
def ht (h : ℤ) (w : List Step) : ℤ := h + (w.count Step.E : ℤ) - (w.count Step.N : ℤ)

lemma ht_E (h : ℤ) (w : List Step) : ht h (Step.E :: w) = ht (h + 1) w := by
  simp [ht, List.count_cons]; ring

lemma ht_N (h : ℤ) (w : List Step) : ht h (Step.N :: w) = ht (h - 1) w := by
  simp [ht, List.count_cons]; ring

/-- The bounce-to-the-right counter, reading the steps from a point of height `h`; `b` records
whether the step before was north. -/
def bc : ℤ → Bool → List Step → ℕ
  | _, _, [] => 0
  | h, b, Step.E :: w => (if h = 0 ∧ b = true then 1 else 0) + bc (h + 1) false w
  | h, _, Step.N :: w => bc (h - 1) true w

/-- Bounces to the right inside `w`, read from height `h`. -/
def cnt (h : ℤ) (w : List Step) : ℕ :=
  (List.range w.length).countP (fun j => decide (w[j]? = some Step.N ∧ w[j + 1]? = some Step.E ∧
    h + ((w.take (j + 1)).count Step.E : ℤ) - ((w.take (j + 1)).count Step.N : ℤ) = 0))

lemma cnt_cons (h : ℤ) (s : Step) (w : List Step) :
    cnt h (s :: w) = cnt (ht h [s]) w +
      (if s = Step.N ∧ w.head? = some Step.E ∧ ht h [s] = 0 then 1 else 0) := by
  unfold cnt
  rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro j _
    simp only [Function.comp_apply, List.getElem?_cons_succ, List.take_succ_cons,
      List.count_cons, decide_eq_true_eq, ht]
    cases s <;> simp <;> intros <;> omega
  · cases s <;> cases w <;> simp [ht]

lemma bc_eq : ∀ (w : List Step) (h : ℤ) (b : Bool),
    bc h b w = cnt h w + (if h = 0 ∧ b = true ∧ w.head? = some Step.E then 1 else 0)
  | [], h, b => by simp [bc, cnt]
  | (Step.E :: w), h, b => by
    rw [bc, bc_eq w, cnt_cons]
    have e : ht h [Step.E] = h + 1 := by simp [ht]
    rw [e]
    simp
    exact Nat.add_comm _ _
  | (Step.N :: w), h, b => by
    rw [bc, bc_eq w, cnt_cons]
    have e : ht h [Step.N] = h - 1 := by simp [ht]
    rw [e]
    simp
    by_cases p : h - 1 = 0 <;> simp [p]

lemma bouncesRight_eq (w : List Step) : bouncesRight w = bc 0 false w := by
  rw [bc_eq]
  simp only [Bool.false_eq_true, false_and, and_false, if_false, add_zero]
  unfold bouncesRight cnt
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq, zero_add]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩

/-! ## The counts by number of steps, height, flag and number of bounces -/

def g (m : ℕ) (h : ℤ) (b : Bool) (k : ℕ) : ℕ :=
  (ws m).countP (fun w => decide (ht h w = 0 ∧ bc h b w = k))

/-- 1 when a bounce is counted at an east step from height `h` with flag `b`. -/
def e (h : ℤ) (b : Bool) : ℕ := if h = 0 ∧ b = true then 1 else 0

lemma g_zero (h : ℤ) (b : Bool) (k : ℕ) : g 0 h b k = if h = 0 ∧ k = 0 then 1 else 0 := by
  classical
  simp only [g, ws, ht, bc]
  by_cases h1 : h = 0 <;> by_cases h2 : k = 0 <;> simp [h1, h2, eq_comm, bc]

lemma g_succ (m : ℕ) (h : ℤ) (b : Bool) (k : ℕ) :
    g (m + 1) h b k = (if e h b ≤ k then g m (h + 1) false (k - e h b) else 0) +
      g m (h - 1) true k := by
  simp only [g, ws, List.countP_append, List.countP_map]
  congr 1
  · by_cases h0 : h = 0 ∧ b = true
    · have he : e h b = 1 := by simp only [e, if_pos h0]
      rw [he]
      split_ifs with hk
      · apply List.countP_congr
        intro w _
        simp only [Function.comp_apply, decide_eq_true_eq, ht_E, bc, if_pos h0]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · rw [List.countP_eq_zero]
        intro w _
        simp only [Function.comp_apply, decide_eq_true_eq, ht_E, bc, if_pos h0]
        omega
    · have he : e h b = 0 := by simp only [e, if_neg h0]
      rw [he, if_pos (Nat.zero_le _)]
      apply List.countP_congr
      intro w _
      simp only [Function.comp_apply, decide_eq_true_eq, ht_E, bc, if_neg h0, zero_add,
        Nat.sub_zero]
  · apply List.countP_congr
    intro w _
    simp only [Function.comp_apply, decide_eq_true_eq, ht_N, bc]

end OMA.P_oeis_a268402_c2

namespace OMA.P_oeis_a268402_c2

open OMA.S_oeis_a268402_c2 PowerSeries

/-! ## Generating functions of the counts -/

noncomputable def Φ (k : ℕ) (h : ℤ) (b : Bool) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h b k : ℚ)

noncomputable def δ (k : ℕ) (h : ℤ) : ℚ⟦X⟧ := if h = 0 ∧ k = 0 then 1 else 0

/-- The first-step recursion, right-hand side, for a family `D`. -/
noncomputable def R (D : ℕ → ℤ → Bool → ℚ⟦X⟧) (k : ℕ) (h : ℤ) (b : Bool) : ℚ⟦X⟧ :=
  (if e h b ≤ k then D (k - e h b) (h + 1) false else 0) + D k (h - 1) true

lemma Φ_rec (k : ℕ) (h : ℤ) (b : Bool) : Φ k h b = δ k h + X * R Φ k h b := by
  ext n
  rcases n with _ | m
  · rw [map_add, coeff_zero_X_mul, add_zero]
    simp only [Φ, coeff_mk, g_zero, δ]
    split_ifs <;> simp
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 1) (δ k h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ, zero_add]
    simp only [Φ, coeff_mk, g_succ, R]
    split_ifs <;> simp

lemma uniq (D : ℕ → ℤ → Bool → ℚ⟦X⟧) (hD : ∀ k h b, D k h b = X * R D k h b) :
    ∀ k h b, D k h b = 0 := by
  have hd : ∀ n : ℕ, ∀ k h b, X ^ n ∣ D k h b := by
    intro n
    induction n with
    | zero => intro k h b; simp
    | succ n ih =>
      intro k h b
      rw [hD k h b, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      unfold R
      apply dvd_add
      · split_ifs
        · exact ih _ _ _
        · exact dvd_zero _
      · exact ih _ _ _
  intro k h b
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) k h b)) n (by omega)
  simpa using this

/-! ## The closed forms -/

noncomputable def Cq : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma hCq : Cq = 1 + X * Cq ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [Cq]
  linear_combination -h

/-- One excursion off the diagonal (x per pair of steps): x C(x). -/
noncomputable def Bx : ℚ⟦X⟧ := X * Cq

lemma hBx : Bx = X + Bx ^ 2 := by
  unfold Bx
  linear_combination X * hCq

lemma Bx_c0 : coeff 0 Bx = 0 := by simp [Bx]

noncomputable def ax : ℚ⟦X⟧ := 1 - Bx - Bx ^ 2

lemma ax_c0 : constantCoeff ax = 1 := by
  have h : constantCoeff Bx = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact Bx_c0
  simp [ax, h]

noncomputable def aix : ℚ⟦X⟧ := ax⁻¹

lemma hax : ax * aix = 1 := PowerSeries.mul_inv_cancel _ (by rw [ax_c0]; exact one_ne_zero)

noncomputable def AC : ℚ⟦X⟧ := expand 2 two_ne_zero Cq

lemma hAC : AC = 1 + X ^ 2 * AC ^ 2 := by
  have h := congrArg (expand 2 two_ne_zero (R := ℚ)) hCq
  simp only [map_add, map_mul, map_pow, expand_X, map_one] at h
  exact h

/-- First passage from height 1 to height 0 (z per step). -/
noncomputable def Pz : ℚ⟦X⟧ := X * AC

lemma hP : Pz = X * (Pz ^ 2 + 1) := by
  unfold Pz
  linear_combination X * hAC

noncomputable def Bz : ℚ⟦X⟧ := expand 2 two_ne_zero Bx

noncomputable def aiz : ℚ⟦X⟧ := expand 2 two_ne_zero aix

lemma hBz : Bz = X * Pz := by
  simp only [Bz, Bx, Pz, AC, map_mul, expand_X]
  ring

lemma haz : (1 - Bz - Bz ^ 2) * aiz = 1 := by
  have h := congrArg (expand 2 two_ne_zero (R := ℚ)) hax
  simpa only [ax, Bz, aiz, map_mul, map_sub, map_pow, map_one] using h

noncomputable def cz : ℚ⟦X⟧ := Bz - Bz ^ 2

lemma hcz : cz = Bz - Bz ^ 2 := rfl

noncomputable def ZT (k : ℕ) : ℚ⟦X⟧ := cz ^ k * aiz ^ (k + 1)

noncomputable def ZF : ℕ → ℚ⟦X⟧
  | 0 => (1 + Bz) * aiz
  | (k + 1) => Bz ^ 2 * cz ^ k * aiz ^ (k + 2)

noncomputable def Ψ (k : ℕ) (h : ℤ) (b : Bool) : ℚ⟦X⟧ :=
  if 0 < h then Pz ^ h.natAbs * ZT k else if h < 0 then Pz ^ h.natAbs * ZF k else
    if b then ZT k else ZF k

lemma Ψ_pos (k m : ℕ) (b : Bool) : Ψ k ((m + 1 : ℕ) : ℤ) b = Pz ^ (m + 1) * ZT k := by
  rw [Ψ, if_pos (by omega), Int.natAbs_natCast]

lemma Ψ_negs (k m : ℕ) (b : Bool) : Ψ k (-((m + 1 : ℕ) : ℤ)) b = Pz ^ (m + 1) * ZF k := by
  rw [Ψ, if_neg (by omega), if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast]

lemma Ψ_nat (k m : ℕ) : Ψ k (m : ℤ) true = Pz ^ m * ZT k := by
  rcases m with _ | m
  · simp [Ψ]
  · exact Ψ_pos k m true

lemma Ψ_negnat (k m : ℕ) : Ψ k (-(m : ℤ)) false = Pz ^ m * ZF k := by
  rcases m with _ | m
  · simp [Ψ]
  · exact Ψ_negs k m false

lemma Ψ_rec0 (k : ℕ) (b : Bool) : Ψ k 0 b = δ k 0 + X * R Ψ k 0 b := by
  have h0 : Ψ k 0 b = if b then ZT k else ZF k := by simp [Ψ]
  rw [h0]
  unfold R
  rw [show (0 : ℤ) + 1 = ((0 + 1 : ℕ) : ℤ) by norm_num,
    show (0 : ℤ) - 1 = -((0 + 1 : ℕ) : ℤ) by norm_num, Ψ_negs]
  cases b
  · have he : e 0 false = 0 := by simp [e]
    rw [he, if_pos (Nat.zero_le _), Nat.sub_zero, Ψ_pos]
    simp only [Bool.false_eq_true, if_false]
    rcases k with _ | k
    · simp only [δ, and_self, if_true, ZF, ZT]
      linear_combination haz + (2 + Bz) * aiz * hBz
    · simp only [δ, show ¬ (k + 1 = 0) by omega, and_false, if_false, ZF, ZT, zero_add]
      linear_combination (cz ^ (k + 1) * aiz ^ (k + 1 + 1) + Bz ^ 2 * cz ^ k * aiz ^ (k + 2)) * hBz -
        Bz * cz ^ k * aiz ^ (k + 2) * hcz
  · have he : e 0 true = 1 := by simp [e]
    rw [he]
    simp only [if_true]
    rcases k with _ | k
    · simp only [δ, and_self, if_true, ZF, ZT, show ¬ (1 ≤ 0) by omega, if_false]
      linear_combination haz + (1 + Bz) * aiz * hBz
    · rw [if_pos (by omega), show k + 1 - 1 = k by omega, Ψ_pos]
      simp only [δ, show ¬ (k + 1 = 0) by omega, and_false, if_false, ZF, ZT, zero_add]
      linear_combination (cz ^ k * aiz ^ (k + 1) + Bz ^ 2 * cz ^ k * aiz ^ (k + 2)) * hBz +
        cz ^ k * aiz ^ (k + 1) * Bz * haz + cz ^ k * aiz ^ (k + 2) * hcz

lemma Ψ_rec (k : ℕ) (h : ℤ) (b : Bool) : Ψ k h b = δ k h + X * R Ψ k h b := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg h
  · rcases n with _ | n
    · simpa using Ψ_rec0 k b
    · have he : e ((n + 1 : ℕ) : ℤ) b = 0 := by simp only [e]; rw [if_neg (by omega)]
      unfold R
      rw [he, if_pos (Nat.zero_le _), Nat.sub_zero,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, Ψ_pos, Ψ_pos, Ψ_nat]
      simp only [δ, show ¬ (((n + 1 : ℕ) : ℤ) = 0) by omega, false_and, if_false, zero_add]
      linear_combination Pz ^ n * ZT k * hP
  · rcases n with _ | n
    · simpa using Ψ_rec0 k b
    · have he : e (-((n + 1 : ℕ) : ℤ)) b = 0 := by simp only [e]; rw [if_neg (by omega)]
      unfold R
      rw [he, if_pos (Nat.zero_le _), Nat.sub_zero,
        show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring,
        show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        Ψ_negs, Ψ_negs, Ψ_negnat]
      simp only [δ, show ¬ (-((n + 1 : ℕ) : ℤ) = 0) by omega, false_and, if_false, zero_add]
      linear_combination Pz ^ n * ZF k * hP

lemma R_sub (k : ℕ) (h : ℤ) (b : Bool) :
    R (fun k h b => Φ k h b - Ψ k h b) k h b = R Φ k h b - R Ψ k h b := by
  unfold R
  split_ifs <;> ring

lemma Φ_eq (k : ℕ) (h : ℤ) (b : Bool) : Φ k h b = Ψ k h b := by
  have := uniq (fun k h b => Φ k h b - Ψ k h b) (fun k h b => by
    rw [R_sub]
    have e1 := Φ_rec k h b
    have e2 := Ψ_rec k h b
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this k h b)

/-- The g.f. of the entry, in terms of the Catalan series: B^2 (B - B^2)^3 / (1 - B - B^2)^5
with B = x C(x). -/
noncomputable def Hx : ℚ⟦X⟧ := Bx ^ 2 * (Bx - Bx ^ 2) ^ 3 * aix ^ 5

lemma g_eq_coeff (n : ℕ) : (g (2 * n) 0 false 4 : ℚ) = coeff n Hx := by
  have h := congrArg (coeff (2 * n)) (Φ_eq 4 0 false)
  have hz : Ψ 4 0 false = expand 2 two_ne_zero Hx := by
    simp only [Ψ, lt_self_iff_false, if_false, Bool.false_eq_true, ZF, Hx, cz, Bz, aiz, map_mul,
      map_pow, map_sub]
  rw [hz, coeff_expand_mul] at h
  simpa [Φ] using h

end OMA.P_oeis_a268402_c2

namespace OMA.P_oeis_a268402_c2

open OMA.S_oeis_a268402_c2 PowerSeries

/-! ## Counting the named paths -/

lemma count_EN : ∀ w : List Step, w.count Step.E + w.count Step.N = w.length
  | [] => by simp
  | (s :: w) => by
    have := count_EN w
    cases s <;> simp [List.count_cons] <;> omega

lemma paths_eq_g (n : ℕ) : paths n = g (2 * n) 0 false 4 := by
  have hs : {w : List Step | w.length = 2 * n ∧ w.count Step.E = n ∧ bouncesRight w = 4} =
      ↑(((ws (2 * n)).filter (fun w => decide (ht 0 w = 0 ∧ bc 0 false w = 4))).toFinset) := by
    ext w
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
    simp only [bouncesRight_eq, ht]
    have := count_EN w
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
  rw [paths, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((nodup_ws _).filter _), g,
    List.countP_eq_length_filter]

/-! ## The entry's g.f. is `Hx` -/

lemma alg {A : Type*} [CommRing A] (B ai x S : A) (hS : S = 1 - 2 * B) (hX : x = B - B ^ 2)
    (ha : (1 - B - B ^ 2) * ai = 1) :
    B ^ 2 * (B - B ^ 2) ^ 3 * ai ^ 5 * (2 * (1 - S + (S - 5) * x) ^ 5) =
      -((S - 1) ^ 5 * x ^ 3 * (S - 1 + 2 * x)) := by
  subst hS hX
  linear_combination (-64 * B ^ 7 * (B - B ^ 2) ^ 3 * (((1 - B - B ^ 2) * ai) ^ 4 +
    ((1 - B - B ^ 2) * ai) ^ 3 + ((1 - B - B ^ 2) * ai) ^ 2 + (1 - B - B ^ 2) * ai + 1)) * ha

lemma hXB : (X : ℚ⟦X⟧) = Bx - Bx ^ 2 := by linear_combination -hBx

lemma Bx_cc : constantCoeff Bx = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact Bx_c0

lemma T_cc : constantCoeff (1 - 2 * Bx) = 1 := by
  simp [Bx_cc]

lemma T_sq : (1 - 2 * Bx) ^ 2 = 1 - 4 * X := by linear_combination (-4) * hBx

lemma S_eq (S : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X) (h0 : coeff 0 S = 1) : S = 1 - 2 * Bx := by
  have hm : (S - (1 - 2 * Bx)) * (S + (1 - 2 * Bx)) = 0 := by linear_combination h1 - T_sq
  have hc : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hne : S + (1 - 2 * Bx) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_add, hc, T_cc, map_zero] at this
    norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hne)

lemma Bx_ne : Bx ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp [Bx, Cq, coeff_map, catalanSeries_coeff] at this

lemma ax_ne : ax ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [ax_c0, map_zero] at this
  exact one_ne_zero this

lemma D_ne (S : ℚ⟦X⟧) (hS : S = 1 - 2 * Bx) : (2 * (1 - S + (S - 5) * X) ^ 5 : ℚ⟦X⟧) ≠ 0 := by
  have e : 1 - S + (S - 5) * X = -2 * Bx * ax := by
    rw [hS]
    unfold ax
    linear_combination (4 + 2 * Bx) * hBx
  rw [e]
  refine mul_ne_zero (show (2 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [← map_ofNat C]))
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ?_ Bx_ne) ax_ne))
  exact ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])

lemma G_eq (S G : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X) (h0 : coeff 0 S = 1)
    (h2 : G * (2 * (1 - S + (S - 5) * X) ^ 5) = -((S - 1) ^ 5 * X ^ 3 * (S - 1 + 2 * X))) :
    G = Hx := by
  have hS := S_eq S h1 h0
  apply mul_right_cancel₀ (D_ne S hS)
  rw [h2, Hx]
  exact (alg Bx aix X S hS hXB hax).symm

lemma paths_coeff (n : ℕ) : (paths n : ℚ) = coeff n Hx := by
  rw [paths_eq_g, g_eq_coeff]

/-! ## The entry's symmetry comment -/

/-- Exchange east and north steps. -/
def sw : Step → Step
  | Step.E => Step.N
  | Step.N => Step.E

lemma sw_sw (s : Step) : sw (sw s) = s := by cases s <;> rfl

lemma sw_inj : Function.Injective sw := fun a b h => by rw [← sw_sw a, h, sw_sw]

lemma map_sw_sw (w : List Step) : (w.map sw).map sw = w := by
  simp [List.map_map, Function.comp_def, sw_sw]

lemma count_sw (s : Step) (w : List Step) : (w.map sw).count (sw s) = w.count s :=
  List.count_map_of_injective _ _ sw_inj _

lemma bouncesLeft_sw (w : List Step) : bouncesLeft (w.map sw) = bouncesRight w := by
  unfold bouncesLeft bouncesRight
  rw [List.length_map]
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq, List.getElem?_map, ← List.map_take]
  have c1 := count_sw Step.E (w.take (j + 1))
  have c2 := count_sw Step.N (w.take (j + 1))
  simp only [sw] at c1 c2
  rw [c1, c2]
  cases w[j]? with
  | none => simp
  | some a =>
    cases w[j + 1]? with
    | none => simp
    | some b => cases a <;> cases b <;> simp [sw, eq_comm]

lemma pathsLeft_eq (n : ℕ) : pathsLeft n = paths n := by
  have hs : {w : List Step | w.length = 2 * n ∧ w.count Step.E = n ∧ bouncesLeft w = 4} =
      (List.map sw) '' {w : List Step | w.length = 2 * n ∧ w.count Step.E = n ∧
        bouncesRight w = 4} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨w.map sw, ⟨by simp [h1], ?_, ?_⟩, map_sw_sw w⟩
      · have c := count_sw Step.N w
        simp only [sw] at c
        have := count_EN w
        omega
      · rw [← bouncesLeft_sw, map_sw_sw]
        exact h3
    · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by simp [h1], ?_, by rw [bouncesLeft_sw]; exact h3⟩
      have c := count_sw Step.N v
      simp only [sw] at c
      have := count_EN v
      omega
  rw [pathsLeft, hs, Set.ncard_image_of_injective _ (List.map_injective_iff.2 sw_inj), paths]

/-! ## The former edition's conjunct (the proof of oeis-a268402 on upstream main, copied) -/

lemma implicit_deriv {S T V : ℚ⟦X⟧} (q : T = V*S) :
    2*S^2*V*d⁄dX ℚ T = (2*S^2*d⁄dX ℚ V + V*d⁄dX ℚ (S^2))*T := by
  rw [q];simp;ring

set_option maxHeartbeats 700000 in
theorem parent_rec : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
      coeff 0 S = 1 →
      G * (2 * (1 - S + (S - 5) * X) ^ 5) = -((S - 1) ^ 5 * X ^ 3 * (S - 1 + 2 * X)) →
      ∀ n : ℕ, 4 ≤ n →
        (9270 - 5769 * (n : ℚ) + 1058 * (n : ℚ) ^ 2 - 55 * (n : ℚ) ^ 3) * coeff n G + (-5742 + 6969 * (n : ℚ) - 840 * (n : ℚ) ^ 2 - 55 * (n : ℚ) ^ 3) * coeff (n - 1) G +
          (-163614 + 138815 * (n : ℚ) - 37532 * (n : ℚ) ^ 2 + 3135 * (n : ℚ) ^ 3) * coeff (n - 2) G + (391386 - 343985 * (n : ℚ) + 93072 * (n : ℚ) ^ 2 - 7645 * (n : ℚ) ^ 3) * coeff (n - 3) G +
          (34020 - 39798 * (n : ℚ) + 15426 * (n : ℚ) ^ 2 - 1980 * (n : ℚ) ^ 3) * coeff (n - 4) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  -- Rationalize before raising to the fifth power.
  let B := 1+S-(S+5)*X
  have e : (1-S+(S-5)*X)*B = 4*X*(X^2+4*X-1) := by
    unfold B;linear_combination -(1-X)^2*h1
  have j : (S-1)*B = 4*X*(X-S) := by
    unfold B;linear_combination (1-X)*h1
  have w : 2*(X^2+4*X-1)^5*G = -((X-S)^5*X^3*(S-1+2*X)) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (mul_ne_zero
      (show (4 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [←map_ofNat C])) X_ne_zero))
    calc
      _ = (G*(2*(1-S+(S-5)*X)^5))*B^5 := by rw [show (G*(2*(1-S+(S-5)*X)^5))*B^5 = 2*((1-S+(S-5)*X)*B)^5*G by ring,e];ring
      _ = _ := by rw [h2];rw [show (4*X)^5*(-((X-S)^5*X^3*(S-1+2*X))) =
        -((4*X*(X-S))^5*X^3*(S-1+2*X)) by ring,←j];ring
  have hD : 2*(X^2+4*X-1)^5*G-(X^3-7*X^4+8*X^5+26*X^6-55*X^7+61*X^8-2*X^9) =
      (-X^3+5*X^4-2*X^5+2*X^6-45*X^7+9*X^8)*S := by
    rw [w]
    linear_combination X^3*(S^4-(3*X+1)*S^3+(X+1)*S^2+(10*X^3+2*X^2+X-1)*S-
      15*X^4+10*X^3-4*X^2-3*X+1)*h1
  have L := implicit_deriv hD
  simp [h1,z] at L
  have h : d⁄dX ℚ G * (-X + 13*X^2 - 57*X^3 + 89*X^4 - 71*X^5 + 391*X^6 - 739*X^7 - 45*X^8 + 36*X^9) + G * (3 - 26*X + 63*X^2 - 72*X^3 + 511*X^4 - 1874*X^5 + 2377*X^6 - 972*X^7 + 54*X^8) = -2*X^5 + 18*X^6 - 18*X^7 :=
    mul_left_cancel₀ (show (X^2*(-4*(X^2+4*X-1)^4) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [←map_ofNat C]))) (by linear_combination L)
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (-55*X^3 - 55*X^4 + 3135*X^5 - 7645*X^6 - 1980*X^7) + (d⁄dX ℚ) (d⁄dX ℚ G) * (893*X^2 - 1170*X^3 - 9317*X^4 + 1332*X^5 - 14274*X^6) + d⁄dX ℚ G * (-4766*X + 4064*X^2 + 10720*X^3 + 24654*X^4 - 21744*X^5) + G * (9270 + 332*X - 11032*X^2 - 9336*X^3 - 5076*X^4) = 0 :=
    mul_left_cancel₀ (show (1 - 10*X + 29*X^2 - 24*X^3 + 114*X^4 - 476*X^5 + 274*X^6 - 216*X^7 + 2061*X^8 - 810*X^9 + 81*X^10 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [←map_ofNat C])) (by linear_combination (3090 - 11272*X - 37450*X^2 + 12816*X^3 + 179694*X^4 + 774360*X^5 - 196182*X^6)*h + (-838*X + 856*X^2 + 18624*X^3 - 7192*X^4 - 37422*X^5 - 241488*X^6 + 54756*X^7)*d1 + (55*X^2 + 220*X^3 - 2365*X^4 + 880*X^5 + 1485*X^6 + 21780*X^7 - 4455*X^8)*d2)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ←map_ofNat C] at h ⊢ <;>
  linarith

end OMA.P_oeis_a268402_c2

open OMA.P_oeis_a268402_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a268402_c2.main := by
  refine ⟨parent_rec, fun S G h1 h0 h2 n => ?_, pathsLeft_eq, fun n hn => ?_⟩
  · rw [G_eq S G h1 h0 h2, paths_coeff]
  · have hc0 : coeff 0 (1 - 2 * Bx) = 1 := by rw [coeff_zero_eq_constantCoeff_apply, T_cc]
    have hG0 : Hx * (2 * (1 - (1 - 2 * Bx) + ((1 - 2 * Bx) - 5) * X) ^ 5) =
        -(((1 - 2 * Bx) - 1) ^ 5 * X ^ 3 * ((1 - 2 * Bx) - 1 + 2 * X)) :=
      alg Bx aix X (1 - 2 * Bx) rfl hXB hax
    simp only [paths_coeff]
    exact parent_rec (1 - 2 * Bx) Hx T_sq hc0 hG0 n hn
