import OMAStatements.S_oeis_a005572_c2
import Mathlib

/-
Route. Bala's generating function and the parity claim are the parent's proof (justusklocke-cloud,
pull request 10207), copied into the namespace Parent below. The count: for a start height h, the
walks of length n + 1 from height h split by their first step (four level steps, one up, one down),
so the counts satisfy the first-step recursion; the coefficient of x^n in x^h A(x)^(h+1) satisfies the
same recursion because A = 1 + 4xA + x^2 A^2, which the parent's lemmas give. At h = 0 this is a(n).
-/

namespace OMA.P_oeis_a005572_c2.Parent

open Finset PowerSeries OMA.S_oeis_a005572_c2

lemma a_succ_succ (n : ℕ) :
    a (n + 2) = 4 * a (n + 1) + ∑ i ∈ range (n + 1), a i * a (n - i) := by
  rw [a]
  congr 1
  exact Finset.sum_attach (range (n + 1)) (fun i => a i * a (n - i))

lemma alg_key {R : Type*} [CommRing R] (x d e c g : R) (hd : d = 1 - 2 * x) (hde : e * d = 1)
    (hc : c ^ 2 * (x * e) + 1 = c) (hg : g = e * c ^ 2) :
    g = 1 + x * (4 * g) + x ^ 2 * (g * g) := by
  subst hd
  have hXG : x * g = c - 1 := by rw [hg]; linear_combination hc
  have hDG : (1 - 2 * x) * g = c ^ 2 := by rw [hg]; linear_combination c ^ 2 * hde
  have hX : x * c ^ 2 = (1 - 2 * x) * (c - 1) := by
    linear_combination (1 - 2 * x) * hXG - x * hDG
  have h3 : (1 - 2 * x) * (c ^ 2 + 2 * c - 2) = c ^ 2 := by linear_combination (-2) * hX
  have h4 : g = c ^ 2 + 2 * c - 2 := by
    linear_combination e * (hDG - h3) - (g - (c ^ 2 + 2 * c - 2)) * hde
  linear_combination h4 - (4 + x * g + c - 1) * hXG

lemma uniq (F : PowerSeries ℚ) (hF : F = 1 + X * (4 * F) + X ^ 2 * (F * F)) :
    ∀ n, coeff n F = (a n : ℚ) := by
  have h4 : (4 : PowerSeries ℚ) = C (4 : ℚ) :=
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4).symm
  have h0 : coeff 0 F = 1 := by
    have h := congrArg (coeff 0) hF
    simp at h
    simpa using h
  have h1 : coeff 1 F = 4 := by
    have h := congrArg (coeff 1) hF
    rw [map_add, map_add, h4, coeff_one, coeff_succ_X_mul, coeff_C_mul, h0,
      coeff_X_pow_mul'] at h
    simpa using h
  have hn : ∀ n, coeff (n + 2) F =
      4 * coeff (n + 1) F + ∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 F := by
    intro n
    have h := congrArg (coeff (n + 2)) hF
    rw [map_add, map_add, h4, coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul, coeff_mul,
      coeff_one, if_neg (by omega)] at h
    rw [h]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [h0]; simp [a]
    | 1, _ => rw [h1]; simp [a]
    | n + 2, ih =>
      have hs : ∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 F =
          ∑ k ∈ range (n + 1), (a k : ℚ) * (a (n - k) : ℚ) := by
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (a i : ℚ) * (a j : ℚ)) n]
        apply Finset.sum_congr rfl
        intro p hp
        have hp1 : p.1 + p.2 = n := by simpa using hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      rw [hn n, a_succ_succ, ih (n + 1) (by omega), hs]
      push_cast
      rfl

lemma catalan_eq : catalanGF ^ 2 * X + 1 = catalanGF := by
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa [catalanGF] using h

lemma den_inv : denominator⁻¹ * denominator = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [denominator]

lemma hasSubst_inner : HasSubst innerSeries := by
  apply HasSubst.of_constantCoeff_zero'
  simp [innerSeries]

lemma comp_eq :
    catalanComposition ^ 2 * (X * denominator⁻¹) + 1 = catalanComposition := by
  have h := congrArg (fun f => f.subst innerSeries) catalan_eq
  rw [subst_add hasSubst_inner, subst_mul hasSubst_inner, subst_pow hasSubst_inner,
    subst_X hasSubst_inner] at h
  have h1 : (1 : PowerSeries ℚ).subst innerSeries = (1 : PowerSeries ℚ) := by
    rw [← coe_substAlgHom hasSubst_inner]
    exact map_one _
  rw [h1] at h
  exact h

lemma gf_eq : generatingSeries = denominator⁻¹ * catalanComposition ^ 2 := by
  have hG := alg_key (X : PowerSeries ℚ) denominator denominator⁻¹ catalanComposition
    (denominator⁻¹ * catalanComposition ^ 2) rfl den_inv comp_eq rfl
  ext n
  rw [uniq _ hG n]
  simp [generatingSeries]

lemma sym_even (f : ℕ → ℕ) (m : ℕ) :
    Even (∑ i ∈ range (2 * m + 2), f i * f (2 * m + 1 - i)) := by
  have e : 2 * m + 2 = (m + 1) + (m + 1) := by ring
  rw [e, Finset.sum_range_add]
  have h2 : ∑ x ∈ range (m + 1), f (m + 1 + x) * f (2 * m + 1 - (m + 1 + x)) =
      ∑ x ∈ range (m + 1), f x * f (2 * m + 1 - x) := by
    rw [← Finset.sum_range_reflect (fun x => f x * f (2 * m + 1 - x)) (m + 1)]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have e1 : m + 1 - 1 - x = m - x := by omega
    have e2 : 2 * m + 1 - (m + 1 + x) = m - x := by omega
    have e3 : 2 * m + 1 - (m - x) = m + 1 + x := by omega
    simp only [e1, e2, e3]
    ring
  rw [h2]
  exact ⟨_, rfl⟩

lemma sym_odd (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), f i * f (2 * m - i) =
      2 * ∑ i ∈ range m, f i * f (2 * m - i) + f m * f m := by
  have e : 2 * m + 1 = m + (m + 1) := by ring
  rw [e, Finset.sum_range_add, Finset.sum_range_succ']
  have h2 : ∑ x ∈ range m, f (m + (x + 1)) * f (2 * m - (m + (x + 1))) =
      ∑ x ∈ range m, f x * f (2 * m - x) := by
    rw [← Finset.sum_range_reflect (fun x => f x * f (2 * m - x)) m]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have e2 : 2 * m - (m + (x + 1)) = m - 1 - x := by omega
    have e3 : 2 * m - (m - 1 - x) = m + (x + 1) := by omega
    simp only [e2, e3]
    ring
  rw [h2]
  have e4 : 2 * m - (m + 0) = m := by omega
  rw [e4, Nat.add_zero]
  ring

lemma parity : ∀ n, (a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 * (2 ^ k - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      constructor
      · intro _
        exact ⟨0, by norm_num⟩
      · intro _
        simp [a]
    | 1, _ =>
      constructor
      · intro h
        simp [a] at h
      · rintro ⟨k, hk⟩
        omega
    | n + 2, ih =>
      rw [a_succ_succ]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [sym_odd a m]
        have h1 : ∀ x s q : ℕ, (4 * x + (2 * s + q)) % 2 = q % 2 := by
          intro x s q
          omega
        have h2 : (a m * a m) % 2 = 1 ↔ a m % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (a m) with h | h <;> simp [Nat.mul_mod, h]
        rw [h1, h2, ih m (by omega)]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · refine ⟨k, ?_⟩
            have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
      · have hE : Even (∑ i ∈ range (2 * m + 1 + 1), a i * a (2 * m + 1 - i)) :=
          sym_even a m
        obtain ⟨r, hr⟩ := hE
        constructor
        · intro h
          omega
        · rintro ⟨k, hk⟩
          omega


private theorem parent_conj :
    generatingSeries = denominator⁻¹ * catalanComposition ^ 2 ∧
    (∀ n : ℕ, Even (a n) ↔ ¬ ∃ k : ℕ, n = 2 * (2 ^ k - 1)) := by
  refine ⟨gf_eq, ?_⟩
  intro n
  rw [← parity n, Nat.even_iff]
  omega

end OMA.P_oeis_a005572_c2.Parent


namespace OMA.P_oeis_a005572_c2
open Finset PowerSeries OMA.S_oeis_a005572_c2

/-- Walks from height `h` (for `h : ℤ`). -/
def P (h : ℤ) {n : ℕ} (s : Fin n → unitSteps) : Prop :=
  (∀ k ≤ n, 0 ≤ h + height s k) ∧ h + height s n = 0

instance (h : ℤ) (n : ℕ) : DecidablePred (@P h n) := fun s => by unfold P; infer_instance

def cnt (n : ℕ) (h : ℤ) : ℕ := Fintype.card {s : Fin n → unitSteps // P h s}

lemma height_zero {n : ℕ} (s : Fin n → unitSteps) : height s 0 = 0 := by
  simp [height]

lemma height_cons {n : ℕ} (x : unitSteps) (t : Fin n → unitSteps) (k : ℕ) :
    height (Fin.cons x t : Fin (n + 1) → unitSteps) (k + 1) = (x : ℤ × ℤ × ℤ).2.2 + height t k := by
  simp only [height, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

lemma P_cons (h : ℤ) {n : ℕ} (x : unitSteps) (t : Fin n → unitSteps) :
    P h (Fin.cons x t : Fin (n + 1) → unitSteps) ↔ 0 ≤ h ∧ P (h + (x : ℤ × ℤ × ℤ).2.2) t := by
  unfold P
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [height_zero] using h1 0 (Nat.zero_le _), ?_, ?_⟩
    · intro k hk
      have := h1 (k + 1) (by omega)
      rw [height_cons] at this
      linarith
    · rw [height_cons] at h2
      linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases k with _ | k
      · simpa [height_zero] using h0
      · rw [height_cons]
        have := h1 k (by omega)
        linarith
    · rw [height_cons]
      linarith

lemma cnt_zero (h : ℤ) : cnt 0 h = if h = 0 then 1 else 0 := by
  unfold cnt
  by_cases hh : h = 0
  · subst hh
    rw [if_pos rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨finZeroElim, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro k _; simp [height]
      · simp [height]
    · rintro ⟨s, hs⟩
      apply Subtype.ext
      funext i
      exact i.elim0
  · rw [if_neg hh, Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨s, -, hs⟩
    apply hh
    simpa [height] using hs

lemma cnt_neg (n : ℕ) (h : ℤ) (hh : h < 0) : cnt n h = 0 := by
  unfold cnt
  rw [Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨s, hs, -⟩
  have := hs 0 (Nat.zero_le _)
  rw [height_zero] at this
  omega

lemma sum_steps (f : ℤ → ℕ) :
    ∑ x ∈ unitSteps, f x.2.2 = 4 * f 0 + f 1 + f (-1) := by
  simp [unitSteps]
  ring

lemma cnt_succ (n : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    cnt (n + 1) h = 4 * cnt n h + cnt n (h + 1) + cnt n (h - 1) := by
  unfold cnt
  rw [← Fintype.card_congr ((Fin.consEquiv (fun _ : Fin (n + 1) => unitSteps)).subtypeEquiv
      (p := fun p => P (h + (p.1 : ℤ × ℤ × ℤ).2.2) p.2) (q := P h) (fun p => by
        show _ ↔ P h (Fin.cons p.1 p.2 : Fin (n + 1) → unitSteps)
        rw [P_cons]
        exact ⟨fun hp => ⟨hh, hp⟩, fun hp => hp.2⟩))]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (x : unitSteps) (t : Fin n → unitSteps) => P (h + (x : ℤ × ℤ × ℤ).2.2) t)),
    Fintype.card_sigma]
  rw [Finset.sum_coe_sort unitSteps
    (fun x => Fintype.card {t : Fin n → unitSteps // P (h + x.2.2) t})]
  have hsum := sum_steps (fun z => Fintype.card {t : Fin n → unitSteps // P (h + z) t})
  rw [hsum, add_zero, ← sub_eq_add_neg]


lemma A_eq : generatingSeries =
    1 + X * (4 * generatingSeries) + X ^ 2 * (generatingSeries * generatingSeries) := by
  rw [Parent.gf_eq]
  exact Parent.alg_key X denominator denominator⁻¹ catalanComposition _ rfl Parent.den_inv
    Parent.comp_eq rfl

noncomputable def V (n h : ℕ) : ℚ := coeff n (X ^ h * generatingSeries ^ (h + 1))

lemma h4 : (C (4 : ℚ) : PowerSeries ℚ) = 4 := map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4

lemma V_succ_zero (n : ℕ) : V (n + 1) 0 = 4 * V n 0 + V n 1 := by
  have hs : (X : PowerSeries ℚ) ^ 0 * generatingSeries ^ (0 + 1) =
      1 + X * (C (4 : ℚ) * (X ^ 0 * generatingSeries ^ (0 + 1)) + X ^ 1 * generatingSeries ^ (1 + 1)) := by
    rw [h4]
    linear_combination A_eq
  simp only [V]
  conv_lhs => rw [hs]
  rw [map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, map_add, coeff_C_mul]
  ring

lemma V_succ_succ (n m : ℕ) : V (n + 1) (m + 1) = 4 * V n (m + 1) + V n (m + 1 + 1) + V n m := by
  have hs : (X : PowerSeries ℚ) ^ (m + 1) * generatingSeries ^ (m + 1 + 1) =
      X * (C (4 : ℚ) * (X ^ (m + 1) * generatingSeries ^ (m + 1 + 1)) +
        X ^ (m + 1 + 1) * generatingSeries ^ (m + 1 + 1 + 1) + X ^ m * generatingSeries ^ (m + 1)) := by
    rw [h4]
    linear_combination (X ^ (m + 1) * generatingSeries ^ (m + 1)) * A_eq
  simp only [V]
  conv_lhs => rw [hs]
  rw [coeff_succ_X_mul, map_add, map_add, coeff_C_mul]

lemma cnt_eq_V : ∀ n h : ℕ, (cnt n (h : ℤ) : ℚ) = V n h := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [cnt_zero]
    rcases h with _ | m
    · simp [V, generatingSeries, a]
    · simp only [Nat.cast_add, Nat.cast_one]
      rw [if_neg (by omega)]
      simp [V, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    intro h
    rw [cnt_succ n h (by positivity)]
    rcases h with _ | m
    · rw [cnt_neg n (((0 : ℕ) : ℤ) - 1) (by norm_num), V_succ_zero]
      have e0 := ih 0
      have e1 := ih 1
      push_cast at e0 e1 ⊢
      rw [e0, e1]
      ring
    · rw [V_succ_succ]
      have e1 := ih (m + 1 + 1)
      have e2 := ih m
      have e3 := ih (m + 1)
      push_cast at e1 e2 e3 ⊢
      rw [add_sub_cancel_right, e1, e2, e3]

lemma walks_eq (n : ℕ) : walks n = a n := by
  have h1 : walks n = cnt n 0 := by
    unfold walks cnt
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun s => by simp [P]))
  have h2 := cnt_eq_V n 0
  have h3 : V n 0 = (a n : ℚ) := by simp [V, generatingSeries]
  rw [h1]
  exact_mod_cast h2.trans h3

end OMA.P_oeis_a005572_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005572_c2.main :=
  ⟨OMA.P_oeis_a005572_c2.Parent.parent_conj, OMA.P_oeis_a005572_c2.walks_eq⟩
