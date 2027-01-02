import OMAStatements.S_oeis_a182881_c2
import Mathlib

/-!
Proof of oeis-a182881-c2.

Credit: `parent_main` is the proof of oeis-a182881 now on main, by @keeperxy (PR 251195), which shortens
@jacksundaynature's (PR 39618); the statement is @ivillar's (PR 27853). It is copied with only the
namespace changed. Everything else is new.

Outline: `en n` lists the step lists of weight n by their first step (`mem_en`, `nodup_en`), so
`a n` is `Vc n 0`, where `Nc n h` and `Vc n h` count the step lists of weight n ending at height h
and their letters 2; both satisfy a first-step recurrence in (n, h). With E = 2/(1 - x - x^2 + S),
so that S = 1 - x - x^2 - 2x^3E and (1 - x - x^2)E = 1 + x^3E^2, and N0 = 1/S, the explicit series
`Nt` (N0 (x^2E)^h for h >= 0, N0 (xE)^(-h) for h < 0) and `Vt` (their derivatives in the weight of
the letter 2, at weight 1) satisfy the same recurrences (`Nt_rec`, `Vt_rec`), so their coefficients
are the counts (`Nt_coeff`, `Vt_coeff`). Finally G = 2x^3/S^3 = Vt 0.
-/

namespace OMA.P_oeis_a182881_c2

open OMA.S_oeis_a182881_c2 PowerSeries

/-- All step lists of weight n, listed by their first step. -/
def en : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | 1 => [[0], [3]]
  | n + 2 => (en (n + 1)).map (List.cons 0) ++ (en n).map (List.cons 1) ++
      (en n).map (List.cons 2) ++ (en (n + 1)).map (List.cons 3)

lemma weight_nil : weight [] = 0 := rfl

lemma weight_cons (c : Fin 4) (w : List (Fin 4)) : weight (c :: w) = wt c + weight w := by
  simp [weight]

lemma height_cons (c : Fin 4) (w : List (Fin 4)) : height (c :: w) = rise c + height w := by
  simp [height]

lemma one_le_wt (c : Fin 4) : 1 ≤ wt c := by
  fin_cases c <;> simp [wt]

lemma length_le_weight (w : List (Fin 4)) : w.length ≤ weight w := by
  induction w with
  | nil => simp [weight_nil]
  | cons c w ih => rw [weight_cons]; have := one_le_wt c; simp; omega

lemma mem_en : ∀ (n : ℕ) (w : List (Fin 4)), w ∈ en n ↔ weight w = n
  | 0, w => by
    cases w with
    | nil => simp [en, weight_nil]
    | cons c w => simp [en, weight_cons]; have := one_le_wt c; omega
  | 1, w => by
    cases w with
    | nil => simp [en, weight_nil]
    | cons c w =>
      have h1 := one_le_wt c
      have h2 := length_le_weight w
      simp only [en, List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, weight_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
      · intro h
        have hw : weight w = 0 := by omega
        have hl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl
        fin_cases c <;> simp_all [wt]
  | n + 2, w => by
    cases w with
    | nil => simp [en, weight_nil]
    | cons c w =>
      have h0 := mem_en n w
      have h1 := mem_en (n + 1) w
      simp only [en, List.mem_append, List.mem_map, List.cons.injEq, weight_cons]
      fin_cases c <;> simp [wt, h0, h1] <;> omega

lemma nodup_map_cons (c : Fin 4) (l : List (List (Fin 4))) (h : l.Nodup) :
    (l.map (List.cons c)).Nodup :=
  h.map (fun _ _ hx => List.cons_injective hx)

lemma disj_cons {c d : Fin 4} (hcd : c ≠ d) (l l' : List (List (Fin 4))) :
    List.Disjoint (l.map (List.cons c)) (l'.map (List.cons d)) := by
  intro x hx hy
  simp only [List.mem_map] at hx hy
  obtain ⟨u, _, rfl⟩ := hx
  obtain ⟨v, _, hv⟩ := hy
  exact hcd (List.cons.inj hv).1.symm

lemma nodup_en : ∀ n, (en n).Nodup
  | 0 => by simp [en]
  | 1 => by simp [en]
  | n + 2 => by
    have h0 := nodup_en n
    have h1 := nodup_en (n + 1)
    simp only [en]
    refine List.Nodup.append (List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_) ?_ ?_
    · exact nodup_map_cons 0 _ h1
    · exact nodup_map_cons 1 _ h0
    · exact disj_cons (by decide) _ _
    · exact nodup_map_cons 2 _ h0
    · intro x hx hy
      rcases List.mem_append.1 hx with hx | hx
      · exact disj_cons (show (0 : Fin 4) ≠ 2 by decide) _ _ hx hy
      · exact disj_cons (show (1 : Fin 4) ≠ 2 by decide) _ _ hx hy
    · exact nodup_map_cons 3 _ h1
    · intro x hx hy
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact disj_cons (show (0 : Fin 4) ≠ 3 by decide) _ _ hx hy
        · exact disj_cons (show (1 : Fin 4) ≠ 3 by decide) _ _ hx hy
      · exact disj_cons (show (2 : Fin 4) ≠ 3 by decide) _ _ hx hy

lemma L_eq (n : ℕ) : L n = ((en n).filter fun w => decide (height w = 0)).toFinset := by
  ext w
  simp only [L, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, mem_en, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨w.length, ?_, w.get, List.ofFn_get w⟩, h1, h2⟩
    have := length_le_weight w
    omega

/-- Number of step lists of weight n ending at height h. -/
def Nc (n : ℕ) (h : ℤ) : ℚ := ((en n).map fun w => if height w = h then (1 : ℚ) else 0).sum

/-- Total number of letters 2 in the step lists of weight n ending at height h. -/
def Vc (n : ℕ) (h : ℤ) : ℚ :=
  ((en n).map fun w => if height w = h then (w.count 2 : ℚ) else 0).sum

lemma sum_filter_eq (l : List (List (Fin 4))) (f : List (Fin 4) → ℚ) (p : List (Fin 4) → Prop)
    [DecidablePred p] :
    ((l.filter fun w => decide (p w)).map f).sum = (l.map fun w => if p w then f w else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [List.filter_cons, hx, ih]

lemma a_eq (n : ℕ) : (a n : ℚ) = Vc n 0 := by
  rw [a, L_eq, Nat.cast_sum, List.sum_toFinset _ ((nodup_en n).filter _), sum_filter_eq]
  rfl

lemma Nc_zero (h : ℤ) : Nc 0 h = if h = 0 then 1 else 0 := by
  simp [Nc, en, height, eq_comm]

lemma Nc_one (h : ℤ) : Nc 1 h = Nc 0 h + Nc 0 (h + 1) := by
  have e : ((0 : ℤ) = h + 1) ↔ (h = -1) := by omega
  simp [Nc, en, height, rise, eq_comm]
  simp [e]

lemma Vc_zero (h : ℤ) : Vc 0 h = 0 := by simp [Vc, en]

lemma Vc_one (h : ℤ) : Vc 1 h = Vc 0 h + Vc 0 (h + 1) := by
  simp [Vc, en]

lemma map_sum_cons (c : Fin 4) (l : List (List (Fin 4))) (f : List (Fin 4) → ℚ) :
    ((l.map (List.cons c)).map f).sum = (l.map fun w => f (c :: w)).sum := by
  simp [List.map_map, Function.comp_def]

lemma rise0 : rise 0 = 0 := rfl
lemma rise1 : rise 1 = 0 := rfl
lemma rise2 : rise 2 = 1 := rfl
lemma rise3 : rise 3 = -1 := rfl

lemma ite_shift (x h d : ℤ) (f : ℚ) :
    (if d + x = h then f else 0) = (if x = h - d then f else 0) := by
  by_cases hx : x = h - d
  · rw [if_pos (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg hx]

lemma Nc_succ_succ (n : ℕ) (h : ℤ) :
    Nc (n + 2) h = Nc (n + 1) h + Nc n h + Nc n (h - 1) + Nc (n + 1) (h + 1) := by
  simp only [Nc, en, List.map_append, List.sum_append, map_sum_cons, height_cons, ite_shift]
  simp only [rise0, rise1, rise2, rise3, sub_zero, sub_neg_eq_add]
  congr

lemma Vc_succ_succ (n : ℕ) (h : ℤ) :
    Vc (n + 2) h = Vc (n + 1) h + Vc n h + (Vc n (h - 1) + Nc n (h - 1)) + Vc (n + 1) (h + 1) := by
  have e2 : Vc n (h - 1) + Nc n (h - 1) =
      ((en n).map fun w => if height (2 :: w) = h then ((2 :: w).count 2 : ℚ) else 0).sum := by
    rw [Vc, Nc, ← List.sum_map_add]
    congr 1; apply List.map_congr_left; intro w _
    rw [height_cons, ite_shift, rise2]
    split_ifs <;> simp [List.count_cons]
  rw [e2]
  simp only [Vc, en, List.map_append, List.sum_append, map_sum_cons, height_cons, ite_shift]
  simp only [rise0, rise1, rise2, rise3, sub_zero, sub_neg_eq_add]
  simp [List.count_cons]

end OMA.P_oeis_a182881_c2

namespace OMA.P_oeis_a182881_c2

open PowerSeries

/-- Candidate g.f. of the step lists ending at height h. -/
noncomputable def Nt (E N0 : ℚ⟦X⟧) : ℤ → ℚ⟦X⟧
  | Int.ofNat k => N0 * (X ^ 2 * E) ^ k
  | Int.negSucc k => N0 * (X * E) ^ (k + 1)

/-- Candidate g.f. of the number of letters 2 in the step lists ending at height h. -/
noncomputable def Vt (E N0 : ℚ⟦X⟧) : ℤ → ℚ⟦X⟧
  | Int.ofNat 0 => 2 * X ^ 3 * N0 ^ 3
  | Int.ofNat (k + 1) => 2 * X ^ 3 * N0 ^ 3 * (X ^ 2 * E) ^ (k + 1) +
      ((k : ℚ⟦X⟧) + 1) * (N0 * (X ^ 2 * E + X ^ 5 * E ^ 2 * N0)) * (X ^ 2 * E) ^ k
  | Int.negSucc k => 2 * X ^ 3 * N0 ^ 3 * (X * E) ^ (k + 1) +
      ((k : ℚ⟦X⟧) + 1) * (N0 ^ 2 * X ^ 4 * E ^ 2) * (X * E) ^ k

section
variable (E N0 : ℚ⟦X⟧) (hE : (1 - X - X ^ 2) * E = 1 + X ^ 3 * E ^ 2)
  (hN : (1 - X - X ^ 2 - 2 * X ^ 3 * E) * N0 = 1)
include hE hN

lemma Nt_rec (h : ℤ) :
    Nt E N0 h = (if h = 0 then 1 else 0) + X * Nt E N0 h + X ^ 2 * Nt E N0 h +
      X ^ 2 * (Nt E N0 (h - 1) + 0) + X * Nt E N0 (h + 1) := by
  rcases h with (_ | j) | (_ | j)
  · rw [show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl, show Int.ofNat 0 + 1 = Int.ofNat 1 from rfl]
    rw [if_pos (show Int.ofNat 0 = 0 from rfl)]
    simp only [Nt]
    linear_combination hN
  · rw [show Int.ofNat (j + 1) - 1 = Int.ofNat j by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega,
      show Int.ofNat (j + 1) + 1 = Int.ofNat (j + 2) by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega]
    rw [if_neg (show Int.ofNat (j + 1) ≠ 0 from fun h => by simp only [Int.ofNat_eq_natCast] at h; omega)]
    simp only [Nt]
    linear_combination (N0 * (X ^ 2 * E) ^ j * X ^ 2) * hE
  · rw [show Int.negSucc 0 - 1 = Int.negSucc 1 from rfl, show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]
    rw [if_neg (Int.negSucc_ne_zero 0)]
    simp only [Nt]
    linear_combination (N0 * (X * E) ^ 0 * X) * hE
  · rw [show Int.negSucc (j + 1) - 1 = Int.negSucc (j + 2) by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega,
      show Int.negSucc (j + 1) + 1 = Int.negSucc j by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega]
    rw [if_neg (Int.negSucc_ne_zero (j + 1))]
    simp only [Nt]
    linear_combination (N0 * (X * E) ^ (j + 1) * X) * hE

end

section
variable (E N0 : ℚ⟦X⟧) (hE : (1 - X - X ^ 2) * E = 1 + X ^ 3 * E ^ 2)
  (hN : (1 - X - X ^ 2 - 2 * X ^ 3 * E) * N0 = 1)
include hE hN

lemma Vt_rec (h : ℤ) :
    Vt E N0 h = 0 + X * Vt E N0 h + X ^ 2 * Vt E N0 h +
      X ^ 2 * (Vt E N0 (h - 1) + Nt E N0 (h - 1)) + X * Vt E N0 (h + 1) := by
  rcases h with (_ | _ | j) | (_ | j)
  · rw [show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl, show Int.ofNat 0 + 1 = Int.ofNat (0 + 1) from rfl]
    simp only [Vt, Nt]
    push_cast
    linear_combination (-2*N0^2*X^3) * hE + (2*N0*X^3*(E + N0)) * hN
  · rw [show Int.ofNat (0 + 1) - 1 = Int.ofNat 0 from rfl,
      show Int.ofNat (0 + 1) + 1 = Int.ofNat (1 + 1) from rfl]
    simp only [Vt, Nt]
    push_cast
    linear_combination (N0*X^2*(2*E*N0*X^3 + 2*N0^2*X^3 + N0*X^2 + N0*X - N0 + 2)) * hE + (-N0*X^2*(E*X^2 + E*X - E + 1)) * hN
  · rw [show Int.ofNat (j + 1 + 1) - 1 = Int.ofNat (j + 1) by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega,
      show Int.ofNat (j + 1 + 1) + 1 = Int.ofNat (j + 2 + 1) by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega]
    simp only [Vt, Nt]
    push_cast
    linear_combination (N0*(X ^ 2 * E) ^ j*X*(E^2*N0*X^6*(j : ℚ⟦X⟧) + 3*E^2*N0*X^6 + 2*E*N0^2*X^6 - E*N0*X^5 - E*N0*X^4 + E*N0*X^3 + E*X^3*(j : ℚ⟦X⟧) + 3*E*X^3 - N0*X^4 - 2*N0*X^3 + N0*X^2 + 2*N0*X - N0 - X^2 - X + 1)) * hE + (N0*(X ^ 2 * E) ^ j*X*(E*X^4 + E*X^3 - E*X^2 - 2*E*X + E + X^2 + X - 1)) * hN
  · rw [show Int.negSucc 0 - 1 = Int.negSucc 1 from rfl, show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]
    simp only [Vt, Nt]
    push_cast
    linear_combination (N0*X*(2*E*N0*X^3 + 2*N0^2*X^3 + N0*X^2 + N0*X - N0 + 1)) * hE + (-N0*X*(E*X^2 + E*X - E + 1)) * hN
  · rw [show Int.negSucc (j + 1) - 1 = Int.negSucc (j + 2) by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega,
      show Int.negSucc (j + 1) + 1 = Int.negSucc j by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; omega]
    simp only [Vt, Nt]
    push_cast
    linear_combination (N0*(X * E) ^ j*(E^2*N0*X^5*(j : ℚ⟦X⟧) + 3*E^2*N0*X^5 + 2*E*N0^2*X^5 - E*N0*X^4 - E*N0*X^3 - E*N0*X^2 + E*X^2 - N0*X^3 - 2*N0*X^2 + N0 - X - 1)) * hE + (N0*(X * E) ^ j*(E^2*X^2 + E*X^3 + E*X^2 - E + X + 1)) * hN

end

end OMA.P_oeis_a182881_c2

namespace OMA.P_oeis_a182881_c2

open OMA.S_oeis_a182881_c2 PowerSeries

lemma coeff_X2 (f : ℚ⟦X⟧) (n : ℕ) : coeff (n + 2) (X ^ 2 * f) = coeff n f := by
  rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]

lemma coeff_X2_one (f : ℚ⟦X⟧) : coeff 1 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, coeff_succ_X_mul 0, coeff_zero_X_mul]

lemma coeff_X2_zero (f : ℚ⟦X⟧) : coeff 0 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, coeff_zero_X_mul]

lemma coeff_rec {F K δ : ℤ → ℚ⟦X⟧}
    (hF : ∀ h, F h = δ h + X * F h + X ^ 2 * F h + X ^ 2 * (F (h - 1) + K (h - 1)) + X * F (h + 1))
    (h : ℤ) :
    coeff 0 (F h) = coeff 0 (δ h) ∧
    coeff 1 (F h) = coeff 1 (δ h) + coeff 0 (F h) + coeff 0 (F (h + 1)) ∧
    ∀ n, coeff (n + 2) (F h) = coeff (n + 2) (δ h) + coeff (n + 1) (F h) + coeff n (F h) +
      (coeff n (F (h - 1)) + coeff n (K (h - 1))) + coeff (n + 1) (F (h + 1)) := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · conv_lhs => rw [hF h]
    simp only [map_add, coeff_zero_X_mul, coeff_X2_zero, add_zero]
  · conv_lhs => rw [hF h]
    simp only [map_add, coeff_succ_X_mul 0, coeff_X2_one, add_zero]
  · conv_lhs => rw [hF h]
    simp only [map_add, coeff_succ_X_mul, coeff_X2]

lemma coeff_delta (n : ℕ) (h : ℤ) : coeff (n + 1) (if h = 0 then (1 : ℚ⟦X⟧) else 0) = 0 := by
  split_ifs <;> simp [coeff_one]

section
variable (E N0 : ℚ⟦X⟧) (hE : (1 - X - X ^ 2) * E = 1 + X ^ 3 * E ^ 2)
  (hN : (1 - X - X ^ 2 - 2 * X ^ 3 * E) * N0 = 1)
include hE hN

lemma Nt_coeff : ∀ n h, coeff n (Nt E N0 h) = Nc n h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have R := coeff_rec (K := fun _ => 0) (δ := fun h => if h = 0 then (1 : ℚ⟦X⟧) else 0)
      (Nt_rec E N0 hE hN) h
    rcases n with _ | _ | n
    · rw [R.1, Nc_zero]; split_ifs <;> simp
    · rw [R.2.1, Nc_one, ih 0 (by omega), ih 0 (by omega), coeff_delta 0, zero_add]
    · rw [R.2.2 n, Nc_succ_succ]
      simp only [ih (n + 1) (by omega), ih n (by omega), coeff_delta (n + 1), map_zero]
      ring

lemma Vt_coeff : ∀ n h, coeff n (Vt E N0 h) = Vc n h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have R := coeff_rec (K := Nt E N0) (δ := fun _ => 0) (Vt_rec E N0 hE hN) h
    rcases n with _ | _ | n
    · rw [R.1, Vc_zero, map_zero]
    · rw [R.2.1, Vc_one, ih 0 (by omega), ih 0 (by omega), map_zero, zero_add]
    · rw [R.2.2 n, Vc_succ_succ]
      simp only [ih (n + 1) (by omega), ih n (by omega), Nt_coeff E N0 hE hN, map_zero]
      ring

end

/-- The earlier edition's theorem (statement oeis-a182881 on main); its proof on main, copied. -/
theorem parent_main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 →
    coeff 0 S = 1 →
    (1 - 3 * X + X ^ 2) * (1 + X + X ^ 2) * S * G = 2 * X ^ 3 →
    ∀ n : ℕ, 4 ≤ n →
      (3 - (n : ℚ)) * coeff n G + (-5 + 2 * (n : ℚ)) * coeff (n - 1) G +
        (-2 + (n : ℚ)) * coeff (n - 2) G + (-3 + 2 * (n : ℚ)) * coeff (n - 3) G +
        (1 - (n : ℚ)) * coeff (n - 4) G = 0 := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-1 + 6*X - 9*X^2 + 2*X^3 - 18*X^4 + 30*X^5 + 7*X^6 + 30*X^7 - 18*X^8 + 2*X^9 - 9*X^10 + 6*X^11 - X^12)*G = 0 + (-2*X^3 + 4*X^4 + 2*X^5 + 4*X^6 - 2*X^7)*S := by grind
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have h : d⁄dX ℚ G * (X - 2*X^2 - X^3 - 2*X^4 + X^5) + G * (-3 + 3*X - 3*X^3 + 3*X^4) = 0 := by
    exact mul_left_cancel₀ (show (X^2*(4 - 32*X + 80*X^2 - 64*X^3 + 104*X^4 - 352*X^5 + 192*X^6 - 96*X^7 + 652*X^8 - 96*X^9 + 192*X^10 - 352*X^11 + 104*X^12 - 64*X^13 + 80*X^14 - 32*X^15 + 4*X^16) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^3 + 16*X^4 - 8*X^5 - 44*X^7 - 8*X^9 + 16*X^10 - 4*X^11)*h2 - (-12*X^2 + 60*X^3 - 36*X^4 - 264*X^6 - 60*X^8 + 132*X^9 - 36*X^10)*hD + (4*X^6 - 16*X^7 + 8*X^8 + 44*X^10 + 8*X^12 - 16*X^13 + 4*X^14)*(S*h1 - 2*d⁄dX ℚ S*hS))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

end OMA.P_oeis_a182881_c2

open OMA.S_oeis_a182881_c2 OMA.P_oeis_a182881_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182881_c2.main := by
  intro S G hS h0 hG
  have hT : constantCoeff (1 - X - X ^ 2 + S) ≠ 0 := by
    have : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, h0]
    simp [this]
  have hTF : (1 - X - X ^ 2 + S) * (1 - X - X ^ 2 + S)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hT
  have hSE : S = 1 - X - X ^ 2 - 2 * X ^ 3 * (2 * (1 - X - X ^ 2 + S)⁻¹) := by
    linear_combination ((1 - X - X ^ 2) - S) * hTF + (1 - X - X ^ 2 + S)⁻¹ * hS
  have hE : (1 - X - X ^ 2) * (2 * (1 - X - X ^ 2 + S)⁻¹) =
      1 + X ^ 3 * (2 * (1 - X - X ^ 2 + S)⁻¹) ^ 2 := by
    linear_combination hTF - (1 - X - X ^ 2 + S)⁻¹ * hSE
  have hS0 : constantCoeff S ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, h0]; norm_num
  have hSN : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hS0
  have hN : (1 - X - X ^ 2 - 2 * X ^ 3 * (2 * (1 - X - X ^ 2 + S)⁻¹)) * S⁻¹ = 1 := by
    rw [← hSE]; exact hSN
  have hGV : G = Vt (2 * (1 - X - X ^ 2 + S)⁻¹) S⁻¹ 0 := by
    show G = 2 * X ^ 3 * (S⁻¹) ^ 3
    linear_combination (-G * ((S * S⁻¹) ^ 2 + S * S⁻¹ + 1)) * hSN + (S⁻¹) ^ 3 * hG +
      (S⁻¹) ^ 3 * S * G * hS
  have h1 : ∀ n, coeff n G = (a n : ℚ) := by
    intro n
    rw [hGV, a_eq, Vt_coeff _ _ hE hN]
  have h2 := parent_main S G hS h0 hG
  refine ⟨h1, h2, ?_⟩
  intro n hn
  have h3 := h2 n hn
  simp only [h1] at h3
  exact h3
