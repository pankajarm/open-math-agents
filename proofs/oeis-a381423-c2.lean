import OMAStatements.S_oeis_a381423_c2
import Mathlib

/-!
# A381423-c2: proof

Part (i) reuses the proof on upstream main of the former edition (PR #59936 by @marcusbuffett),
with renamed namespaces. That proof is adapted from the-omega-institute/trureturing
(https://github.com/the-omega-institute/trureturing), commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6,
file D5/S3/Analytic/Polynomial/HermiteSignedMode.lean, Copyright the trureturing contributors,
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0); changes as described
there, plus the namespace renaming. The rest is new: the criterion 8r at most j^2 + 5j + 7 for
the rise condition, the first index N r = 4r + J r with mode at least r, the drops at N (r+1) - 1,
the two block types read off J (r+1) - J r, explicit enumerations of both block types, their
orders of growth, the bound a(n) at most J + 4 with J^2 at most 8r, and the coefficient
recurrence identifying the explicit sum with the recurrence of H_n. The enumeration lemma
nth_eq_of is the writer kit tool nth_of_strictMono_range.
-/
section
/-
admission_basis: open-problem-resolution (#25634; Proved).
escape_witness: none. The independent external assertion is the admission basis.
proof_shape: content for weight_le_mode, weight_lt_mode, a_spec and result;
all other theorem helpers are bind-only, with live consumers in these proofs.
Utility is none: the result is universal, not a finite computation or instance.
Source: OEIS A381423 revision 8; physicists normalization is DLMF 18.5.13.
The polynomial uses the literal finite physicists coefficient formula over ℚ.
No uniqueness of the maximizing coefficient is assumed or concluded.
-/

/-! Exact physicists Hermite coefficients and their signed modes. -/

namespace OMA.P_oeis_a381423_c2.HSM

open Finset

/-- DLMF 18.5.13, with a zero coefficient outside the parity support. -/
def signedCoeff (n j : ℕ) : ℚ :=
  if j ≤ n ∧ (n - j) % 2 = 0 then
    (-1 : ℚ) ^ ((n - j) / 2) * n.factorial * 2 ^ j /
      (((n - j) / 2).factorial * j.factorial)
  else 0

/-- The physicists polynomial, specified by its exact finite coefficient formula. -/
noncomputable def physicistsHermite (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n / 2 + 1), Polynomial.monomial (n - 2 * k)
    ((-1 : ℚ) ^ k * n.factorial * 2 ^ (n - 2 * k) /
      (k.factorial * (n - 2 * k).factorial))

def fourth (j : ℕ) : ℕ := (j + 1) * (j + 2) * (j + 3) * (j + 4)
def divisor (r : ℕ) : ℕ := 16 * (2 * r) * (2 * r - 1)
def rises (n r : ℕ) : Prop := 4 * r ≤ n ∧ divisor r ≤ fourth (n - 4 * r)
private instance (n r : ℕ) : Decidable (rises n r) := inferInstanceAs (Decidable (_ ∧ _))
private def candidates (n : ℕ) := (range (n + 1)).filter (rises n)
private theorem zero_candidate (n : ℕ) : 0 ∈ candidates n := by
  simp [candidates, rises, divisor, fourth]
def mode (n : ℕ) : ℕ := (candidates n).max' ⟨0, zero_candidate n⟩
theorem mode_rises (n : ℕ) : rises n (mode n) :=
  (mem_filter.mp (max'_mem _ _)).2
theorem le_mode {n r : ℕ} (h : rises n r) : r ≤ mode n := by
  apply le_max'
  exact mem_filter.mpr ⟨mem_range.mpr (by have := h.1; omega), h⟩

private theorem fourth_mono : Monotone fourth := by
  intro a b h
  unfold fourth
  gcongr
private theorem divisor_mono : Monotone divisor := by
  intro a b h
  unfold divisor
  gcongr
theorem rises_lower {n r s : ℕ} (h : rises n r) (hs : s ≤ r) : rises n s := by
  refine ⟨by have := h.1; omega, ?_⟩
  exact (divisor_mono hs).trans (h.2.trans (fourth_mono (by omega)))
private theorem rises_next {n r : ℕ} (h : rises n r) : rises (n + 1) r :=
  ⟨by have := h.1; omega, h.2.trans (fourth_mono (by omega))⟩
private theorem rises_previous {n r : ℕ} (h : rises (n + 1) (r + 1)) : rises n r := by
  refine ⟨by have := h.1; omega, ?_⟩
  exact (divisor_mono (by omega : r ≤ r + 1)).trans
    (h.2.trans (fourth_mono (by omega)))
private theorem mode_step (n : ℕ) : mode n ≤ mode (n + 1) ∧ mode (n + 1) ≤ mode n + 1 := by
  refine ⟨le_mode (rises_next (mode_rises n)), ?_⟩
  cases h : mode (n + 1) with
  | zero => omega
  | succ r =>
    have hr := mode_rises (n + 1)
    rw [h] at hr
    have := le_mode (rises_previous hr)
    omega

def weight (n r : ℕ) : ℚ :=
  2 ^ (n - 4 * r) / ((2 * r).factorial * (n - 4 * r).factorial)

theorem weight_pos (n r : ℕ) : 0 < weight n r := by
  unfold weight
  positivity

theorem adjacent (n r : ℕ) (h : 4 * (r + 1) ≤ n) :
    weight n (r + 1) * divisor (r + 1) = weight n r * fourth (n - 4 * (r + 1)) := by
  let j := n - 4 * (r + 1)
  have hj : n - 4 * r = j + 4 := by dsimp [j]; omega
  have hr : 2 * (r + 1) = 2 * r + 2 := by omega
  have hr' : 2 * r + 2 - 1 = 2 * r + 1 := by omega
  simp only [weight, divisor, fourth, hj, hr, hr']
  change (2 : ℚ)^j / (↑((2 * r + 2).factorial) * ↑(j.factorial)) *
      ↑(16 * (2 * r + 2) * (2 * r + 1)) =
    2^(j + 4) / (↑((2 * r).factorial) * ↑((j + 4).factorial)) *
      ↑((j + 1) * (j + 2) * (j + 3) * (j + 4))
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, pow_add]
  have hrf : (↑((2 * r).factorial) : ℚ) ≠ 0 := by positivity
  have hjf : (↑(j.factorial) : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem adjacent_le (n r : ℕ) (h : 4 * (r + 1) ≤ n) :
    weight n r ≤ weight n (r + 1) ↔ rises n (r + 1) := by
  have hd : (0 : ℚ) < divisor (r + 1) := by
    unfold divisor
    have : 0 < 2 * (r + 1) - 1 := by omega
    positivity
  have hw := weight_pos n r
  have he := adjacent n r h
  constructor
  · intro hh
    refine ⟨h, ?_⟩
    have hh' := mul_le_mul_of_nonneg_right hh hd.le
    rw [he] at hh'
    exact_mod_cast (by nlinarith : (divisor (r + 1) : ℚ) ≤ fourth (n - 4 * (r + 1)))
  · intro hh
    have hh' : (divisor (r + 1) : ℚ) ≤ fourth (n - 4 * (r + 1)) := by exact_mod_cast hh.2
    have hm := mul_le_mul_of_nonneg_left hh' hw.le
    nlinarith [he]

private theorem weight_le_mode (n r : ℕ) (hr : 4 * r ≤ n) : weight n r ≤ weight n (mode n) := by
  by_cases h : r ≤ mode n
  · have aux : ∀ k, k ≤ mode n → ∀ i, i ≤ k → weight n i ≤ weight n k := by
      intro k
      induction k with
      | zero =>
        intro hk i hi
        have : i = 0 := by omega
        subst i
        rfl
      | succ k ih =>
        intro hk i hi
        by_cases hik : i ≤ k
        · exact (ih (by omega) i hik).trans
            ((adjacent_le n k (by have := (mode_rises n).1; omega)).mpr
              (rises_lower (mode_rises n) hk))
        · have : i = k + 1 := by omega
          subst i
          rfl
    exact aux _ le_rfl r h
  · have aux : ∀ k, 4 * k ≤ n → mode n ≤ k → weight n k ≤ weight n (mode n) := by
      intro k
      induction k with
      | zero =>
        intro hk hm
        have : mode n = 0 := by omega
        rw [this]
      | succ k ih =>
        intro hk hm
        by_cases hkm : mode n ≤ k
        · have hnot : ¬ rises n (k + 1) := fun hh => by have := le_mode hh; omega
          have hlt : weight n (k + 1) < weight n k :=
            lt_of_not_ge (fun hh => hnot ((adjacent_le n k hk).mp hh))
          exact hlt.le.trans (ih (by omega) hkm)
        · have : mode n = k + 1 := by omega
          rw [this]
    exact aux r hr (by omega)

theorem weight_lt_mode (n r : ℕ) (hr : 4 * r ≤ n) (hm : mode n < r) :
    weight n r < weight n (mode n) := by
  cases r with
  | zero => omega
  | succ r =>
    have hnot : ¬ rises n (r + 1) := fun hh => by have := le_mode hh; omega
    have hlt : weight n (r + 1) < weight n r :=
      lt_of_not_ge (fun hh => hnot ((adjacent_le n r hr).mp hh))
    exact hlt.trans_le (weight_le_mode n r (by omega))

theorem positive_coefficient (n r : ℕ) (hr : 4 * r ≤ n) :
    signedCoeff n (n - 4 * r) = n.factorial * weight n r := by
  have hs : n - (n - 4 * r) = 4 * r := by omega
  have he : 4 * r/2 = 2 * r := by omega
  simp [signedCoeff, hs, he, show (4 * r)%2 = 0 by omega, show (n - 4 * r ≤ n) by omega, weight,
    show (-1 : ℚ)^(2 * r) = 1 by rw [pow_mul]; norm_num]
  <;> ring

theorem coefficient_cases (n j : ℕ) : signedCoeff n j ≤ 0 ∨
    ∃ r, 4 * r ≤ n ∧ j = n - 4 * r ∧ signedCoeff n j = n.factorial * weight n r := by
  by_cases h : j ≤ n ∧ (n - j)%2 = 0
  · by_cases h4 : (n - j)%4 = 0
    · right
      let r := (n - j)/4
      have hr : n - j = 4 * r := by dsimp [r]; omega
      have hj : j = n - 4 * r := by omega
      exact ⟨r, by omega, hj, hj ▸ positive_coefficient n r (by omega)⟩
    · left
      have he : (n - j)/2 = 2 * ((n - j)/4) + 1 := by omega
      have hp : (-1 : ℚ)^((n - j)/2) = -1 := by
        rw [he, pow_add, pow_mul]
        norm_num
      rw [signedCoeff, if_pos h, hp]
      have : (0 : ℚ) < n.factorial := by positivity
      have : (0 : ℚ) < 2^j := by positivity
      have : (0 : ℚ) < ((n - j)/2).factorial * j.factorial := by positivity
      exact (div_neg_of_neg_of_pos (by nlinarith) this).le
  · left
    simp [signedCoeff, h]

/-- The smallest exponent maximizing the signed coefficient. -/
noncomputable def a (n : ℕ) : ℕ := n - 4 * mode n

/-- Exact source predicate: all exponents, signed order, smallest - index ties. -/
def IsSmallestMax (n j : ℕ) : Prop :=
  j ≤ n ∧ (∀ k, k ≤ n → (physicistsHermite n).coeff k ≤ (physicistsHermite n).coeff j) ∧
    ∀ k, k ≤ n → (physicistsHermite n).coeff k = (physicistsHermite n).coeff j → j ≤ k

theorem polynomial_coeff (n j : ℕ) (hj : j ≤ n) :
    (physicistsHermite n).coeff j = signedCoeff n j := by
  classical
  simp only [physicistsHermite, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : j ≤ n ∧ (n - j)%2 = 0
  · rw [signedCoeff, if_pos h]
    have he : n - 2 * ((n - j)/2) = j := by omega
    rw [sum_eq_single ((n - j)/2)]
    · simp [he]
    · intro b hb hne
      have hn : 2 * b ≤ n := by have := mem_range.mp hb; omega
      have hh : n - 2 * b ≠ j := by omega
      simp [hh, Ne.symm hh]
    · intro hh
      exact (hh (mem_range.mpr (by omega))).elim
  · rw [signedCoeff, if_neg h]
    apply sum_eq_zero
    intro b hb
    have hn : 2 * b ≤ n := by have := mem_range.mp hb; omega
    have hh : n - 2 * b ≠ j := by
      intro he
      apply h
      constructor <;> omega
    simp [hh, Ne.symm hh]

private theorem a_spec (n : ℕ) : IsSmallestMax n (a n) := by
  have hm := (mode_rises n).1
  have ha : a n ≤ n := Nat.sub_le _ _
  have hcoeff := positive_coefficient n (mode n) hm
  have hp : (0 : ℚ) < n.factorial * weight n (mode n) := by
    have := weight_pos n (mode n)
    positivity
  refine ⟨ha, ?_, ?_⟩
  · intro k hk
    rw [polynomial_coeff n k hk, polynomial_coeff n (a n) ha]
    change signedCoeff n k ≤ signedCoeff n (n - 4 * mode n)
    rw [hcoeff]
    rcases coefficient_cases n k with h | ⟨r, hr, hj, hc⟩
    · exact h.trans hp.le
    · rw [hc]
      exact mul_le_mul_of_nonneg_left (weight_le_mode n r hr) (by positivity)
  · intro k hk he
    rw [polynomial_coeff n k hk, polynomial_coeff n (a n) ha] at he
    change signedCoeff n k = signedCoeff n (n - 4 * mode n) at he
    rw [hcoeff] at he
    rcases coefficient_cases n k with h | ⟨r, hr, hj, hc⟩
    · linarith
    · have hle : r ≤ mode n := by
        by_contra hh
        have ht := weight_lt_mode n r hr (by omega)
        have hnf : (0 : ℚ) < n.factorial := by positivity
        rw [hc] at he
        nlinarith
      dsimp [a]
      omega

/-- OEIS A381423's independent difference assertion, with its exact source selector. -/
def claim : Prop :=
  (∀ n, IsSmallestMax n (a n)) ∧
  ∀ n : ℕ, (a (n + 1) : ℤ) - (a n : ℤ) = 1 ∨ (a (n + 1) : ℤ) - (a n : ℤ) = -3

/-- The signed maximum's smallest exponent changes by one or minus three at every index. -/
theorem result : claim := by
  refine ⟨a_spec, ?_⟩
  intro n
  have hs := mode_step n
  have hm := (mode_rises n).1
  have hn := (mode_rises (n + 1)).1
  have hcases : mode (n + 1) = mode n ∨ mode (n + 1) = mode n + 1 := by omega
  dsimp [a]
  rcases hcases with h | h
  · left; omega
  · right; omega

end OMA.P_oeis_a381423_c2.HSM

end
namespace OMA.P_oeis_a381423_c2.HSM
open Finset

theorem divisor_le_fourth_iff (r j : ℕ) : divisor r ≤ fourth j ↔ 8 * r ≤ j ^ 2 + 5 * j + 7 := by
  unfold divisor fourth
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  rw [h1]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : j ^ 2 + 5 * j + 8 ≤ 8 * (s + 1) := hc
    nlinarith
  · intro h
    nlinarith

theorem jex (r : ℕ) : ∃ j, 8 * r ≤ j ^ 2 + 5 * j + 7 := ⟨8 * r, by nlinarith⟩

noncomputable def J (r : ℕ) : ℕ := Nat.find (jex r)

theorem J_spec (r : ℕ) : 8 * r ≤ J r ^ 2 + 5 * J r + 7 := Nat.find_spec (jex r)

theorem J_min {r j : ℕ} (h : 8 * r ≤ j ^ 2 + 5 * j + 7) : J r ≤ j := Nat.find_min' (jex r) h

theorem J_le_iff {r j : ℕ} : J r ≤ j ↔ 8 * r ≤ j ^ 2 + 5 * j + 7 := by
  constructor
  · intro h
    have := J_spec r
    have : J r ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  · exact J_min

theorem J_zero : J 0 = 0 := by
  have := J_min (r := 0) (j := 0) (by norm_num)
  omega

theorem J_one : J 1 = 1 := by
  have h1 := J_min (r := 1) (j := 1) (by norm_num)
  have h2 := J_spec 1
  have : J 1 ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
  omega

theorem J_mono {r s : ℕ} (h : r ≤ s) : J r ≤ J s := J_min (by have := J_spec s; omega)

theorem J_succ_le (r : ℕ) : J (r + 1) ≤ J r + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [J_zero, J_one]
  apply J_min
  have h := J_spec r
  have hj : 1 ≤ J r := by
    by_contra hc
    have : J r = 0 := by omega
    rw [this] at h
    omega
  nlinarith

theorem J_le_self (r : ℕ) : J r ≤ r := J_min (by nlinarith)

theorem J_sq_le (r : ℕ) : J r ^ 2 ≤ 8 * r := by
  rcases Nat.eq_zero_or_pos (J r) with h | h
  · rw [h]; omega
  have hlt : ¬ J r ≤ J r - 1 := by omega
  rw [J_le_iff] at hlt
  obtain ⟨t, ht⟩ : ∃ t, J r = t + 1 := ⟨J r - 1, by omega⟩
  rw [ht] at hlt ⊢
  simp only [Nat.add_sub_cancel] at hlt
  nlinarith

/-- The first index with mode at least r. -/
noncomputable def N (r : ℕ) : ℕ := 4 * r + J r

theorem rises_iff (n r : ℕ) : rises n r ↔ N r ≤ n := by
  unfold rises N
  constructor
  · rintro ⟨h1, h2⟩
    rw [divisor_le_fourth_iff] at h2
    have := J_min h2
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [divisor_le_fourth_iff]
    have := (J_le_iff (r := r) (j := n - 4 * r)).mp (by omega)
    exact this

theorem le_mode_iff (n r : ℕ) : r ≤ mode n ↔ N r ≤ n := by
  constructor
  · intro h
    exact (rises_iff n r).mp (rises_lower (mode_rises n) h)
  · intro h
    exact le_mode ((rises_iff n r).mpr h)

theorem N_strict (r : ℕ) : N r + 4 ≤ N (r + 1) := by
  unfold N; have := J_mono (show r ≤ r + 1 by omega); omega

theorem N_succ_le (r : ℕ) : N (r + 1) ≤ N r + 5 := by
  unfold N; have := J_succ_le r; omega

theorem mode_eq_iff (n r : ℕ) : mode n = r ↔ N r ≤ n ∧ n < N (r + 1) := by
  have h1 := le_mode_iff n r
  have h2 := le_mode_iff n (r + 1)
  constructor
  · intro h; subst h; exact ⟨h1.mp le_rfl, by by_contra hc; have := h2.mpr (by omega); omega⟩
  · rintro ⟨ha, hb⟩
    have := h1.mpr ha
    have : ¬ r + 1 ≤ mode n := fun hh => by have := h2.mp hh; omega
    omega

theorem a_eq (n : ℕ) : a n = n - 4 * mode n := rfl

theorem mode_le (n : ℕ) : 4 * mode n ≤ n := (mode_rises n).1

end OMA.P_oeis_a381423_c2.HSM
namespace OMA.P_oeis_a381423_c2.HSM
open Finset

noncomputable def e (r : ℕ) : ℕ := N (r + 1) - 1

theorem N_pos (r : ℕ) : 4 ≤ N (r + 1) := by unfold N; omega

theorem e_succ (r : ℕ) : e r + 4 ≤ e (r + 1) ∧ e (r + 1) ≤ e r + 5 := by
  unfold e; have := N_strict (r + 1); have := N_succ_le (r + 1); have := N_pos r; omega

theorem e_zero : e 0 = 4 := by simp [e, N, J_one]

theorem e_strictMono : StrictMono e := strictMono_nat_of_lt_succ (fun r => by have := e_succ r; omega)

theorem e_gap (r : ℕ) : e (r + 1) = e r + 4 + (J (r + 2) - J (r + 1)) ∧ J (r + 1) ≤ J (r + 2) ∧
    J (r + 2) ≤ J (r + 1) + 1 := by
  have h1 := J_mono (show r + 1 ≤ r + 2 by omega)
  have h2 := J_succ_le (r + 1)
  refine ⟨?_, h1, h2⟩
  unfold e N
  rw [show r + 1 + 1 = r + 2 by rfl]
  omega

theorem step (k : ℕ) : (a (k + 1) = a k + 1 ∧ ¬ ∃ r, e r = k) ∨ (a (k + 1) + 3 = a k ∧ ∃ r, e r = k) := by
  have hs := mode_step k
  have h1 := mode_le k
  have h2 := mode_le (k + 1)
  rcases (show mode (k + 1) = mode k ∨ mode (k + 1) = mode k + 1 by omega) with h | h
  · left
    refine ⟨by rw [a_eq, a_eq, h]; omega, ?_⟩
    rintro ⟨r, hr⟩
    have hN : N (r + 1) = k + 1 := by unfold e at hr; have := N_pos r; omega
    have ha := (le_mode_iff (k + 1) (r + 1)).mpr (by omega)
    have hb : ¬ r + 1 ≤ mode k := fun hh => by have := (le_mode_iff k (r + 1)).mp hh; omega
    omega
  · right
    refine ⟨by rw [a_eq, a_eq, h]; omega, mode k, ?_⟩
    have ha := (le_mode_iff (k + 1) (mode k + 1)).mp (by omega)
    have hb : ¬ N (mode k + 1) ≤ k := fun hh => by have := (le_mode_iff k (mode k + 1)).mpr hh; omega
    unfold e; omega

/-- differences -/
noncomputable def dP (i : ℕ) : ℤ := (a (i + 1) : ℤ) - a i

theorem dP_drop {k : ℕ} (h : ∃ r, e r = k) : dP k = -3 := by
  unfold dP
  rcases step k with h' | h'
  · exact absurd h h'.2
  · omega

theorem dP_one {k : ℕ} (h : ¬ ∃ r, e r = k) : dP k = 1 := by
  unfold dP
  rcases step k with h' | h'
  · omega
  · exact absurd h'.2 h

theorem dP_cases (k : ℕ) : dP k = 1 ∨ dP k = -3 := by
  by_cases h : ∃ r, e r = k
  · exact Or.inr (dP_drop h)
  · exact Or.inl (dP_one h)

theorem dP_eq_neg_iff (k : ℕ) : dP k = -3 ↔ ∃ r, e r = k := by
  constructor
  · intro h; by_contra hc; have := dP_one hc; omega
  · exact dP_drop

theorem not_mem_between {s i : ℕ} (h1 : e s < i) (h2 : i < e (s + 1)) : ¬ ∃ r, e r = i := by
  rintro ⟨r, rfl⟩
  have a1 := e_strictMono.lt_iff_lt.mp h1
  have a2 := e_strictMono.lt_iff_lt.mp h2
  omega

theorem not_mem_below {i : ℕ} (h : i < 4) : ¬ ∃ r, e r = i := by
  rintro ⟨r, rfl⟩
  have := e_strictMono.monotone (Nat.zero_le r)
  rw [e_zero] at this; omega

def ShortP (k : ℕ) : Prop :=
  3 ≤ k ∧ dP (k - 3) = 1 ∧ dP (k - 2) = 1 ∧ dP (k - 1) = 1 ∧ dP k = -3 ∧ (k = 3 ∨ dP (k - 4) = -3)

def LongP (k : ℕ) : Prop :=
  4 ≤ k ∧ dP (k - 4) = 1 ∧ dP (k - 3) = 1 ∧ dP (k - 2) = 1 ∧ dP (k - 1) = 1 ∧ dP k = -3 ∧
    (k = 4 ∨ dP (k - 5) = -3)

theorem e_ge (r : ℕ) : 4 ≤ e r := by
  have := e_strictMono.monotone (Nat.zero_le r); rw [e_zero] at this; exact this

theorem short_iff (k : ℕ) : ShortP k ↔ ∃ r, e (r + 1) = k ∧ J (r + 2) = J (r + 1) := by
  constructor
  · rintro ⟨h3, -, -, -, hk, h4⟩
    obtain ⟨t, rfl⟩ := (dP_eq_neg_iff k).mp hk
    have h4' : dP (e t - 4) = -3 := by
      rcases h4 with h | h
      · have := e_ge t; omega
      · exact h
    obtain ⟨s, hs⟩ := (dP_eq_neg_iff _).mp h4'
    cases t with
    | zero => rw [e_zero] at hs; have := e_ge s; omega
    | succ t =>
      refine ⟨t, rfl, ?_⟩
      have hg := e_gap t
      have hst : s < t + 1 := e_strictMono.lt_iff_lt.mp (by have := e_ge (t+1); omega)
      have : s = t := by
        by_contra hne
        have : e s < e t := e_strictMono (show s < t by omega)
        have := e_succ t
        omega
      subst this
      omega
  · rintro ⟨r, rfl, hJ⟩
    have hg := e_gap r
    have he : e (r + 1) = e r + 4 := by omega
    have hr := e_ge r
    refine ⟨by omega, dP_one (not_mem_between (s := r) (by omega) (by omega)),
      dP_one (not_mem_between (s := r) (by omega) (by omega)),
      dP_one (not_mem_between (s := r) (by omega) (by omega)), dP_drop ⟨_, rfl⟩, Or.inr ?_⟩
    exact dP_drop ⟨r, by omega⟩

theorem long_iff (k : ℕ) : LongP k ↔ ∃ r, e r = k ∧ J (r + 1) = J r + 1 := by
  constructor
  · rintro ⟨h4, h0, -, -, -, hk, h5⟩
    obtain ⟨t, rfl⟩ := (dP_eq_neg_iff k).mp hk
    refine ⟨t, rfl, ?_⟩
    cases t with
    | zero => rw [J_zero, J_one]
    | succ t =>
      have hg := e_gap t
      have h5' : dP (e (t + 1) - 5) = -3 := by
        rcases h5 with h | h
        · have := e_succ t; have := e_ge t; omega
        · exact h
      obtain ⟨s, hs⟩ := (dP_eq_neg_iff _).mp h5'
      obtain ⟨hg1, hg2, hg3⟩ := hg
      obtain ⟨hu1, hu2⟩ := e_succ t
      have hst : s < t + 1 := e_strictMono.lt_iff_lt.mp (by omega)
      have : s = t := by
        by_contra hne
        have : e (s + 1) ≤ e t := e_strictMono.monotone (show s + 1 ≤ t by omega)
        have := e_succ s
        omega
      subst this
      have : J (s + 2) ≠ J (s + 1) := by
        intro hh
        have h44 : e (s + 1) - 4 = e s := by omega
        have : dP (e (s + 1) - 4) = -3 := by rw [h44]; exact dP_drop ⟨s, rfl⟩
        omega
      show J (s + 2) = J (s + 1) + 1
      omega
  · rintro ⟨r, rfl, hJ⟩
    cases r with
    | zero =>
      rw [e_zero]
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, dP_drop ⟨0, e_zero⟩, Or.inl rfl⟩ <;>
        exact dP_one (not_mem_below (by norm_num))
    | succ r =>
      have hg := e_gap r
      rw [show r + 1 + 1 = r + 2 by rfl] at hJ
      have he : e (r + 1) = e r + 5 := by omega
      have hr := e_ge r
      refine ⟨by omega, dP_one (not_mem_between (s := r) (by omega) (by omega)),
        dP_one (not_mem_between (s := r) (by omega) (by omega)),
        dP_one (not_mem_between (s := r) (by omega) (by omega)),
        dP_one (not_mem_between (s := r) (by omega) (by omega)), dP_drop ⟨_, rfl⟩, Or.inr ?_⟩
      exact dP_drop ⟨r, by omega⟩

theorem drop_block (k : ℕ) (h : dP k = -3) : ShortP k ∨ LongP k := by
  obtain ⟨r, rfl⟩ := (dP_eq_neg_iff k).mp h
  cases r with
  | zero => exact Or.inr ((long_iff _).mpr ⟨0, rfl, by rw [J_zero, J_one]⟩)
  | succ r =>
    have hg := e_gap r
    rcases (show J (r + 2) = J (r + 1) ∨ J (r + 2) = J (r + 1) + 1 by omega) with h | h
    · exact Or.inl ((short_iff _).mpr ⟨r, rfl, h⟩)
    · exact Or.inr ((long_iff _).mpr ⟨r + 1, rfl, h⟩)

end OMA.P_oeis_a381423_c2.HSM
namespace OMA.P_oeis_a381423_c2.HSM
open Finset

theorem rex (m : ℕ) : ∃ r, m + 1 ≤ J (r + 1) := by
  refine ⟨m ^ 2 + 5 * m + 7, ?_⟩
  by_contra hc
  have := (J_le_iff (r := m ^ 2 + 5 * m + 7 + 1) (j := m)).mp (by omega)
  nlinarith

noncomputable def R (m : ℕ) : ℕ := Nat.find (rex m)

theorem R_eq (m : ℕ) : J (R m + 1) = m + 1 ∧ J (R m) ≤ m := by
  have h1 : m + 1 ≤ J (R m + 1) := Nat.find_spec (rex m)
  have h2 : J (R m) ≤ m := by
    rcases Nat.eq_zero_or_pos (R m) with h | h
    · rw [h, J_zero]; omega
    · have := Nat.find_min (rex m) (show R m - 1 < R m by omega)
      rw [show R m - 1 + 1 = R m by omega] at this
      omega
  have := J_succ_le (R m)
  omega

theorem R_strictMono : StrictMono R := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h1 : R m ≤ R (m + 1) := Nat.find_min' (rex m) (by have := (R_eq (m + 1)).1; omega)
  have h2 : R m ≠ R (m + 1) := by
    intro h
    have := (R_eq m).1
    have := (R_eq (m + 1)).1
    rw [h] at *
    omega
  omega

noncomputable def e4 (m : ℕ) : ℕ := e (R m)

theorem e4_strictMono : StrictMono e4 := e_strictMono.comp R_strictMono

theorem long_range (k : ℕ) : LongP k ↔ ∃ m, e4 m = k := by
  rw [long_iff]
  constructor
  · rintro ⟨r, rfl, hJ⟩
    refine ⟨J r, ?_⟩
    unfold e4
    congr 1
    have h1 : R (J r) ≤ r := Nat.find_min' (rex (J r)) (by omega)
    by_contra hne
    have hlt : R (J r) + 1 ≤ r := by omega
    have := J_mono hlt
    have := (R_eq (J r)).1
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨R m, rfl, ?_⟩
    have := R_eq m
    have := J_succ_le (R m)
    omega

theorem e4_formula (m : ℕ) : e4 m = 4 * R m + m + 4 := by
  unfold e4 e N
  rw [(R_eq m).1]
  omega

theorem R_bounds (m : ℕ) : m ^ 2 + 5 * m ≤ 8 * R m ∧ 8 * R m ≤ m ^ 2 + 7 * m + 5 := by
  have h1 := (R_eq m).1
  have hu := (J_le_iff (r := R m + 1) (j := m + 1)).mp (by omega)
  have hl : ¬ (8 * (R m + 1) ≤ m ^ 2 + 5 * m + 7) := fun hh => by
    have := (J_le_iff (r := R m + 1) (j := m)).mpr hh
    omega
  constructor <;> nlinarith

/-- rank among short blocks -/
noncomputable def hf (t : ℕ) : ℕ := t - J t

theorem hf_step (t : ℕ) : hf t ≤ hf (t + 1) ∧ hf (t + 1) ≤ hf t + 1 := by
  unfold hf
  have := J_succ_le t
  have := J_mono (show t ≤ t + 1 by omega)
  have := J_le_self t
  have := J_le_self (t + 1)
  omega

theorem hf_mono : Monotone hf := monotone_nat_of_le_succ (fun t => (hf_step t).1)

theorem sex (m : ℕ) : ∃ r, m + 1 ≤ hf (r + 2) := by
  refine ⟨4 * m + 6, ?_⟩
  have : J (4 * m + 6 + 2) ≤ 3 * m + 7 := J_le_iff.mpr (by nlinarith)
  unfold hf
  omega

noncomputable def S (m : ℕ) : ℕ := Nat.find (sex m)

theorem S_eq (m : ℕ) : hf (S m + 2) = m + 1 ∧ hf (S m + 1) = m := by
  have h1 : m + 1 ≤ hf (S m + 2) := Nat.find_spec (sex m)
  have h2 : hf (S m + 1) ≤ m := by
    rcases Nat.eq_zero_or_pos (S m) with h | h
    · rw [h]; unfold hf; rw [J_one]; omega
    · have := Nat.find_min (sex m) (show S m - 1 < S m by omega)
      rw [show S m - 1 + 2 = S m + 1 by omega] at this
      omega
  have := hf_step (S m + 1)
  rw [show S m + 1 + 1 = S m + 2 by rfl] at this
  omega

theorem S_strictMono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h1 : S m ≤ S (m + 1) := Nat.find_min' (sex m) (by have := (S_eq (m + 1)).1; omega)
  have h2 : S m ≠ S (m + 1) := by
    intro h
    have := (S_eq m).1
    have := (S_eq (m + 1)).1
    rw [h] at *
    omega
  omega

noncomputable def e3 (m : ℕ) : ℕ := e (S m + 1)

theorem e3_strictMono : StrictMono e3 :=
  e_strictMono.comp (fun x y h => by have := S_strictMono h; omega)

theorem J_flat_iff (r : ℕ) : J (r + 2) = J (r + 1) ↔ hf (r + 2) = hf (r + 1) + 1 := by
  unfold hf
  have := J_succ_le (r + 1)
  have := J_mono (show r + 1 ≤ r + 2 by omega)
  have := J_le_self (r + 1)
  have := J_le_self (r + 2)
  omega

theorem short_range (k : ℕ) : ShortP k ↔ ∃ m, e3 m = k := by
  rw [short_iff]
  constructor
  · rintro ⟨r, rfl, hJ⟩
    have hh := (J_flat_iff r).mp hJ
    refine ⟨hf (r + 1), ?_⟩
    unfold e3
    congr 2
    have h1 : S (hf (r + 1)) ≤ r := Nat.find_min' (sex _) (by omega)
    by_contra hne
    have hlt : S (hf (r + 1)) + 2 ≤ r + 1 := by omega
    have := hf_mono hlt
    have := (S_eq (hf (r + 1))).1
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨S m, rfl, ?_⟩
    rw [J_flat_iff]
    have := S_eq m
    omega

theorem e3_bounds (m : ℕ) : 4 * m + 3 ≤ e3 m ∧ e3 m ≤ 21 * m + 38 := by
  have hS := S_eq m
  have hS1 : S m ≤ 4 * m + 6 := Nat.find_min' (sex m) (by
    have : J (4 * m + 6 + 2) ≤ 3 * m + 7 := J_le_iff.mpr (by nlinarith)
    unfold hf; omega)
  have hJ2 := J_le_self (S m + 2)
  have hJ1 := J_le_self (S m + 1)
  unfold hf at hS
  unfold e3 e N
  rw [show S m + 1 + 1 = S m + 2 by rfl]
  omega

theorem growth_bound (n : ℕ) : a n ^ 2 ≤ 4 * n + 32 := by
  have h1 := (mode_eq_iff n (mode n)).mp rfl
  have h2 := N_succ_le (mode n)
  have h3 := J_sq_le (mode n)
  have h4 : a n ≤ J (mode n) + 4 := by rw [a_eq]; unfold N at h1 h2; omega
  have h5 : 8 * mode n ≤ 2 * n := by have := mode_le n; omega
  have : a n ^ 2 ≤ (J (mode n) + 4) ^ 2 := Nat.pow_le_pow_left h4 2
  have key : ((J (mode n) : ℤ) + 4) ^ 2 ≤ 2 * (J (mode n) : ℤ) ^ 2 + 32 := by
    nlinarith [sq_nonneg ((J (mode n) : ℤ) - 4)]
  have key' : (J (mode n) + 4) ^ 2 ≤ 2 * J (mode n) ^ 2 + 32 := by exact_mod_cast key
  omega

end OMA.P_oeis_a381423_c2.HSM
namespace OMA.P_oeis_a381423_c2.HSM
open Finset

theorem coeff_all (n j : ℕ) : (physicistsHermite n).coeff j = signedCoeff n j := by
  by_cases hj : j ≤ n
  · exact polynomial_coeff n j hj
  · have hz : signedCoeff n j = 0 := by simp [signedCoeff]; omega
    rw [hz]
    simp only [physicistsHermite, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    apply sum_eq_zero
    intro b hb
    have hh : n - 2 * b ≠ j := by omega
    simp [hh]

theorem sc_even (j k : ℕ) : signedCoeff (j + 2 * k) j =
    (-1 : ℚ) ^ k * (j + 2 * k).factorial * 2 ^ j / (k.factorial * j.factorial) := by
  have h1 : j + 2 * k - j = 2 * k := by omega
  simp [signedCoeff, h1]

theorem sc_odd (j k : ℕ) : signedCoeff (j + 2 * k + 1) j = 0 := by
  simp [signedCoeff]; omega

theorem sc_gt {n j : ℕ} (h : n < j) : signedCoeff n j = 0 := by
  simp [signedCoeff]; omega

theorem rec_succ (n j : ℕ) : signedCoeff (n + 1) (j + 1) =
    2 * signedCoeff n j - signedCoeff n (j + 2) * ((j + 1 : ℕ) + 1 : ℚ) := by
  by_cases hnj : n < j
  · rw [sc_gt hnj, sc_gt (by omega), sc_gt (by omega)]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
  · rw [show j + 2 * k + 1 = (j + 1) + 2 * k by ring, sc_even, sc_even]
    rcases k with _ | k
    · rw [sc_gt (by omega)]
      simp [pow_succ, Nat.factorial_succ]
      field_simp
    · rw [show j + 2 * (k + 1) = (j + 2) + 2 * k by ring, sc_even,
        show j + 1 + 2 * (k + 1) = (j + 2 + 2 * k) + 1 by ring]
      have e1 : (j + 2 + 2 * k + 1).factorial = (j + 2 + 2 * k + 1) * (j + 2 + 2 * k).factorial :=
        Nat.factorial_succ _
      have e2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ _
      have e3 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ _
      have e4 : (j + 2).factorial = (j + 2) * ((j + 1) * j.factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
      rw [e1, e2, e3, e4]
      push_cast
      have : (j.factorial : ℚ) ≠ 0 := by positivity
      have : (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
  · have h1 : signedCoeff (j + (2 * k + 1) + 1) (j + 1) = 0 := by simp [signedCoeff]
    have h2 : signedCoeff (j + (2 * k + 1)) j = 0 := by simp [signedCoeff]
    have h3 : signedCoeff (j + (2 * k + 1)) (j + 2) = 0 := by simp [signedCoeff]; omega
    rw [h1, h2, h3]; ring

theorem rec_zero (n : ℕ) : signedCoeff (n + 1) 0 = - (signedCoeff n 1 * ((0 : ℕ) + 1 : ℚ)) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · have h1 : signedCoeff (2 * k + 1) 0 = 0 := by simp [signedCoeff]
    have h2 : signedCoeff (2 * k) 1 = 0 := by simp [signedCoeff]; omega
    rw [h1, h2]; ring
  · rw [show 2 * k + 1 + 1 = 0 + 2 * (k + 1) by ring, show 2 * k + 1 = 1 + 2 * k by ring,
      sc_even, sc_even, show 0 + 2 * (k + 1) = (1 + 2 * k) + 1 by ring]
    have e1 : (1 + 2 * k + 1).factorial = (1 + 2 * k + 1) * (1 + 2 * k).factorial :=
      Nat.factorial_succ _
    have e2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ _
    rw [e1, e2]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring


theorem phys_eq (n : ℕ) : physicistsHermite n = OMA.S_oeis_a381423_c2.hermiteH n := by
  induction n with
  | zero =>
    ext j
    rw [coeff_all]
    rcases j with _ | j
    · simp [signedCoeff, OMA.S_oeis_a381423_c2.hermiteH]
    · rw [sc_gt (by omega)]; simp [OMA.S_oeis_a381423_c2.hermiteH, Polynomial.coeff_one]
  | succ n ih =>
    ext j
    rw [OMA.S_oeis_a381423_c2.hermiteH, ← ih, coeff_all]
    have hX : (2 : Polynomial ℚ) * Polynomial.X * physicistsHermite n =
        Polynomial.C 2 * (Polynomial.X * physicistsHermite n) := by
      rw [← mul_assoc]; congr 1
    rw [Polynomial.coeff_sub, hX, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    rcases j with _ | j
    · rw [Polynomial.coeff_X_mul_zero, rec_zero, coeff_all]; push_cast; ring
    · rw [Polynomial.coeff_X_mul, rec_succ, coeff_all, coeff_all]

end OMA.P_oeis_a381423_c2.HSM
namespace OMA.P_oeis_a381423_c2.WK

lemma nth_eq_of {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ n, p n ↔ ∃ k, f k = n) :
    Nat.nth p = f := by
  have hset : {n | p n} = Set.range f := by ext n; simp [h n]
  have hinf : {n | p n}.Infinite := by rw [hset]; exact Set.infinite_range_of_injective hf.injective
  have hU : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite {n | p n}, n < hf.toFinset.card } :=
    fun n => fun hfin => absurd hfin hinf
  funext n
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f ?_ ?_ ?_ (hU n)).symm
  · intro x hx
    obtain ⟨k, hk⟩ := (h x).1 hx
    exact ⟨k, hU k, hk⟩
  · intro k _
    exact (h (f k)).2 ⟨k, rfl⟩
  · intro x _ y _ hxy; exact hf hxy

end OMA.P_oeis_a381423_c2.WK
namespace OMA.P_oeis_a381423_c2.HSM
open Finset Asymptotics Filter

theorem site_a (n : ℕ) : OMA.S_oeis_a381423_c2.a n = a n := by
  have hs := a_spec n
  unfold OMA.S_oeis_a381423_c2.a
  rw [← phys_eq n]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hs.1, fun k hk => hs.2.1 k hk⟩
  · refine le_csInf ⟨a n, hs.1, hs.2.1⟩ ?_
    rintro j ⟨hj, hmax⟩
    exact hs.2.2 j hj (le_antisymm (hs.2.1 j hj) (hmax (a n) hs.1))

theorem site_diff (i : ℕ) : OMA.S_oeis_a381423_c2.diff i = dP i := by
  simp only [OMA.S_oeis_a381423_c2.diff, dP, site_a]

theorem short_eq (k : ℕ) : OMA.S_oeis_a381423_c2.IsShortBlock k ↔ ShortP k := by
  simp only [OMA.S_oeis_a381423_c2.IsShortBlock, ShortP, site_diff]

theorem long_eq (k : ℕ) : OMA.S_oeis_a381423_c2.IsLongBlock k ↔ LongP k := by
  simp only [OMA.S_oeis_a381423_c2.IsLongBlock, LongP, site_diff]

theorem nth_short : Nat.nth OMA.S_oeis_a381423_c2.IsShortBlock = e3 :=
  OMA.P_oeis_a381423_c2.WK.nth_eq_of e3_strictMono (fun k => (short_eq k).trans (short_range k))

theorem nth_long : Nat.nth OMA.S_oeis_a381423_c2.IsLongBlock = e4 :=
  OMA.P_oeis_a381423_c2.WK.nth_eq_of e4_strictMono (fun k => (long_eq k).trans (long_range k))

theorem e4_upper (m : ℕ) (hm : 1 ≤ m) : e4 m ≤ 12 * m ^ 2 := by
  have := R_bounds m
  rw [e4_formula]
  nlinarith

theorem e4_lower (m : ℕ) : m ^ 2 ≤ 2 * e4 m := by
  have := R_bounds m
  rw [e4_formula]
  nlinarith

theorem theta3 : (fun m : ℕ => (e3 m : ℝ)) =Θ[atTop] (fun m : ℕ => (m : ℝ)) := by
  constructor
  · apply IsBigO.of_bound 59
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : (e3 m : ℝ) ≤ 21 * m + 38 := by exact_mod_cast (e3_bounds m).2
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · apply IsBigO.of_bound 1
    filter_upwards with m
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((4 * m + 3 : ℕ) : ℝ) ≤ e3 m := by exact_mod_cast (e3_bounds m).1
    push_cast at h1
    have : (0 : ℝ) ≤ m := by positivity
    linarith

theorem theta4 : (fun m : ℕ => (e4 m : ℝ)) =Θ[atTop] (fun m : ℕ => (m : ℝ) ^ 2) := by
  constructor
  · apply IsBigO.of_bound 12
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast e4_upper m hm
  · apply IsBigO.of_bound 2
    filter_upwards with m
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast e4_lower m

theorem growth : (fun n : ℕ => (OMA.S_oeis_a381423_c2.a n : ℝ)) =O[atTop]
    (fun n : ℕ => Real.sqrt n) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), site_a]
  have h1 := growth_bound n
  have h2 : ((a n : ℕ) : ℝ) ^ 2 ≤ 36 * (n : ℝ) := by
    have : a n ^ 2 ≤ 36 * n := by omega
    exact_mod_cast this
  have h3 : |((a n : ℕ) : ℝ)| ≤ Real.sqrt (36 * n) := Real.abs_le_sqrt h2
  rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h3
  exact (le_abs_self _).trans h3

theorem all_diffs (i : ℕ) : OMA.S_oeis_a381423_c2.diff i = 1 ∨ OMA.S_oeis_a381423_c2.diff i = -3 := by
  rw [site_diff]; exact dP_cases i

theorem blocks (k : ℕ) (h : OMA.S_oeis_a381423_c2.diff k = -3) :
    OMA.S_oeis_a381423_c2.IsShortBlock k ∨ OMA.S_oeis_a381423_c2.IsLongBlock k := by
  rw [site_diff] at h
  rw [short_eq, long_eq]
  exact drop_block k h

theorem short_infinite : {k : ℕ | OMA.S_oeis_a381423_c2.IsShortBlock k}.Infinite := by
  have : {k : ℕ | OMA.S_oeis_a381423_c2.IsShortBlock k} = Set.range e3 := by
    ext k; simp [(short_eq k).trans (short_range k)]
  rw [this]; exact Set.infinite_range_of_injective e3_strictMono.injective

theorem long_infinite : {k : ℕ | OMA.S_oeis_a381423_c2.IsLongBlock k}.Infinite := by
  have : {k : ℕ | OMA.S_oeis_a381423_c2.IsLongBlock k} = Set.range e4 := by
    ext k; simp [(long_eq k).trans (long_range k)]
  rw [this]; exact Set.infinite_range_of_injective e4_strictMono.injective

end OMA.P_oeis_a381423_c2.HSM

namespace OMA.P_oeis_a381423_c2

open OMA.P_oeis_a381423_c2.HSM

theorem smax_unique {n j j' : ℕ} (h : IsSmallestMax n j) (h' : IsSmallestMax n j') : j = j' := by
  have e : (physicistsHermite n).coeff j = (physicistsHermite n).coeff j' :=
    le_antisymm (h'.2.1 j h.1) (h.2.1 j' h'.1)
  exact le_antisymm (h.2.2 j' h'.1 e.symm) (h'.2.2 j h.1 e)

end OMA.P_oeis_a381423_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a381423_c2.main := by
  refine ⟨?_, fun n => OMA.P_oeis_a381423_c2.HSM.phys_eq n, OMA.P_oeis_a381423_c2.HSM.all_diffs,
    OMA.P_oeis_a381423_c2.HSM.blocks, ⟨OMA.P_oeis_a381423_c2.HSM.short_infinite, ?_⟩,
    ⟨OMA.P_oeis_a381423_c2.HSM.long_infinite, ?_⟩, OMA.P_oeis_a381423_c2.HSM.growth⟩
  · obtain ⟨ha, hd⟩ := OMA.P_oeis_a381423_c2.HSM.result
    refine ⟨fun n => ⟨_, ha n⟩, ?_⟩
    intro n j j' h h'
    have e1 := OMA.P_oeis_a381423_c2.smax_unique h (ha n)
    have e2 := OMA.P_oeis_a381423_c2.smax_unique h' (ha (n + 1))
    subst e1 e2
    exact hd n
  · rw [OMA.P_oeis_a381423_c2.HSM.nth_short]
    exact OMA.P_oeis_a381423_c2.HSM.theta3
  · rw [OMA.P_oeis_a381423_c2.HSM.nth_long]
    exact OMA.P_oeis_a381423_c2.HSM.theta4
