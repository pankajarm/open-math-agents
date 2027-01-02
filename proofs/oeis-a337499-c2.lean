import OMAStatements.S_oeis_a337499_c2
import Mathlib

/-!
Proof of the completing edition of A337499.
Part (i) is the proof now on upstream main (proofs/oeis-a337499.lean, from Lede-dev's PR #191545),
copied with the namespace renamed. Part (ii): the count is a sum of binomial coefficients, it has
closed forms in central binomial coefficients on even and odd lengths, it satisfies the recurrence,
and its first four values agree with those of G. Part (iii): S is 1 - 2x^2 C(x^2) with C the Catalan
series of Mathlib, and G is then obtained by inverting S(1+S)^2, whose constant term is 4.
-/

open PowerSeries Finset OMA.S_oeis_a337499_c2

namespace A337499C2Proof

theorem parent : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
      coeff 0 S = 1 →
      S * (1 + S) ^ 2 * G = (4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2 →
      ∀ n : ℕ, 4 ≤ n →
        (2 + (n : ℚ)) * coeff n G + ((n : ℚ)) * coeff (n - 1) G +
          (-2 - 5 * (n : ℚ)) * coeff (n - 2) G + (4 - 4 * (n : ℚ)) * coeff (n - 3) G +
          (-12 + 4 * (n : ℚ)) * coeff (n - 4) G = 0 := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : -16*X^4*(1-4*X^2)*G = 16*X^2*(1+X)*(1-4*X^2) - 16*X^2*(1+X-X^2)*S := by
    linear_combination ((2 - 8*X^2) + (-2 + 4*X^2)*S)*hG + (-4*(1+2*X)*(1-2*X^2) + (16*X^4+2*S+(2-4*X^2)*S^2)*G)*hS
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have h : d⁄dX ℚ G * (X + X^2 - 5*X^3 - 4*X^4 + 4*X^5) + G * (2 + X - 12*X^2 - 8*X^3 + 4*X^4) = 2 + 7*X + 8*X^2 := by
    apply mul_left_cancel₀ (a := X^5*(512*(1-4*X^2)))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by
        simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h))
    linear_combination
      (-32*X^2*(1-4*X^2)*(1+X-X^2))*h2
      - (-64*X-96*X^2+512*X^3+512*X^4-640*X^5)*hD
      + 256*X^4*(1+X-X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

theorem initial (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2) (h0 : coeff 0 S = 1)
    (hG : S * (1 + S) ^ 2 * G = (4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2) :
    coeff 0 G = 1 ∧ coeff 1 G = 2 ∧ coeff 2 G = 4 ∧ coeff 3 G = 6 := by
  have e : ∀ k, coeff k (S * S) = coeff k (1 - 4 * X ^ 2 : ℚ⟦X⟧) := fun k => by rw [← hS, sq]
  have hG' : (S * (2 - 4 * X ^ 2) + 2 - 8 * X ^ 2) * G = (4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2 := by
    linear_combination hG - (2 + S) * G * hS
  have g : ∀ k, coeff k ((S * (2 - 4 * X ^ 2) + 2 - 8 * X ^ 2) * G) =
      coeff k ((4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2 : ℚ⟦X⟧) := fun k => by rw [hG']
  have h0' : constantCoeff S = 1 := by simpa using h0
  have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow, h0', ← map_ofNat (C : ℚ →+* _), coeff_C] at e1 e2 e3
  have s1 : coeff 1 S = 0 := by linarith
  rw [s1] at e2 e3
  have s2 : coeff 2 S = -2 := by linarith
  have s3 : coeff 3 S = 0 := by linarith
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow, coeff_X, h0', ← map_ofNat (C : ℚ →+* _), coeff_C, s1, s2, s3, mul_sub, sub_mul, add_mul] at g0 g1 g2 g3
  simp only [coeff_zero_eq_constantCoeff]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩


def cnt (n : ℕ) : ℕ := ∑ m ∈ range (n + 1), if (m ≤ n - m + 2 ∧ n - m ≤ m + 2) then n.choose m else 0

def toSet {n : ℕ} : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun w := univ.filter fun i => w i = true
  invFun s i := decide (i ∈ s)
  left_inv w := by funext i; simp
  right_inv s := by ext i; simp

lemma votesB_eq {n : ℕ} (w : Fin n → Bool) : votesB w = n - votesA w := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => w i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
  unfold votesA votesB; omega

lemma card_eq (n : ℕ) : Nat.card {w : Fin n → Bool // TiedOrWonByAtMostTwo w} = cnt n := by
  have e : {w : Fin n → Bool // TiedOrWonByAtMostTwo w} ≃
      {s : Finset (Fin n) // s.card ≤ n - s.card + 2 ∧ n - s.card ≤ s.card + 2} :=
    toSet.subtypeEquiv (fun w => by
      unfold TiedOrWonByAtMostTwo; rw [votesB_eq]; rfl)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.sum_powerset_apply_card (α := ℕ)
    (fun m => if (m ≤ n - m + 2 ∧ n - m ≤ m + 2) then 1 else 0) (x := (univ : Finset (Fin n)))
  simp only [card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero, powerset_univ] at this
  rw [cnt, ← this, Finset.card_filter]

lemma cnt_odd (j : ℕ) : cnt (2 * j + 1) = Nat.centralBinom (j + 1) := by
  rw [cnt, ← Finset.sum_filter]
  have : (range (2 * j + 1 + 1)).filter (fun m => m ≤ 2 * j + 1 - m + 2 ∧ 2 * j + 1 - m ≤ m + 2) = {j, j + 1} := by
    ext m; simp; omega
  rw [this, Finset.sum_pair (by omega), Nat.centralBinom_eq_two_mul_choose,
    show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
  exact (Nat.choose_succ_succ (2 * j + 1) j).symm

lemma cnt_even (j : ℕ) : cnt (2 * j) = (2 * j).choose j + 2 * (2 * j).choose (j + 1) := by
  rcases j with _ | i
  · decide
  rw [cnt, ← Finset.sum_filter]
  have : (range (2 * (i + 1) + 1)).filter (fun m => m ≤ 2 * (i + 1) - m + 2 ∧ 2 * (i + 1) - m ≤ m + 2) = {i, i + 1, i + 2} := by
    ext m; simp; omega
  rw [this, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
  have : (2 * (i + 1)).choose i = (2 * (i + 1)).choose (i + 2) := by
    rw [Nat.choose_symm_of_eq_add]; ring
  rw [this]; ring

lemma cnt_even' (j : ℕ) : ((j : ℚ) + 1) * cnt (2 * j) = (3 * j + 1) * Nat.centralBinom j := by
  rw [cnt_even, Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.choose_succ_right_eq (2 * j) j
  have h2 : 2 * j - j = j := by omega
  rw [h2] at h
  have h' : ((2 * j).choose (j + 1) : ℚ) * (j + 1) = (2 * j).choose j * j := by exact_mod_cast h
  push_cast; linear_combination 2 * h'

lemma cb_succ (j : ℕ) : (Nat.centralBinom (j + 1) : ℚ) = 2 * (2 * j + 1) / (j + 1) * Nat.centralBinom j := by
  have := Nat.succ_mul_centralBinom_succ j
  have h : ((j : ℚ) + 1) * Nat.centralBinom (j + 1) = 2 * (2 * j + 1) * Nat.centralBinom j := by exact_mod_cast this
  field_simp; linear_combination h

lemma cnt_even'' (j : ℕ) : (cnt (2 * j) : ℚ) = (3 * j + 1) / (j + 1) * Nat.centralBinom j := by
  have := cnt_even' j; field_simp; linear_combination this

lemma rec (n : ℕ) (hn : 4 ≤ n) :
    (2 + (n : ℚ)) * cnt n + ((n : ℚ)) * cnt (n - 1) +
        (-2 - 5 * (n : ℚ)) * cnt (n - 2) + (4 - 4 * (n : ℚ)) * cnt (n - 3) +
        (-12 + 4 * (n : ℚ)) * cnt (n - 4) = 0 := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 4 ∨ n = 2 * j + 5 := ⟨(n - 4) / 2, by omega⟩
  have h1 := cb_succ j
  have h2 := cb_succ (j + 1)
  have h3 := cb_succ (j + 2)
  · rw [show 2 * j + 4 - 1 = 2 * (j + 1) + 1 by omega, show 2 * j + 4 - 2 = 2 * (j + 1) by omega,
      show 2 * j + 4 - 3 = 2 * j + 1 by omega, show 2 * j + 4 - 4 = 2 * j by omega,
      show 2 * j + 4 = 2 * (j + 2) by omega]
    rw [cnt_odd, cnt_odd, cnt_even'', cnt_even'', cnt_even'']
    rw [show j + 2 = j + 1 + 1 from rfl, h2, h1]
    push_cast; field_simp; ring
  · rw [show 2 * j + 5 - 1 = 2 * (j + 2) by omega, show 2 * j + 5 - 2 = 2 * (j + 1) + 1 by omega,
      show 2 * j + 5 - 3 = 2 * (j + 1) by omega, show 2 * j + 5 - 4 = 2 * j + 1 by omega,
      show 2 * j + 5 = 2 * (j + 2) + 1 by omega]
    rw [cnt_odd, cnt_odd, cnt_odd, cnt_even'', cnt_even'']
    have h1 := cb_succ j
    have h2 := cb_succ (j + 1)
    have h3 := cb_succ (j + 2)
    rw [h3, show j + 2 = j + 1 + 1 from rfl, h2, h1]
    push_cast; field_simp; ring


theorem count (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2) (h0 : coeff 0 S = 1)
    (hG : S * (1 + S) ^ 2 * G = (4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2) :
    ∀ n : ℕ, (cnt n : ℚ) = coeff n G := by
  obtain ⟨i0, i1, i2, i3⟩ := initial S G hS h0 hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n
      · rw [i0, show cnt 0 = 1 by decide]; norm_num
      · rw [i1, show cnt 1 = 2 by decide]; norm_num
      · rw [i2, show cnt 2 = 4 by decide]; norm_num
      · rw [i3, show cnt 3 = 6 by decide]; norm_num
    · have r := parent S G hS h0 hG n hn
      have rc := rec n hn
      rw [ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega)] at rc
      have hpos : (2 + (n : ℚ)) ≠ 0 := by positivity
      have : (2 + (n : ℚ)) * ((cnt n : ℚ) - coeff n G) = 0 := by linear_combination rc - r
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpos
      · linarith

theorem exists_SG : ∃ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 ∧ coeff 0 S = 1 ∧
    S * (1 + S) ^ 2 * G = (4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2 := by
  set K : ℚ⟦X⟧ := expand 2 two_ne_zero (map (Nat.castRingHom ℚ) catalanSeries) with hKdef
  have hK : K ^ 2 * X ^ 2 + 1 = K := by
    have h := congrArg (fun f => expand 2 two_ne_zero (map (Nat.castRingHom ℚ) f)) catalanSeries_sq_mul_X_add_one
    simpa [map_add, map_mul, map_pow, expand_X] using h
  set S : ℚ⟦X⟧ := 1 - 2 * X ^ 2 * K
  have hS : S ^ 2 = 1 - 4 * X ^ 2 := by linear_combination (4 * X ^ 2) * hK
  have h0 : coeff 0 S = 1 := by simp [S, coeff_zero_eq_constantCoeff]
  have hc : constantCoeff (S * (1 + S) ^ 2) ≠ 0 := by
    have : constantCoeff S = 1 := by simpa [coeff_zero_eq_constantCoeff] using h0
    simp [this]
  refine ⟨S, ((4 * X + 2) * S + 4 * X ^ 2 + 4 * X + 2) * (S * (1 + S) ^ 2)⁻¹, hS, h0, ?_⟩
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]

end A337499C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337499_c2.main := by
  refine ⟨A337499C2Proof.parent, ?_, A337499C2Proof.exists_SG⟩
  intro S G hS h0 hG n
  rw [A337499C2Proof.card_eq, A337499C2Proof.count S G hS h0 hG n]
