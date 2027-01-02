import OMAStatements.S_mo_295303_c2
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring

open OMA.S_mo_295303_c2

namespace GradedTrace

variable {K : Type} [Field K] {m : ℕ}

private noncomputable def rows (P : Matrix (Fin m) (Fin m) K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ∃ j, P i j ≠ 0)

private lemma mem_rows (P : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    i ∈ rows P ↔ ∃ j, P i j ≠ 0 := by
  classical
  simp [rows]

private lemma trace_count (k : ℕ) (P : Matrix (Fin m) (Fin m) K)
    (hk : (rows P).card ≤ k) (hp : P * P = P) :
    ∃ d : ℕ, (∑ i, P i i) = d ∧ (P ≠ 0 → d ≠ 0) := by
  classical
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases h0 : P = 0
    · exact ⟨0, by simp [h0], fun h => (h h0).elim⟩
    obtain ⟨i, j, h⟩ : ∃ i j, P i j ≠ 0 := by
      by_contra hn
      apply h0
      apply Matrix.ext
      intro a b
      exact Classical.byContradiction (fun he => hn ⟨a,b,he⟩)
    have prod (a b : Fin m) : ∑ t, P a t * P t b = P a b := by
      rw [← Matrix.mul_apply, hp]
    let R := Matrix.of fun a b => P a j * (P i j)⁻¹ * P i b
    have pr : P * R = R := by
      apply Matrix.ext
      intro a b
      simp only [Matrix.mul_apply, R, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul, prod]
    have rowi (b : Fin m) : R i b = P i b := by
      simp [R, mul_inv_cancel₀ h]
    have rp (Q : Matrix (Fin m) (Fin m) K) (hq : P * Q = Q)
        (hi : ∀ b, Q i b = P i b) : R * Q = R := by
      apply Matrix.ext
      intro a b
      have he : ∑ t, P i t * Q t b = P i b := by rw [← Matrix.mul_apply, hq, hi]
      simp only [Matrix.mul_apply, R, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, he]
    let S := P - R
    have hs : S * S = S := by
      unfold S
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp, pr,
        rp P hp (fun _ => rfl), rp R pr rowi, sub_self, sub_zero]
    have lt : (rows S).card < k := by
      apply lt_of_lt_of_le _ hk
      apply Finset.card_lt_card
      constructor
      · intro a ha
        obtain ⟨b, hb⟩ := (mem_rows _ _).mp ha
        rw [mem_rows]
        by_contra hn
        have hz (u : Fin m) : P a u = 0 := Classical.byContradiction (fun H => hn ⟨u,H⟩)
        exact hb (by simp [S, R, hz])
      · intro hin
        obtain ⟨b, hb⟩ := (mem_rows _ _).mp (hin ((mem_rows _ _).mpr ⟨j,h⟩))
        exact hb (by simp [S, rowi])
    obtain ⟨d, hd, _⟩ := ih _ lt S (le_refl _) hs
    have tr : (∑ a, R a a) = 1 := by
      calc
        _ = (∑ a, P i a * P a j) * (P i j)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          simp only [R, Matrix.of_apply]
          ring
        _ = 1 := by rw [prod, mul_inv_cancel₀ h]
    refine ⟨d + 1, ?_, fun _ => Nat.succ_ne_zero _⟩
    simp only [S, Matrix.sub_apply, Finset.sum_sub_distrib, tr] at hd
    rw [Nat.cast_add, Nat.cast_one]
    exact sub_eq_iff_eq_add.mp hd

end GradedTrace

theorem OMA.solution : type_of% @OMA.S_mo_295303_c2.main := by
  intro K _ _ n p q f reverseMaps spl restrict
  constructor
  · intro negligible
    obtain ⟨g, hg, reg⟩ := spl
    funext j
    change f j = 0
    let P := f j * g j
    have idem : P * P = P := by
      unfold P
      rw [← Matrix.mul_assoc, reg]
    obtain ⟨d, hd, pos⟩ := GradedTrace.trace_count _ P (le_refl _) idem
    have test := negligible _ (restrict g hg j)
    unfold pairing at test
    rw [Finset.sum_eq_single j] at test
    · simp only [if_true] at test
      have hz : (∑ i, P i i) = 0 :=
        (mul_eq_zero.mp test).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      have hd0 : d = 0 := Nat.cast_eq_zero.mp (hd.symm.trans hz)
      have hp : P = 0 := Classical.byContradiction (fun hn => pos hn hd0)
      have he : P * f j = f j := reg j
      rw [hp, Matrix.zero_mul] at he
      exact he.symm
    · intro i _ hij
      simp [hij]
    · simp
  · rintro rfl g _
    simp [pairing]
