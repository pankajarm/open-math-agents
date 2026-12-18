import OMAStatements.S_mo_188670
import Mathlib.Tactic

open OMA.S_mo_188670

namespace OMA_mo_188670

private lemma intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [intSum, ih]; ring

private lemma intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    intSum (fun i => c * f i) n = c * intSum f n := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih]; ring

private lemma intSum_comm (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
    intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [intSum, intSum, ← ih, intSum, intSum, add_zero]
  | succ k ih =>
    simp only [intSum, ih, ← intSum_add]

private lemma intSum_eq_zero (f : Nat → Int) (n : Nat) (hf : ∀ i < n, f i = 0) :
    intSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k),
      add_zero]

private lemma intSum_ite_eq (a n : Nat) (ha : a < n) (f : Nat → Int) :
    intSum (fun r => if a = r then f r else 0) n = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [intSum]
    by_cases hka : a = k
    · subst hka
      rw [intSum_eq_zero _ a (fun r hr => by simp [show a ≠ r by omega]), zero_add]
      simp
    · rw [ih (by omega), if_neg hka, add_zero]

private lemma intSum_two_mul (f : Nat → Int) (m : Nat) :
    intSum f (2 * m) = intSum (fun s => f (2 * s)) m + intSum (fun s => f (2 * s + 1)) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h, intSum, intSum, ih, intSum, intSum]
    ring

private lemma popcount_le (n s : Nat) : popcount n s ≤ n := by
  induction n generalizing s with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount]
    have := ih (s / 2)
    omega

private lemma part1 (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (D_plus : V →ₗ[K] W) (D_minus : W →ₗ[K] V) :
    (∀ lam : K, lam ≠ 0 →
      Module.finrank K (LinearMap.ker (D_minus.comp D_plus - lam • LinearMap.id)) =
      Module.finrank K (LinearMap.ker (D_plus.comp D_minus - lam • LinearMap.id))) ∧
    (Module.finrank K (LinearMap.range D_plus) = Module.finrank K (LinearMap.range D_minus) →
      (Module.finrank K (LinearMap.ker D_plus) : Int) -
        (Module.finrank K (LinearMap.ker D_minus) : Int) =
      (Module.finrank K V : Int) - (Module.finrank K W : Int)) := by
  constructor
  · intro lam hlam
    let e : LinearMap.ker (D_minus.comp D_plus - lam • LinearMap.id) ≃ₗ[K]
            LinearMap.ker (D_plus.comp D_minus - lam • LinearMap.id) :=
      { toFun := fun v => ⟨D_plus v.1, by
          have hv : D_minus (D_plus v.1) = lam • v.1 := by
            have := v.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
            exact this
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          rw [hv, map_smul]⟩
        map_add' := fun u v => Subtype.ext (map_add D_plus u.1 v.1)
        map_smul' := fun c v => Subtype.ext (map_smul D_plus c v.1)
        invFun := fun w => ⟨lam⁻¹ • D_minus w.1, by
          have hw : D_plus (D_minus w.1) = lam • w.1 := by
            have := w.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
            exact this
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          rw [map_smul, map_smul, hw, map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hlam,
            inv_mul_cancel₀ hlam]⟩
        left_inv := fun v => Subtype.ext (by
          have hv : D_minus (D_plus v.1) = lam • v.1 := by
            have := v.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
            exact this
          dsimp only
          rw [hv, smul_smul, inv_mul_cancel₀ hlam, one_smul])
        right_inv := fun w => Subtype.ext (by
          have hw : D_plus (D_minus w.1) = lam • w.1 := by
            have := w.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
            exact this
          dsimp only
          rw [map_smul, hw, smul_smul, inv_mul_cancel₀ hlam, one_smul]) }
    exact e.finrank_eq
  · intro hrank
    have hV := LinearMap.finrank_range_add_finrank_ker D_plus
    have hW := LinearMap.finrank_range_add_finrank_ker D_minus
    omega

private lemma part2 (K : Type) [Field K] (n : Nat) (C : Nat → Type)
    [∀ r, AddCommGroup (C r)] [∀ r, Module K (C r)] [∀ r, Module.Finite K (C r)]
    (d : ∀ r, C r →ₗ[K] C (r + 1)) (hdn : d n = 0) :
    intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (n + 1) =
    intSum (fun r =>
      (-1 : Int) ^ r *
        ((Module.finrank K (LinearMap.ker (d r)) : Int) -
          (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
      (n + 1) := by
  have htelescope : ∀ k : Nat,
      intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (k + 1) -
      intSum (fun r =>
        (-1 : Int) ^ r *
          ((Module.finrank K (LinearMap.ker (d r)) : Int) -
            (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
        (k + 1) =
      (-1 : Int) ^ k * (Module.finrank K (LinearMap.range (d k)) : Int) := by
    intro k
    induction k with
    | zero =>
      simp only [intSum, zero_add, pow_zero, one_mul, ↓reduceIte, sub_zero]
      have h0 := LinearMap.finrank_range_add_finrank_ker (d 0)
      omega
    | succ m ih =>
      have hL : intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (m + 2) =
          intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (m + 1) +
          (-1 : Int) ^ (m + 1) * (Module.finrank K (C (m + 1)) : Int) := rfl
      have hR : intSum (fun r => (-1 : Int) ^ r *
          ((Module.finrank K (LinearMap.ker (d r)) : Int) -
            (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int)))) (m + 2) =
          intSum (fun r => (-1 : Int) ^ r *
            ((Module.finrank K (LinearMap.ker (d r)) : Int) -
              (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int)))) (m + 1) +
          (-1 : Int) ^ (m + 1) *
            ((Module.finrank K (LinearMap.ker (d (m + 1))) : Int) -
              (Module.finrank K (LinearMap.range (d m)) : Int)) := by
        rw [intSum]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rfl
      rw [hL, hR]
      have hm := LinearMap.finrank_range_add_finrank_ker (d (m + 1))
      have hm' : (Module.finrank K (C (m + 1)) : Int) =
          (Module.finrank K (LinearMap.range (d (m + 1))) : Int) +
          (Module.finrank K (LinearMap.ker (d (m + 1))) : Int) := by omega
      rw [hm', pow_succ]
      linear_combination ih
  have hfn : Module.finrank K (LinearMap.range (d n)) = 0 := by
    rw [hdn, LinearMap.range_zero, finrank_bot]
  have h := htelescope n
  rw [hfn, Nat.cast_zero, mul_zero] at h
  linarith

private lemma part3 (n : Nat) (circles : Nat → Nat) (M : Nat) (q : Int) :
    intSum (fun r => (-1 : Int) ^ r * khovanovGradDim n circles M q r) (n + 1) =
      kauffmanBracket n circles M q := by
  unfold khovanovGradDim kauffmanBracket
  have h1 : intSum (fun r => (-1 : Int) ^ r *
        intSum (fun s => if popcount n s = r then q ^ (r + (M - circles s)) * (q ^ 2 + 1) ^ circles s else 0) (2 ^ n))
        (n + 1) =
      intSum (fun r =>
        intSum (fun s => if popcount n s = r then (-1 : Int) ^ r * (q ^ (r + (M - circles s)) * (q ^ 2 + 1) ^ circles s) else 0)
          (2 ^ n)) (n + 1) := by
    congr 1; funext r
    rw [← intSum_mul_left]
    congr 1; funext s
    split_ifs <;> ring
  rw [h1, intSum_comm]
  congr 1; funext s
  rw [intSum_ite_eq (popcount n s) (n + 1) (Nat.lt_succ_of_le (popcount_le n s))]
  ring

private lemma part4 (n : Nat) (circles : Nat → Nat) (M : Nat) (q : Int) :
    kauffmanBracket (n + 1) circles M q =
      kauffmanBracket n (fun s => circles (2 * s)) M q -
      q * kauffmanBracket n (fun s => circles (2 * s + 1)) M q := by
  unfold kauffmanBracket
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, intSum_two_mul, ← intSum_mul_left]
  have hEven : intSum (fun s =>
      (-1 : Int) ^ popcount (n + 1) (2 * s) *
        q ^ (popcount (n + 1) (2 * s) + (M - circles (2 * s))) *
        (q ^ 2 + 1) ^ circles (2 * s)) (2 ^ n) =
      intSum (fun s =>
        (-1 : Int) ^ popcount n s *
          q ^ (popcount n s + (M - circles (2 * s))) *
          (q ^ 2 + 1) ^ circles (2 * s)) (2 ^ n) := by
    congr 1; funext s
    have hp : popcount (n + 1) (2 * s) = popcount n s := by
      simp [popcount]
    rw [hp]
  have hOdd : intSum (fun s =>
      (-1 : Int) ^ popcount (n + 1) (2 * s + 1) *
        q ^ (popcount (n + 1) (2 * s + 1) + (M - circles (2 * s + 1))) *
        (q ^ 2 + 1) ^ circles (2 * s + 1)) (2 ^ n) =
      -(intSum (fun s => q *
        ((-1 : Int) ^ popcount n s *
          q ^ (popcount n s + (M - circles (2 * s + 1))) *
          (q ^ 2 + 1) ^ circles (2 * s + 1))) (2 ^ n)) := by
    rw [show -(intSum _ (2 ^ n)) = (-1 : Int) * intSum _ (2 ^ n) by ring, ← intSum_mul_left]
    congr 1; funext s
    have hp : popcount (n + 1) (2 * s + 1) = popcount n s + 1 := by
      simp only [popcount]
      have h1 : (2 * s + 1) % 2 = 1 := by omega
      have h2 : (2 * s + 1) / 2 = s := by omega
      rw [h1, h2]; omega
    rw [hp, pow_succ, show popcount n s + 1 + (M - circles (2 * s + 1)) =
      (popcount n s + (M - circles (2 * s + 1))) + 1 by omega, pow_succ]
    ring
  rw [hEven, hOdd, sub_eq_add_neg]

end OMA_mo_188670

theorem OMA.solution : type_of% @OMA.S_mo_188670.main :=
  ⟨OMA_mo_188670.part1, OMA_mo_188670.part2, OMA_mo_188670.part3, OMA_mo_188670.part4⟩
