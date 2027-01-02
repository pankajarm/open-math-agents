import OMAStatements.S_oeis_a236332_c2
import Mathlib

/-!
# Proof of `oeis-a236332-c2` (Dihedral 4-tuple orbit counts, Barker's generating function, and Howroyd's formulas)

- Part 1 (`closed_form`): Preserved from the parent proofs of `oeis-a236332` by `@ceejcake`
  (PR 25427) and `@anywheredoor` (PR 169571, current proof on `main`, blob `21bf2d8b90f1`).
- Part 2 (`gf_eq`): Coefficient-by-coefficient proof of Colin Barker's cleared-denominator rational
  generating function in `PowerSeries ℤ`, using `a 0 = 0` and the exact formula
  `4 * a(n) = 9 + 7 * (-1)^n + 2 * n^3` for `n ≥ 1`.
- Part 3 (`howroyd_formulas`): Immediate algebraic derivation of Andrew Howroyd's even and odd
  formulas from the exact `2 * a(n)` identities.

Credit: `@pankajarm`; extending `@ceejcake` (PR 24006, PR 25427) and `@anywheredoor` (PR 169571,
current proof on `main`).
-/

namespace A236332C2

open Finset PowerSeries OMA.S_oeis_a236332_c2

private def pair {A : Type*} [DecidableEq A] [Neg A] (x : A) : Finset A := {x, -x}

private theorem pair_eq {A : Type*} [DecidableEq A] [InvolutiveNeg A] {x y : A} :
    pair x = pair y ↔ x ∈ pair y := by
  constructor
  · rintro h
    rw [← h]
    simp [pair]
  · simp only [pair, mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · rfl
    · simpa only [neg_neg] using pair_comm _ _

private def differences {k : ℕ} (t : Fin 4 → ZMod (k + 1)) : Fin 3 → ZMod (k + 1) :=
  fun i => t i.succ - t 0

private theorem differences_surjective (k : ℕ) : Function.Surjective (differences (k := k)) := by
  intro d
  refine ⟨Fin.cases 0 d, ?_⟩
  funext i
  simp [differences]

private def orbitZ (k : ℕ) (t : Fin 4 → ZMod (k + 1)) : Finset (Fin 4 → ZMod (k + 1)) :=
  univ.image fun p : Bool × ZMod (k + 1) => fun i => if p.1 then p.2 - t i else p.2 + t i

private theorem mem_orbitZ {k : ℕ} (t u : Fin 4 → ZMod (k + 1)) :
    u ∈ orbitZ k t ↔ differences u ∈ pair (differences t) := by
  simp only [orbitZ, mem_image, mem_univ, true_and, Prod.exists, Bool.exists_bool,
    Bool.false_eq_true, if_false, if_true, pair, mem_insert, mem_singleton]
  constructor
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · left; funext i; simp only [differences]; ring
    · right; funext i; simp only [differences, Pi.neg_apply]; ring
  · rintro (h | h)
    · left
      refine ⟨u 0 - t 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · ring
      · have hi := congrFun h i
        simp only [differences] at hi
        linear_combination -hi
    · right
      refine ⟨u 0 + t 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · ring
      · have hi := congrFun h i
        simp only [differences, Pi.neg_apply] at hi
        linear_combination -hi

private theorem orbit_count (k : ℕ) : a (k + 1) =
    (univ.image (pair (A := Fin 3 → ZMod (k + 1)))).card := by
  have project (t : Fin 4 → ZMod (k + 1)) :
      (orbitZ k t).image differences = pair (differences t) := by
    ext d
    simp only [mem_image, mem_orbitZ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro h
      obtain ⟨u, rfl⟩ := differences_surjective k d
      exact ⟨u, h, rfl⟩
  have himage : ((univ.image (orbitZ k)).image (Finset.image differences)) =
      univ.image (pair (A := Fin 3 → ZMod (k + 1))) := by
    rw [image_image,
      show Finset.image differences ∘ orbitZ k = pair ∘ differences from funext project,
      ← image_image, image_univ_of_surjective (differences_surjective k)]
  change (univ.image (orbitZ k)).card = _
  rw [← himage]
  symm
  apply card_image_of_injOn
  intro o ho p hp h
  obtain ⟨t, -, rfl⟩ := mem_image.mp ho
  obtain ⟨u, -, rfl⟩ := mem_image.mp hp
  rw [project, project] at h
  ext v
  simp only [mem_orbitZ, h]

private theorem pair_count (A : Type*) [Fintype A] [DecidableEq A] [InvolutiveNeg A] :
    Fintype.card A + ((univ : Finset A).filter fun x => -x = x).card =
      2 * (univ.image (pair (A := A))).card := by
  rw [← card_univ, card_eq_sum_card_image pair univ,
    card_eq_sum_card_fiberwise (f := pair) (t := univ.image pair)
      (fun x _ => mem_image_of_mem pair (mem_univ x)), ← sum_add_distrib, mul_comm 2]
  apply sum_const_nat
  intro p hp
  obtain ⟨x, -, rfl⟩ := mem_image.mp hp
  have hpair : (univ.filter fun y => pair y = pair x) = pair x := by
    ext y
    simp [pair_eq]
  have hfixed : ((univ.filter fun y => -y = y).filter fun y => pair y = pair x) =
      (pair x).filter fun y => -y = y := by
    ext y
    simp [pair_eq, and_comm]
  rw [hpair, hfixed]
  by_cases hx : -x = x
  · simp [pair, hx, filter_singleton]
  · have hne : x ≠ -x := Ne.symm hx
    simp [pair, hx, hne, filter_insert, filter_singleton, card_pair hne]

private theorem fixed_count (n : ℕ) [NeZero n] :
    ((univ : Finset (ZMod n)).filter fun x => -x = x).card = if Even n then 2 else 1 := by
  have hmem (x : ZMod n) : x ∈ (univ.filter fun y => -y = y) ↔ x = 0 ∨ 2 * x.val = n := by
    simpa using ZMod.neg_eq_self_iff x
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have hp : 0 < m := by have := NeZero.ne n; omega
    have hv : (m : ZMod n).val = m := ZMod.val_cast_of_lt (by omega)
    have hf : (univ : Finset (ZMod n)).filter (fun x => -x = x) = {0, (m : ZMod n)} := by
      ext x
      have hx : x = (m : ZMod n) ↔ x.val = m := by
        constructor
        · rintro rfl
          exact hv
        · exact fun h => ZMod.val_injective n (h.trans hv.symm)
      simp only [hmem, mem_insert, mem_singleton, hx, show 2 * x.val = n ↔ x.val = m by omega]
    rw [hf, card_pair]
    intro h
    have := congrArg ZMod.val h
    simp [hv] at this
    omega
  · have hf : (univ : Finset (ZMod n)).filter (fun x => -x = x) = {0} := by
      ext x
      simp only [hmem, mem_singleton, or_iff_left_iff_imp]
      exact fun hx => (he ⟨x.val, by omega⟩).elim
    simp [hf]

private theorem fixed_triples (n : ℕ) [NeZero n] :
    ((univ : Finset (Fin 3 → ZMod n)).filter fun d => -d = d).card =
      (if Even n then 2 else 1) ^ 3 := by
  have hs : ((univ : Finset (Fin 3 → ZMod n)).filter fun d => -d = d) =
      Fintype.piFinset (fun _ => (univ : Finset (ZMod n)).filter fun x => -x = x) := by
    ext d
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hs, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, fixed_count]

private lemma a_exact (n : ℕ) (hn : 1 ≤ n) :
    4 * (a n : ℤ) = 9 + 7 * (-1) ^ n + 2 * (n : ℤ) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := pair_count (Fin 3 → ZMod (k + 1))
  rw [← orbit_count, fixed_triples, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
  · have he : Even (k + 1) := ⟨m, by omega⟩
    have hp : (-1 : ℤ) ^ (k + 1) = 1 := by rw [hm, pow_mul]; norm_num
    rw [if_pos he] at h
    rw [hp]
    have hz : ((k + 1 : ℕ) : ℤ) ^ 3 + 8 = 2 * (a (k + 1) : ℤ) := by exact_mod_cast h
    linarith
  · have he : ¬ Even (k + 1) := by rintro ⟨j, hj⟩; omega
    have hp : (-1 : ℤ) ^ (k + 1) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
    rw [if_neg he] at h
    rw [hp]
    have hz : ((k + 1 : ℕ) : ℤ) ^ 3 + 1 = 2 * (a (k + 1) : ℤ) := by exact_mod_cast h
    linarith

private lemma closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = (9 + 7 * (-1) ^ n + 2 * (n : ℤ) ^ 3) / 4 := by
  have h := a_exact n hn
  omega

private lemma a_zero : a 0 = 0 := by
  unfold a
  simp

private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((PowerSeries.X - 1) ^ 4 * (PowerSeries.X + 1)) =
      -PowerSeries.X *
        (4 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 2
          - 5 * PowerSeries.X - 1) := by
  let G : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hlhs : G * ((X - 1 : PowerSeries ℤ) ^ 4 * (X + 1)) =
      G - C 3 * (G * X ^ 1) + C 2 * (G * X ^ 2) + C 2 * (G * X ^ 3)
        - C 3 * (G * X ^ 4) + G * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hrhs : (-X * (4 * X ^ 4 - 12 * X ^ 3 + 8 * X ^ 2 - 5 * X - 1) : PowerSeries ℤ) =
      C 1 * X ^ 1 + C 5 * X ^ 2 - C 8 * X ^ 3 + C 12 * X ^ 4 - C 4 * X ^ 5 := by
    simp only [map_one, map_ofNat]
    ring
  have hG : ∀ k : ℕ, coeff k G = (a k : ℤ) := fun k => by simp [G]
  change G * ((X - 1) ^ 4 * (X + 1)) = _
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, hG]
  have ha0 : (a 0 : ℤ) = 0 := by exact_mod_cast a_zero
  have ha1 : (a 1 : ℤ) = 1 := by rw [closed_form 1 (by omega)]; norm_num
  have ha2 : (a 2 : ℤ) = 8 := by rw [closed_form 2 (by omega)]; norm_num
  have ha3 : (a 3 : ℤ) = 14 := by rw [closed_form 3 (by omega)]; norm_num
  have ha4 : (a 4 : ℤ) = 36 := by rw [closed_form 4 (by omega)]; norm_num
  have ha5 : (a 5 : ℤ) = 63 := by rw [closed_form 5 (by omega)]; norm_num
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hn6
  · norm_num only; rw [ha0]; norm_num
  · norm_num only; rw [ha0, ha1]; norm_num
  · norm_num only; rw [ha0, ha1, ha2]; norm_num
  · norm_num only; rw [ha0, ha1, ha2, ha3]; norm_num
  · norm_num only; rw [ha0, ha1, ha2, ha3, ha4]; norm_num
  · norm_num only; rw [ha0, ha1, ha2, ha3, ha4, ha5]; norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn6
    have e0 := a_exact (6 + m) (by omega)
    have e1 := a_exact (5 + m) (by omega)
    have e2 := a_exact (4 + m) (by omega)
    have e3 := a_exact (3 + m) (by omega)
    have e4 := a_exact (2 + m) (by omega)
    have e5 := a_exact (1 + m) (by omega)
    have hpow : (-1 : ℤ) ^ (6 + m) = (-1) ^ m ∧ (-1 : ℤ) ^ (5 + m) = -(-1) ^ m ∧
        (-1 : ℤ) ^ (4 + m) = (-1) ^ m ∧ (-1 : ℤ) ^ (3 + m) = -(-1) ^ m ∧
        (-1 : ℤ) ^ (2 + m) = (-1) ^ m ∧ (-1 : ℤ) ^ (1 + m) = -(-1) ^ m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pow_add] <;> ring
    simp only [show 1 ≤ 6 + m by omega, show 2 ≤ 6 + m by omega, show 3 ≤ 6 + m by omega,
      show 4 ≤ 6 + m by omega, show 5 ≤ 6 + m by omega,
      show 6 + m - 1 = 5 + m by omega, show 6 + m - 2 = 4 + m by omega,
      show 6 + m - 3 = 3 + m by omega, show 6 + m - 4 = 2 + m by omega,
      show 6 + m - 5 = 1 + m by omega,
      show ¬ 5 + m = 0 by omega, show ¬ 4 + m = 0 by omega, show ¬ 3 + m = 0 by omega,
      show ¬ 2 + m = 0 by omega, show ¬ 1 + m = 0 by omega, ↓reduceIte]
    rw [hpow.1] at e0; rw [hpow.2.1] at e1; rw [hpow.2.2.1] at e2
    rw [hpow.2.2.2.1] at e3; rw [hpow.2.2.2.2.1] at e4; rw [hpow.2.2.2.2.2] at e5
    push_cast at e0 e1 e2 e3 e4 e5
    linarith

private lemma howroyd_formulas :
    (∀ n : ℕ, 1 ≤ n → Even n →
      (a n : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 4) / 2 + 8 ∧
      2 * (a n : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 4) + 16) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n →
      (a n : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + (n : ℤ) + 1) / 2 + 1 ∧
      2 * (a n : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + (n : ℤ) + 1) + 2) := by
  constructor
  · intro n hn he
    have h := a_exact n hn
    rw [he.neg_one_pow] at h
    have h2 : 2 * (a n : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 + 2 * (n : ℤ) + 4) + 16 := by
      linarith
    exact ⟨by omega, h2⟩
  · intro n hn ho
    have h := a_exact n hn
    rw [ho.neg_one_pow] at h
    have h2 : 2 * (a n : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + (n : ℤ) + 1) + 2 := by
      linarith
    exact ⟨by omega, h2⟩

end A236332C2

theorem OMA.solution : type_of% @OMA.S_oeis_a236332_c2.main :=
  ⟨A236332C2.closed_form, A236332C2.gf_eq, A236332C2.howroyd_formulas⟩
