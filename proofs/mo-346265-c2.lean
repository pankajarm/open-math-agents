import OMAStatements.S_mo_346265_c2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_346265_c2 Polynomial

private lemma onAtom (f : List ℕ → Chains) (l : List ℕ) :
    Finsupp.linearCombination ℚ f (atom l) = f l := by
  simp [atom]

private lemma atoms {f g : Chains →ₗ[ℚ] Chains} (h : ∀ l, f (atom l) = g (atom l)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro l a
  have ha : Finsupp.single l a = a • atom l := by simp [atom]
  rw [ha, map_smul, map_smul, h]

private noncomputable def J (a : ℕ) := Finsupp.linearCombination ℚ (merge a)

private lemma da (l : List ℕ) : D (atom l) = differential l := onAtom _ _
private lemma ja (a : ℕ) (l : List ℕ) : J a (atom l) = merge a l := onAtom _ _
private lemma pa (a : ℕ) (l : List ℕ) : prepend a (atom l) = atom (a :: l) := onAtom _ _

private lemma dp (a : ℕ) (z : Chains) :
    D (prepend a z) = J a z - prepend a (D z) := by
  have h : D.comp (prepend a) = J a - (prepend a).comp D := by
    apply atoms
    intro l
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, pa, ja, da, differential]
  exact DFunLike.congr_fun h z

private lemma jp (a b : ℕ) (z : Chains) : J a (prepend b z) = prepend (a+b+1) z := by
  have h : (J a).comp (prepend b) = prepend (a+b+1) := by
    apply atoms
    intro l
    simp only [LinearMap.comp_apply, pa, ja, merge]
  exact DFunLike.congr_fun h z

private lemma hp (a : ℕ) (z : Chains) : H (prepend (a+1) z) = prepend 0 (prepend a z) := by
  have h : H.comp (prepend (a+1)) = (prepend 0).comp (prepend a) := by
    apply atoms
    intro l
    simp only [LinearMap.comp_apply, pa, H, onAtom]
  exact DFunLike.congr_fun h z

private lemma hzero (z : Chains) : H (prepend 0 z) = 0 := by
  have h : H.comp (prepend 0) = 0 := by
    apply atoms
    intro l
    simp only [LinearMap.comp_apply, pa, H, onAtom, LinearMap.zero_apply]
  exact DFunLike.congr_fun h z

private lemma rp (a b : ℕ) (z : Chains) : retract (prepend a (prepend b z)) = 0 := by
  have h : retract.comp ((prepend a).comp (prepend b)) = 0 := by
    apply atoms
    intro l
    cases a <;> simp only [LinearMap.comp_apply, pa, retract, onAtom, LinearMap.zero_apply]
  exact DFunLike.congr_fun h z

private lemma rd (l : List ℕ) : retract (differential l) = 0 := by
  match l with
  | [] => simp [differential]
  | [a] => simp [differential, merge]
  | a :: b :: l =>
    rw [differential, merge, map_sub, differential, map_sub, map_sub, rp]
    cases a <;> cases l <;> simp [merge, retract, onAtom, pa]

private lemma squareZero (l : List ℕ) : D (differential l) = 0 := by
  induction l with
  | nil => simp [differential]
  | cons a l ih =>
    rw [differential, map_sub, dp, ih, map_zero, sub_zero]
    cases l with
    | nil => simp [merge, differential]
    | cons b l =>
      rw [merge, da, differential, differential, map_sub, jp]
      cases l with
      | nil => simp [merge]
      | cons c l =>
        rw [merge, merge, ja, merge]
        have h : a + (b+c+1) + 1 = a+b+1+c+1 := by omega
        rw [h, sub_self]

private lemma contract (l : List ℕ) :
    D (H (atom l)) + H (D (atom l)) = atom l - retract (atom l) := by
  rw [da]
  match l with
  | [] => simp [differential, H, retract, onAtom]
  | [0] => simp [differential, merge, H, retract, onAtom]
  | 0 :: b :: l =>
    rw [differential, merge, map_sub, hzero]
    simp [H, retract, onAtom]
  | (a+1) :: l =>
    rw [differential, map_sub, hp]
    have hj : H (merge (a+1) l) = prepend 0 (merge a l) := by
      cases l with
      | nil => simp [merge]
      | cons b l =>
        simp only [merge, pa, H, onAtom]
        rw [show a+1+b = a+b+1 by omega]
    rw [hj, ← map_sub, ← differential]
    simp only [H, retract, onAtom, da, differential, merge, zero_add, sub_zero]
    abel

private lemma retractAtom (l : List ℕ) :
    D (retract (atom l)) = 0 ∧ retract (retract (atom l)) = retract (atom l) := by
  match l with
  | [] | [0] | 0 :: _ :: _ | (_+1) :: _ =>
    simp [retract, onAtom, da, differential, merge]

private lemma pairingPow (f : ℚ[X]) (k : ℕ) : pairing f (X^k) = word f k := by
  rw [show (X : ℚ[X])^k = monomial k 1 by rw [← C_mul_X_pow_eq_monomial, map_one, one_mul],
    pairing, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp
  · simp

private lemma factorialNe (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

private lemma restricted (φ : ℚ[X] →ₗ[ℚ] ℚ) :
    (∃! f, pairing f = φ) ↔ ∃ N : ℕ, ∀ k ≥ N, φ (X^k) = 0 := by
  constructor
  · rintro ⟨f, rfl, _⟩
    refine ⟨f.natDegree + 1, fun k hk => ?_⟩
    rw [pairingPow, word, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · rintro ⟨N,hN⟩
    let f := ∑ i ∈ Finset.range N, monomial i (φ (X^i) / (i.factorial : ℚ))
    have hf (k : ℕ) : word f k = φ (X^k) := by
      simp only [f, word, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split
      · exact mul_div_cancel₀ _ (factorialNe k)
      · rename_i h
        rw [mul_zero, hN k (le_of_not_gt h)]
    refine ⟨f, ?_, ?_⟩
    · apply Polynomial.lhom_ext'
      intro n
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul,
        pairingPow, hf]
    · intro g hg
      apply Polynomial.ext
      intro n
      apply mul_left_cancel₀ (factorialNe n)
      change word g n = word f n
      rw [← pairingPow, hg, hf]

private lemma chooseFact (i j : ℕ) :
    ((i+j).factorial : ℚ) = ((i+j).choose j : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) := by
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial i j).symm

theorem OMA.solution : type_of% @OMA.S_mo_346265_c2.main := by
  refine ⟨?_, ?_, pairingPow, restricted, ?_, ?_⟩
  · intro z
    have a : D.comp D = 0 :=
      atoms fun l => show D (D (atom l)) = 0 by rw [da, squareZero]
    have b : D.comp H + H.comp D = LinearMap.id - retract := atoms contract
    have c : D.comp retract = 0 := atoms fun l => (retractAtom l).1
    have d : retract.comp D = 0 :=
      atoms fun l => show retract (D (atom l)) = 0 by rw [da, rd]
    have e : retract.comp retract = retract := atoms fun l => (retractAtom l).2
    exact ⟨DFunLike.congr_fun a z, DFunLike.congr_fun b z, DFunLike.congr_fun c z,
      DFunLike.congr_fun d z, DFunLike.congr_fun e z⟩
  · rintro _ _ ⟨m, rfl⟩
    have h (k : ℕ) : bar^[k+k] (.polynomial 0) = .polynomial (-((k+k : ℕ) : ℤ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show k.succ + k.succ = 2 + (k+k) by omega, Function.iterate_add_apply, ih]
        change Model.polynomial (-((k+k : ℕ) : ℤ) - 1 - 1) = _
        congr 1
        omega
    rw [Function.iterate_add_apply]
    exact h m
  · intro f g m
    simp only [pairingPow, shuffle, word, coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have h : i+j=m := Finset.mem_antidiagonal.mp hij
    subst m
    rw [chooseFact]
    ring
  · intro f i j
    rw [← pow_add, pairingPow]
    exact ⟨rfl, by unfold deconcat word; rw [chooseFact]; ring⟩
