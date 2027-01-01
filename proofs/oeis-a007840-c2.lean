import OMAStatements.S_oeis_a007840_c2
import Mathlib

/-
Route. First conjunct: the merged proof of the parent edition oeis-a007840 (by @ivillar, pull request
13843, shortened by @romechenko, pull request 59409), copied below with its namespace renamed and its
final theorem made a private lemma. Second conjunct: the permutations of n letters with k cycles number
s(n, k) (lemmas by lane 3's helper LT-A1: removing the letter 0 either drops a fixed point or splices it
out of a cycle, which gives the Stirling recursion), and each such permutation has k! linear orders of
its cycles; summing over k gives a(n).
-/

namespace OMA.P_oeis_a007840_c2

namespace Parent

open Finset
open Nat
open Real

/-! Yanev's integral formula for A007840 (the parent proof, @ivillar and @romechenko).

For x > 0, Gamma(x + n) / Gamma(x) is the rising factorial x (x + 1) ... (x + n - 1), whose
coefficient of x^k is the unsigned Stirling number of the first kind s(n, k) (both satisfy the
same recurrence). So the integrand is e^(-x) times the sum of s(n, k) x^k, and the integral of
x^k e^(-x) over (0, ∞) is Gamma(k + 1) = k!. -/

open MeasureTheory Polynomial

theorem stirling_zero_mul (n : ℕ) : stirlingFirst n 0 * n = 0 := by
  cases n <;> simp

theorem coeff_ascPochhammer (n k : ℕ) :
    (ascPochhammer ℝ n).coeff k = (stirlingFirst n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_natCast]
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_X_zero, mul_zero, zero_add, ih,
        stirlingFirst_succ_zero, cast_zero]
      exact_mod_cast stirling_zero_mul n
    | succ k =>
      rw [coeff_mul_X, ih, ih, stirlingFirst_succ_succ]
      push_cast
      ring

theorem gamma_add_nat (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Gamma (x + n) = (ascPochhammer ℝ n).eval x * Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 := by push_cast; ring
    have h2 : x + (n : ℝ) ≠ 0 := by
      have hn : (0 : ℝ) ≤ n := cast_nonneg n
      exact ne_of_gt (by linarith)
    rw [h1, Gamma_add_one h2, ih, ascPochhammer_succ_eval]
    ring

theorem integral_pow_exp (k : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x ^ k) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), exp (-x) * x ^ k = (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hconv := GammaIntegral_convergent hpos
  have heq : Set.EqOn (fun x : ℝ => exp (-x) * x ^ ((k : ℝ) + 1 - 1))
      (fun x : ℝ => exp (-x) * x ^ k) (Set.Ioi 0) := by
    intro x _
    simp only
    rw [add_sub_cancel_right, rpow_natCast]
  constructor
  · exact hconv.congr_fun heq measurableSet_Ioi
  · rw [← Gamma_nat_eq_factorial, Gamma_eq_integral hpos]
    exact (setIntegral_congr_fun measurableSet_Ioi heq).symm

theorem integral_eq_sum (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Gamma (x + n) / (exp x * Gamma x) =
      ∑ k ∈ range (n + 1), (stirlingFirst n k : ℝ) * (k.factorial : ℝ) := by
  have h1 : Set.EqOn (fun x : ℝ => Gamma (x + n) / (exp x * Gamma x))
      (fun x : ℝ => ∑ k ∈ range (n + 1),
        (stirlingFirst n k : ℝ) * (exp (-x) * x ^ k)) (Set.Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    have hG : Gamma x ≠ 0 := (Gamma_pos_of_pos hx').ne'
    have hE : exp x ≠ 0 := (exp_pos x).ne'
    simp only
    rw [gamma_add_nat n hx', eval_eq_sum_range, ascPochhammer_natDegree, exp_neg,
      sum_mul, sum_div]
    apply sum_congr rfl
    intro k _
    rw [coeff_ascPochhammer]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, (integral_pow_exp k).2]
  · intro k _
    exact ((integral_pow_exp k).1).const_mul _

private lemma yanev_integral : ∀ n : ℕ,
    (OMA.S_oeis_a007840_c2.a n : ℝ) =
      ∫ x in Set.Ioi (0 : ℝ), Gamma (x + n) / (exp x * Gamma x) := by
  intro n
  rw [integral_eq_sum]
  unfold OMA.S_oeis_a007840_c2.a
  push_cast
  exact sum_congr rfl (fun k _ => mul_comm _ _)

end Parent

namespace Count

open Equiv Equiv.Perm OMA.S_oeis_a007840_c2

/-! The count of ordered cycle factorizations (lemmas up to `card_numCycles_eq_stirlingFirst`
by lane 3's helper LT-A1). -/

theorem sameCycle_of_apply_eq {β : Type*} {τ : Perm β} {a b : β} (h : τ a = b) :
    τ.SameCycle a b := by
  rw [← h]; exact sameCycle_apply_right.2 (SameCycle.refl τ a)

/-- Pushing `SameCycle` forward along a map that moves each point by at most a cycle step. -/
theorem sameCycle_map {α β : Type*} [Finite β] {τ : Perm β} {e : Perm α} (g : β → α)
    (hg : ∀ b, e.SameCycle (g b) (g (τ b))) {a b : β} (h : τ.SameCycle a b) :
    e.SameCycle (g a) (g b) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ', mul_apply]
    exact ih.trans (hg _)

theorem decomp_zero {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    decomposeFin.symm (p, e) 0 = p := by simp

theorem decomp_succ_zero {n : ℕ} (e : Perm (Fin n)) (x : Fin n) :
    decomposeFin.symm (0, e) x.succ = (e x).succ := by simp

theorem decomp_succ_succ {n : ℕ} (e : Perm (Fin n)) (q x : Fin n) :
    decomposeFin.symm (q.succ, e) x.succ = if e x = q then 0 else (e x).succ := by
  rw [decomposeFin_symm_apply_succ]
  split_ifs with h
  · rw [h]; exact swap_apply_right _ _
  · exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h' => h (Fin.succ_injective _ h'))

theorem card_quot_empty (σ : Perm (Fin 0)) : numCycles σ = 0 := by
  unfold numCycles
  have : IsEmpty (Quotient (SameCycle.setoid σ)) :=
    ⟨fun q => Quotient.inductionOn q (fun a => a.elim0)⟩
  exact Nat.card_of_isEmpty

/-- Removing `0`, which is a fixed point, drops one cycle. -/
theorem numCycles_decomp_zero {n : ℕ} (e : Perm (Fin n)) :
    numCycles (decomposeFin.symm (0, e)) = numCycles e + 1 := by
  set τ := decomposeFin.symm ((0 : Fin (n + 1)), e) with hτ
  have hpow : ∀ (i : ℕ) (x : Fin n), (τ ^ i) x.succ = ((e ^ i) x).succ := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [pow_succ', mul_apply, ih, hτ, decomp_succ_zero, pow_succ', mul_apply]
  have key : ∀ x y : Fin n, τ.SameCycle x.succ y.succ ↔ e.SameCycle x y := by
    intro x y
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      rw [hpow] at hi
      exact ⟨(i : ℤ), by rw [zpow_natCast]; exact Fin.succ_injective _ hi⟩
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      exact ⟨(i : ℤ), by rw [zpow_natCast, hpow, hi]⟩
  have hfix : Function.IsFixedPt τ 0 := decomp_zero 0 e
  let Φ : Option (Quotient (SameCycle.setoid e)) → Quotient (SameCycle.setoid τ) := fun o =>
    match o with
    | none => Quotient.mk _ 0
    | some c => Quotient.map Fin.succ (fun x y h => (key x y).2 h) c
  have hinj : Function.Injective Φ := by
    intro o₁ o₂ h
    match o₁, o₂ with
    | none, none => rfl
    | none, some c =>
      induction c using Quotient.inductionOn with
      | h x =>
        have h' : τ.SameCycle 0 x.succ := Quotient.exact h
        exact absurd (h'.eq_of_left hfix).symm (Fin.succ_ne_zero x)
    | some c, none =>
      induction c using Quotient.inductionOn with
      | h x =>
        have h' : τ.SameCycle x.succ 0 := Quotient.exact h
        exact absurd (h'.eq_of_right hfix) (Fin.succ_ne_zero x)
    | some c₁, some c₂ =>
      induction c₁ using Quotient.inductionOn with
      | h x =>
        induction c₂ using Quotient.inductionOn with
        | h y =>
          have h' : τ.SameCycle x.succ y.succ := Quotient.exact h
          exact congrArg some (Quotient.sound ((key x y).1 h'))
  have hsurj : Function.Surjective Φ := by
    intro c
    induction c using Quotient.inductionOn with
    | h b =>
      refine Fin.cases ⟨none, rfl⟩ (fun x => ⟨some (Quotient.mk _ x), rfl⟩) b
  unfold numCycles
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Finite.card_option]

/-- Splicing `0` into the cycle of `q.succ` keeps the number of cycles. -/
theorem numCycles_decomp_succ {n : ℕ} (q : Fin n) (e : Perm (Fin n)) :
    numCycles (decomposeFin.symm (q.succ, e)) = numCycles e := by
  set τ := decomposeFin.symm (q.succ, e) with hτ
  have h0 : τ 0 = q.succ := decomp_zero _ e
  have hs : ∀ x, τ x.succ = if e x = q then 0 else (e x).succ := decomp_succ_succ e q
  let g : Fin (n + 1) → Fin n := fun b => Fin.cases q id b
  have hg : ∀ b, e.SameCycle (g b) (g (τ b)) := by
    intro b
    refine Fin.cases ?_ (fun x => ?_) b
    · rw [h0]; exact SameCycle.refl _ _
    · rw [hs]
      split_ifs with hx
      · show e.SameCycle x q
        rw [← hx]; exact sameCycle_of_apply_eq rfl
      · show e.SameCycle x (e x)
        exact sameCycle_of_apply_eq rfl
  have hf : ∀ x : Fin n, τ.SameCycle x.succ (e x).succ := by
    intro x
    by_cases hx : e x = q
    · have h1 : τ x.succ = 0 := by rw [hs, if_pos hx]
      have h2 : τ 0 = (e x).succ := by rw [h0, hx]
      exact (sameCycle_of_apply_eq h1).trans (sameCycle_of_apply_eq h2)
    · exact sameCycle_of_apply_eq (by rw [hs, if_neg hx])
  have key : ∀ x y : Fin n, τ.SameCycle x.succ y.succ ↔ e.SameCycle x y := by
    intro x y
    constructor
    · intro h
      exact sameCycle_map g hg h
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction i with
      | zero => exact SameCycle.refl _ _
      | succ i ih =>
        rw [pow_succ', mul_apply]
        exact ih.trans (hf _)
  let Φ : Quotient (SameCycle.setoid e) → Quotient (SameCycle.setoid τ) :=
    Quotient.map Fin.succ (fun x y h => (key x y).2 h)
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    induction c₁ using Quotient.inductionOn with
    | h x =>
      induction c₂ using Quotient.inductionOn with
      | h y =>
        have h' : τ.SameCycle x.succ y.succ := Quotient.exact h
        exact Quotient.sound ((key x y).1 h')
  have hsurj : Function.Surjective Φ := by
    intro c
    induction c using Quotient.inductionOn with
    | h b =>
      refine Fin.cases ⟨Quotient.mk _ q, ?_⟩ (fun x => ⟨Quotient.mk _ x, rfl⟩) b
      exact Quotient.sound (sameCycle_of_apply_eq h0).symm
  unfold numCycles
  exact (Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)).symm

theorem sum_count_succ (n k : ℕ) :
    (∑ σ : Perm (Fin (n + 1)), if numCycles σ = k then 1 else 0) =
      (∑ e : Perm (Fin n), if numCycles e + 1 = k then 1 else 0) +
        n * ∑ e : Perm (Fin n), if numCycles e = k then 1 else 0 := by
  rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [numCycles_decomp_zero, numCycles_decomp_succ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem sum_count_eq (n k : ℕ) :
    (∑ σ : Perm (Fin n), if numCycles σ = k then 1 else 0) = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    rw [Fintype.sum_unique]
    rw [card_quot_empty]
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    rw [sum_count_succ, ih]
    cases k with
    | zero =>
      have : (∑ e : Perm (Fin n), if numCycles e + 1 = 0 then 1 else 0) = 0 := by simp
      rw [this, Nat.stirlingFirst_succ_zero]
      cases n with
      | zero => simp
      | succ m => rw [Nat.stirlingFirst_succ_zero, mul_zero, add_zero]
    | succ k =>
      simp only [Nat.add_right_cancel_iff]
      rw [ih, Nat.stirlingFirst_succ_succ, add_comm]

/-- The number of permutations of `n` letters with exactly `k` cycles is the unsigned
Stirling number of the first kind. -/
theorem card_numCycles_eq_stirlingFirst (n k : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // numCycles σ = k} = Nat.stirlingFirst n k := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_count_eq]

theorem numCycles_le {n : ℕ} (σ : Perm (Fin n)) : numCycles σ ≤ n := by
  unfold numCycles
  have := Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective
  simpa using this

theorem card_orders {n : ℕ} (σ : Perm (Fin n)) :
    Nat.card (Fin (numCycles σ) ≃ Quotient (SameCycle.setoid σ)) = (numCycles σ).factorial := by
  classical
  have e : Fin (numCycles σ) ≃ Quotient (SameCycle.setoid σ) := (Finite.equivFin _).symm
  have : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]

private lemma card_factorizations (n : ℕ) : Nat.card (OrderedCycleFactorization n) = a n := by
  classical
  unfold OrderedCycleFactorization
  rw [Nat.card_sigma]
  simp only [card_orders]
  unfold a
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := numCycles) (fun σ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (numCycles_le σ)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const,
    smul_eq_mul, ← card_numCycles_eq_stirlingFirst, Fintype.card_subtype, mul_comm]

end Count

end OMA.P_oeis_a007840_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a007840_c2.main :=
  ⟨OMA.P_oeis_a007840_c2.Parent.yanev_integral, OMA.P_oeis_a007840_c2.Count.card_factorizations⟩
