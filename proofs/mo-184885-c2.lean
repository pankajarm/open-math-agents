import OMAStatements.S_mo_184885_c2
import Mathlib

namespace CommutingW3
open OMA.S_mo_184885_c2 MvPolynomial

private lemma mem_vanishing {k : Type} [Field k] {ι : Type} {n : ℕ}
    (S : Set (ι → Matrix (Fin n) (Fin n) k)) (f : MvPolynomial (ι × Fin n × Fin n) k) :
    f ∈ vanishing S ↔ ∀ A ∈ S, eval (fun v : ι × Fin n × Fin n => A v.1 v.2.1 v.2.2) f = 0 := by
  simp [vanishing, Submodule.mem_iInf, RingHom.mem_ker]

private lemma cyclic_comm (k : Type) [Field k] (ι : Type) (n : ℕ) :
    Cyclic k ι n ⊆ Commuting k ι n := by
  rintro A ⟨B, c, h⟩ i j
  rw [h i, h j]
  refine Commute.sum_left _ _ _ (fun a _ => Commute.sum_right _ _ _ (fun b _ => ?_))
  exact ((Commute.pow_pow (Commute.refl B) _ _).smul_left _).smul_right _

private noncomputable def genB (k : Type) [Field k] (ι : Type) (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕ (ι × Fin n)) k) :=
  fun a b => X (Sum.inl (a, b))

private noncomputable def pull (k : Type) [Field k] (ι : Type) (n : ℕ) :
    MvPolynomial (ι × Fin n × Fin n) k →+* MvPolynomial ((Fin n × Fin n) ⊕ (ι × Fin n)) k :=
  (aeval (fun v : ι × Fin n × Fin n =>
    ∑ j : Fin n, X (Sum.inr (v.1, j)) * (genB k ι n ^ (j : ℕ)) v.2.1 v.2.2)).toRingHom

private lemma eval_pull (k : Type) [Field k] (ι : Type) (n : ℕ)
    (B : Matrix (Fin n) (Fin n) k) (c : ι → Fin n → k) (f : MvPolynomial (ι × Fin n × Fin n) k) :
    eval (Sum.elim (fun p : Fin n × Fin n => B p.1 p.2) (fun p : ι × Fin n => c p.1 p.2))
      (pull k ι n f) = eval (fun v : ι × Fin n × Fin n =>
      (∑ j : Fin n, c v.1 j • B ^ (j : ℕ)) v.2.1 v.2.2) f := by
  set x := Sum.elim (fun p : Fin n × Fin n => B p.1 p.2) (fun p : ι × Fin n => c p.1 p.2) with hx
  have h1 : (eval x).mapMatrix (genB k ι n) = B := by
    ext a b
    simp [genB, hx]
  have hB : ∀ (m : ℕ) (a b : Fin n), eval x ((genB k ι n ^ m) a b) = (B ^ m) a b := by
    intro m a b
    conv_rhs => rw [← h1, ← map_pow]
    rfl
  have hc : ∀ (i : ι) (j : Fin n), x (Sum.inr (i, j)) = c i j := fun i j => rfl
  clear_value x
  induction f using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    simp only [pull, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_sum, map_mul, eval_X, hB,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hc]

private lemma cyclic_prime (k : Type) [Field k] [Infinite k] (ι : Type) (n : ℕ) :
    (vanishing (Cyclic k ι n)).IsPrime := by
  have : vanishing (Cyclic k ι n) = RingHom.ker (pull k ι n) := by
    ext f
    rw [mem_vanishing, RingHom.mem_ker]
    constructor
    · intro h
      apply MvPolynomial.funext
      intro x
      have hx : x = Sum.elim (fun p : Fin n × Fin n => (fun a b => x (Sum.inl (a, b))) p.1 p.2)
          (fun p : ι × Fin n => (fun i j => x (Sum.inr (i, j))) p.1 p.2) := by
        funext s
        rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
      rw [hx, eval_pull k ι n (fun a b => x (Sum.inl (a, b))) (fun i j => x (Sum.inr (i, j))), map_zero]
      let B : Matrix (Fin n) (Fin n) k := fun a b => x (Sum.inl (a, b))
      exact h (fun i => ∑ j : Fin n, x (Sum.inr (i, j)) • B ^ (j : ℕ))
        ⟨B, fun i j => x (Sum.inr (i, j)), fun i => rfl⟩
    · rintro h A ⟨B, c, hA⟩
      have := eval_pull k ι n B c f
      rw [h, map_zero] at this
      have e : A = fun i => ∑ j : Fin n, c i j • B ^ (j : ℕ) := _root_.funext hA
      rw [e]
      exact this.symm
  rw [this]
  exact RingHom.ker_isPrime _

private lemma two_cyclic (k : Type) [Field k] (ι : Type) : Commuting k ι 2 = Cyclic k ι 2 := by
  refine Set.Subset.antisymm ?_ (cyclic_comm k ι 2)
  intro A hA
  have key : ∃ B : Matrix (Fin 2) (Fin 2) k, ∀ i, ∃ a b : k, A i = a • (1 : Matrix _ _ k) + b • B := by
    by_cases hs : ∀ i, ∃ a : k, A i = a • (1 : Matrix _ _ k)
    · refine ⟨0, fun i => ?_⟩
      obtain ⟨a, ha⟩ := hs i
      exact ⟨a, 0, by rw [ha]; simp⟩
    · push Not at hs
      obtain ⟨m, hm⟩ := hs
      refine ⟨A m, fun i => ?_⟩
      have h := hA i m
      have e00 := congrFun (congrFun h 0) 0
      have e01 := congrFun (congrFun h 0) 1
      have e10 := congrFun (congrFun h 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
      have fin : ∀ b : k, A i 0 1 = b * A m 0 1 → A i 1 0 = b * A m 1 0 →
          A i 0 0 - A i 1 1 = b * (A m 0 0 - A m 1 1) →
          ∃ a b : k, A i = a • (1 : Matrix _ _ k) + b • A m := by
        intro b h1 h2 h3
        refine ⟨A i 0 0 - b * A m 0 0, b, ?_⟩
        ext p q
        fin_cases p <;> fin_cases q <;> simp [h1, h2]
        linear_combination -h3
      by_cases h1 : A m 0 1 = 0
      · by_cases h2 : A m 1 0 = 0
        · have h3 : A m 0 0 - A m 1 1 ≠ 0 := by
            intro h3
            apply hm (A m 0 0)
            ext p q
            fin_cases p <;> fin_cases q <;> simp [h1, h2]
            linear_combination -h3
          refine fin ((A i 0 0 - A i 1 1) / (A m 0 0 - A m 1 1)) ?_ ?_ (div_mul_cancel₀ _ h3).symm
          · rw [h1, mul_zero]
            apply (mul_eq_zero.1 (?_ : A i 0 1 * (A m 0 0 - A m 1 1) = 0)).resolve_right h3
            rw [h1] at e01
            linear_combination -e01
          · rw [h2, mul_zero]
            apply (mul_eq_zero.1 (?_ : A i 1 0 * (A m 0 0 - A m 1 1) = 0)).resolve_right h3
            rw [h2] at e10
            linear_combination e10
        · refine fin (A i 1 0 / A m 1 0) ?_ (div_mul_cancel₀ _ h2).symm ?_
          · field_simp; linear_combination e00
          · field_simp; linear_combination -e10
      · refine fin (A i 0 1 / A m 0 1) (div_mul_cancel₀ _ h1).symm ?_ ?_
        · field_simp; linear_combination -e00
        · field_simp; linear_combination e01
  obtain ⟨B, hB⟩ := key
  choose a b hab using hB
  refine ⟨B, fun i => ![a i, b i], fun i => ?_⟩
  rw [hab i, Fin.sum_univ_two]
  simp

private lemma not_prime (k : Type) [Field k] :
    ¬ (vanishing {A | A ∈ Commuting k (Fin 2) 2 ∧ ∀ i, (A i).det = 0}).IsPrime := by
  intro hp
  let x : Fin 2 → Fin 2 → Fin 2 → MvPolynomial (Fin 2 × Fin 2 × Fin 2) k := fun i a b => X (i, a, b)
  let g := x 0 0 0 * x 1 0 0 + x 0 0 1 * x 1 1 0 + x 0 1 0 * x 1 0 1 + x 0 1 1 * x 1 1 1
  let f := (x 0 0 0 + x 0 1 1) * (x 1 0 0 + x 1 1 1) - g
  have hfg : f * g ∈ vanishing {A | A ∈ Commuting k (Fin 2) 2 ∧ ∀ i, (A i).det = 0} := by
    rw [mem_vanishing]
    rintro A ⟨hA, hd⟩
    rw [two_cyclic] at hA
    obtain ⟨B, c, hc⟩ := hA
    have d0 := hd 0
    have d1 := hd 1
    have hc' : ∀ i, A i = c i 0 • (1 : Matrix _ _ k) + c i 1 • B := by
      intro i; rw [hc i, Fin.sum_univ_two]; simp
    rw [hc', Matrix.det_fin_two] at d0 d1
    simp only [f, g, x, map_mul, map_add, map_sub, eval_X, hc']
    simp at d0 d1 ⊢
    generalize c 0 0 = a at *
    generalize c 0 1 = b at *
    generalize c 1 0 = a' at *
    generalize c 1 1 = b' at *
    generalize B 0 0 = p at *
    generalize B 0 1 = q at *
    generalize B 1 0 = r at *
    generalize B 1 1 = s at *
    rw [← mul_eq_zero]
    linear_combination (2 * a' + b' * (p + s)) ^ 2 * d0 + (2 * a + b * (p + s)) ^ 2 * d1
      - 4 * ((a + b * p) * (a + b * s) - b * q * (b * r)) * d1
  rcases hp.mem_or_mem hfg with h | h
  · rw [mem_vanishing] at h
    have := h ![!![1, 0; 0, 0], !![0, 0; 0, 1]] ⟨by
      intro i j; fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply], by
      intro i; fin_cases i <;> simp⟩
    simp [f, g, x] at this
  · rw [mem_vanishing] at h
    have := h ![!![1, 0; 0, 0], !![1, 0; 0, 0]] ⟨by
      intro i j; fin_cases i <;> fin_cases j <;> simp, by
      intro i; fin_cases i <;> simp⟩
    simp [f, g, x] at this

end CommutingW3

open CommutingW3 in
theorem OMA.solution : type_of% @OMA.S_mo_184885_c2.main := by
  refine ⟨fun k _ _ ι n => ⟨cyclic_comm k ι n, cyclic_prime k ι n⟩, fun k _ ι => two_cyclic k ι, ?_,
    fun k _ => not_prime k⟩
  intro k _ _ ι
  rw [two_cyclic]
  exact cyclic_prime k ι 2
