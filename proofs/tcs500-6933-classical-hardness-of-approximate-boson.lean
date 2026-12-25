import OMAStatements.S_tcs500_6933_classical_hardness_of_approximate_boson
import Mathlib

namespace OMA_H_O
open OMA.S_tcs500_6933_classical_hardness_of_approximate_boson

noncomputable def S {α : Type*} [Fintype α] (v : α → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem S_nonneg {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ S v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem mink {α : Type*} [Fintype α] (p q : α → ℂ) (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hp : S p ≤ a ^ 2 * K) (hq : S q ≤ b ^ 2 * K) : S (fun x => p x + q x) ≤ (a + b) ^ 2 * K := by
  have key : ∀ v : α → ℂ, ‖WithLp.toLp 2 v‖ = Real.sqrt (S v) := fun v => by
    rw [EuclideanSpace.norm_eq]; rfl
  have h := norm_add_le (WithLp.toLp 2 p) (WithLp.toLp 2 q)
  have e : WithLp.toLp 2 p + WithLp.toLp 2 q = WithLp.toLp 2 (fun x => p x + q x) := rfl
  rw [e, key, key, key] at h
  have h1 : Real.sqrt (S p) ≤ a * Real.sqrt K := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hK]; exact hp
  have h2 : Real.sqrt (S q) ≤ b * Real.sqrt K := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hK]; exact hq
  have h3 : Real.sqrt (S (fun x => p x + q x)) ≤ (a + b) * Real.sqrt K := by linarith
  have h4 := (Real.sqrt_le_iff.1 h3).2
  rwa [mul_pow, Real.sq_sqrt hK] at h4

theorem iso {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : IsUnitary U) (v : Fin m → ℂ) :
    S (U.mulVec v) = S v := by
  have key : ∀ w : Fin m → ℂ, ((S w : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [S, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.conj_mul' (w i)
    simpa using this.symm
  have : ((S (U.mulVec v) : ℝ) : ℂ) = ((S v : ℝ) : ℂ) := by
    rw [key, key, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  exact_mod_cast this

noncomputable def T {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (φ : (Fin n → Fin m) → ℂ)
    (f : Fin n → Fin m) : ℂ := ∑ g : Fin n → Fin m, (∏ i, U (f i) (g i)) * φ g

theorem sum_cons {m n : ℕ} {β : Type*} [AddCommMonoid β] (F : (Fin (n+1) → Fin m) → β) :
    ∑ f, F f = ∑ x : Fin m, ∑ f' : Fin n → Fin m, F (Fin.cons x f') := by
  rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]; rfl

theorem T_cons {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (φ : (Fin (n+1) → Fin m) → ℂ) (x : Fin m)
    (f : Fin n → Fin m) : T U (n+1) φ (Fin.cons x f) =
      ∑ y, U x y * T U n (fun g => φ (Fin.cons y g)) f := by
  simp only [T]
  rw [sum_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

theorem T_iso {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : IsUnitary U) :
    ∀ (n : ℕ) (φ : (Fin n → Fin m) → ℂ), S (T U n φ) = S φ
  | 0, φ => by simp [S, T, Subsingleton.elim _ (default : Fin 0 → Fin m)]
  | n+1, φ => by
    unfold S
    rw [sum_cons, sum_cons, Finset.sum_comm]
    simp only [T_cons]
    have h : ∀ f : Fin n → Fin m, ∑ x, ‖∑ y, U x y * T U n (fun g => φ (Fin.cons y g)) f‖ ^ 2
      = ∑ y, ‖T U n (fun g => φ (Fin.cons y g)) f‖ ^ 2 := fun f =>
        iso hU (fun y => T U n (fun g => φ (Fin.cons y g)) f)
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => T_iso hU n _

theorem opsq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {c : ℝ} (h : OpNormLe A c)
    (v : Fin m → ℂ) : S (A.mulVec v) ≤ c ^ 2 * S v := by
  have h1 := (Real.sqrt_le_iff.1 (h v)).2
  rw [mul_pow, l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h1
  exact h1

theorem T_diff {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ} (hU : IsUnitary U) (hV : IsUnitary V)
    {ε : ℝ} (hε : 0 ≤ ε) (h : OpNormLe (U - V) ε) :
    ∀ (n : ℕ) (φ : (Fin n → Fin m) → ℂ), S (fun f => T U n φ f - T V n φ f) ≤ (n * ε) ^ 2 * S φ
  | 0, φ => by simp [S, T]
  | n+1, φ => by
    let p : Fin m × (Fin n → Fin m) → ℂ := fun z =>
      (U - V).mulVec (fun y => T U n (fun g => φ (Fin.cons y g)) z.2) z.1
    let q : Fin m × (Fin n → Fin m) → ℂ := fun z =>
      V.mulVec (fun y => T U n (fun g => φ (Fin.cons y g)) z.2 - T V n (fun g => φ (Fin.cons y g)) z.2) z.1
    have hφ : S φ = ∑ y, S (fun g => φ (Fin.cons y g)) := sum_cons _
    have hp : S p ≤ ε ^ 2 * S φ := by
      rw [hφ]
      calc S p = ∑ f : Fin n → Fin m, S ((U - V).mulVec (fun y => T U n (fun g => φ (Fin.cons y g)) f)) := by
            unfold S; rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ ≤ ∑ f : Fin n → Fin m, ε ^ 2 * S (fun y => T U n (fun g => φ (Fin.cons y g)) f) :=
            Finset.sum_le_sum fun f _ => opsq h _
        _ = ε ^ 2 * ∑ y, S (T U n (fun g => φ (Fin.cons y g))) := by
            rw [← Finset.mul_sum]; unfold S; rw [Finset.sum_comm]
        _ = _ := by simp only [T_iso hU]
    have hq : S q ≤ (n * ε) ^ 2 * S φ := by
      rw [hφ]
      calc S q = ∑ f : Fin n → Fin m, S (V.mulVec (fun y => T U n (fun g => φ (Fin.cons y g)) f - T V n (fun g => φ (Fin.cons y g)) f)) := by
            unfold S; rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ y, S (fun f => T U n (fun g => φ (Fin.cons y g)) f - T V n (fun g => φ (Fin.cons y g)) f) := by
            simp only [iso hV]; unfold S; rw [Finset.sum_comm]
        _ ≤ ∑ y, (n * ε) ^ 2 * S (fun g => φ (Fin.cons y g)) :=
            Finset.sum_le_sum fun y _ => T_diff hU hV hε h n _
        _ = _ := by rw [Finset.mul_sum]
    have hm := mink p q ε (n * ε) (S φ) hε (by positivity) (S_nonneg _) hp hq
    have e : S (fun f => T U (n+1) φ f - T V (n+1) φ f) = S (fun z => p z + q z) := by
      unfold S
      rw [sum_cons, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => ?_
      congr 2
      show T U (n+1) φ (Fin.cons x f) - T V (n+1) φ (Fin.cons x f) = p (x, f) + q (x, f)
      rw [T_cons, T_cons]
      simp only [p, q, Matrix.mulVec, dotProduct, Matrix.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine hm.trans (le_of_eq ?_)
    push_cast; ring

open Classical in
noncomputable def psi {n m : ℕ} (ι : Fin n → Fin m) (g : Fin n → Fin m) : ℂ :=
  if g ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) => ι ∘ σ) then 1 else 0

theorem comp_inj {n m : ℕ} {ι : Fin n → Fin m} (h : Function.Injective ι) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => ι ∘ σ) := fun a b hab =>
  Equiv.ext fun i => h (congrFun hab i)

theorem S_psi {n m : ℕ} {ι : Fin n → Fin m} (h : Function.Injective ι) : S (psi ι) = n.factorial := by
  classical
  have : ∀ g, ‖psi ι g‖ ^ 2 = if g ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) => ι ∘ σ) then (1:ℝ) else 0 := by
    intro g; unfold psi; split_ifs <;> simp
  simp only [S, this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_image_of_injective _ (comp_inj h)]
  simp [Fintype.card_perm]

theorem perm_eq {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) {ι : Fin n → Fin m} (h : Function.Injective ι)
    (f : Fin n → Fin m) : perm (Matrix.submatrix U f ι) = T U n (psi ι) f := by
  classical
  simp only [T, psi, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image (fun a _ b _ hab => comp_inj h hab)]
  rfl

theorem S_perm {n m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : IsUnitary U) {ι : Fin n → Fin m}
    (h : Function.Injective ι) : ∑ f, ‖perm (Matrix.submatrix U f ι)‖ ^ 2 = (n.factorial : ℝ) := by
  simp only [perm_eq U h]
  exact (T_iso hU n _).trans (S_psi h)

theorem perm_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitary U) : ‖perm U‖ ≤ 1 := by
  classical
  have h := S_perm hU (Function.injective_id : Function.Injective (id : Fin n → Fin n))
  have h1 : ∑ f ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) => (id : Fin n → Fin n) ∘ σ),
      ‖perm (Matrix.submatrix U f id)‖ ^ 2 ≤ (n.factorial : ℝ) := by
    rw [← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  rw [Finset.sum_image (fun a _ b _ hab => comp_inj Function.injective_id hab)] at h1
  have h2 : ∀ σ : Equiv.Perm (Fin n), perm (Matrix.submatrix U ((id : Fin n → Fin n) ∘ σ) id) = perm U := by
    intro σ
    unfold perm
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
  have hp : (0:ℝ) < n.factorial := by positivity
  have h3 : ‖perm U‖ ^ 2 ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith [norm_nonneg (perm U)]

theorem tv {α : Type*} [Fintype α] (a b : α → ℂ) (N d : ℝ) (hN : 0 < N) (hd : 0 ≤ d) (ha : S a = N)
    (hb : S b = N) (hab : S (fun x => a x - b x) ≤ d ^ 2 * N) :
    tvDist (fun x => ‖a x‖ ^ 2 / N) (fun x => ‖b x‖ ^ 2 / N) ≤ d := by
  have h1 : ∀ x, |‖a x‖ ^ 2 / N - ‖b x‖ ^ 2 / N| ≤ ‖a x - b x‖ * (‖a x‖ + ‖b x‖) / N := by
    intro x
    rw [← sub_div, abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    rw [show ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = (‖a x‖ - ‖b x‖) * (‖a x‖ + ‖b x‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖a x‖ + ‖b x‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖a x - b x‖) (fun x => ‖a x‖ + ‖b x‖)
  have h2 : ∑ x, (‖a x‖ + ‖b x‖) ^ 2 ≤ 4 * N := by
    calc _ ≤ ∑ x, (2 * ‖a x‖ ^ 2 + 2 * ‖b x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]
      _ = 2 * S a + 2 * S b := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ = 4 * N := by rw [ha, hb]; ring
  have h3 : (∑ x, ‖a x - b x‖ * (‖a x‖ + ‖b x‖)) ≤ 2 * d * N := by
    apply le_of_sq_le_sq _ (by positivity)
    calc _ ≤ _ := cs
      _ ≤ (d ^ 2 * N) * (4 * N) := mul_le_mul hab h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  unfold tvDist
  have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [← Finset.sum_div] at h4
  have h5 := h4.trans (div_le_div_of_nonneg_right h3 hN.le)
  rw [mul_div_assoc, div_self hN.ne'] at h5
  linarith

theorem markov {α : Type*} [Fintype α] (p q : α → ℝ) (P : α → Prop) [DecidablePred P] (c : ℝ)
    (h : ∀ x, P x → c ≤ |p x - q x|) : ((Finset.univ.filter P).card : ℝ) * c ≤ 2 * tvDist p q := by
  have h1 : ((Finset.univ.filter P).card : ℝ) * c ≤ ∑ x ∈ Finset.univ.filter P, |p x - q x| := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx => h x (Finset.mem_filter.1 hx).2
  have h2 : ∑ x ∈ Finset.univ.filter P, |p x - q x| ≤ ∑ x, |p x - q x| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  unfold tvDist
  linarith

theorem perm2 (A : Matrix (Fin 2) (Fin 2) ℂ) : perm A = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  have : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  unfold perm
  rw [this, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

theorem s2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem hU : IsUnitary homBeamsplitter := by
  unfold IsUnitary
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, homBeamsplitter, s2] <;> norm_num

theorem bp (x y : Fin 2) : bosonProb homBeamsplitter id ![x, y] = if x = y then 1 / 2 else 0 := by
  unfold bosonProb
  rw [perm2]
  fin_cases x <;> fin_cases y <;> simp [homBeamsplitter, s2] <;> norm_num

end OMA_H_O

open OMA.S_tcs500_6933_classical_hardness_of_approximate_boson OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_tcs500_6933_classical_hardness_of_approximate_boson.main := by
  refine ⟨?_, fun n U h => perm_le h, ?_, ?_, hU, by simp [bp], by simp [bp], ?_⟩
  · intro n m U ι h hi
    refine ⟨fun f => by unfold bosonProb; positivity, ?_⟩
    unfold bosonProb
    rw [← Finset.sum_div, S_perm h hi, div_self (by positivity)]
  · intro n m U V ι ε h1 h2 hi he h
    have hN : (0:ℝ) < n.factorial := by positivity
    have := tv (T U n (psi ι)) (T V n (psi ι)) n.factorial (n * ε) hN (by positivity)
      ((T_iso h1 n _).trans (S_psi hi)) ((T_iso h2 n _).trans (S_psi hi))
      (by have := T_diff h1 h2 he h n (psi ι); rwa [S_psi hi] at this)
    simp only [← perm_eq _ hi] at this
    exact this
  · intro n m U ι q α β γ hb ha hg
    exact ⟨markov _ _ _ _ fun x hx => hx, markov _ _ _ _ fun x hx =>
      (mul_le_mul_of_nonneg_left hx.1 hg).trans hx.2.le⟩
  · unfold tvDist
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, bp]
    norm_num [abs_of_pos, abs_of_neg]
