import OMAStatements.S_mo_248118
import Mathlib

namespace OMA.W265_248118

open Finset

lemma avg {m a : ℕ} (F : (Fin m → Fin a) → ℝ) (j : Fin m) :
    ∑ x, ∑ v, F (Function.update x j v) = (a : ℝ) * ∑ x, F x := by
  let φ := Equiv.funSplitAt j (Fin a)
  have key : ∀ x v, Function.update x j v = φ.symm (v, (φ x).2) := by
    intro x v; ext i
    by_cases h : i = j
    · subst h; simp [φ, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [φ, Equiv.funSplitAt, Equiv.piSplitAt, h]
  calc ∑ x, ∑ v, F (Function.update x j v) = ∑ x, ∑ v, F (φ.symm (v, (φ x).2)) := by
        simp only [key]
    _ = ∑ p : Fin a × ({k // k ≠ j} → Fin a), ∑ v, F (φ.symm (v, p.2)) :=
        Equiv.sum_comp φ (fun p : Fin a × ({k // k ≠ j} → Fin a) => ∑ v, F (φ.symm (v, p.2)))
    _ = ∑ w : Fin a, ∑ r, ∑ v, F (φ.symm (v, r)) := by
        rw [Fintype.sum_prod_type]
    _ = (a : ℝ) * ∑ r, ∑ v, F (φ.symm (v, r)) := by simp [Finset.sum_const]
    _ = (a : ℝ) * ∑ p, F (φ.symm p) := by rw [Fintype.sum_prod_type_right]
    _ = (a : ℝ) * ∑ x, F x := by rw [φ.symm.sum_comp]

variable {n a m : ℕ} (L : (Fin n → Fin a) → ℝ)

lemma L_le (hn : 0 < n) (hU : OMA.S_mo_248118.uniformDeletions L) (hL : ∀ x, 0 ≤ L x)
    (z : Fin n → Fin a) : L z ≤ a := by
  have h := hU ⟨0, hn⟩ z
  simp only [Fintype.card_fin] at h
  rw [← h]
  have := Finset.single_le_sum (f := fun y => L (Function.update z ⟨0, hn⟩ y))
    (fun y _ => hL _) (Finset.mem_univ (z ⟨0, hn⟩))
  simpa using this

lemma sumL (hn : 0 < n) (ha : 1 ≤ a) (hU : OMA.S_mo_248118.uniformDeletions L)
    (e : Fin n ↪ Fin m) :
    ∑ x : Fin m → Fin a, L (x ∘ e) = (Fintype.card (Fin m → Fin a) : ℝ) := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ ha'
  rw [← avg (fun x => L (x ∘ e)) (e ⟨0, hn⟩)]
  have : ∀ x : Fin m → Fin a, ∑ v, L (Function.update x (e ⟨0, hn⟩) v ∘ e) = a := by
    intro x
    simp only [Function.update_comp_eq_of_injective x e.injective]
    have h := hU ⟨0, hn⟩ (x ∘ e)
    simpa using h
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sumLL_good (hn : 0 < n) (ha : 1 ≤ a) (hU : OMA.S_mo_248118.uniformDeletions L)
    (e e' : Fin n ↪ Fin m) (i : Fin n) (hi : e i ∉ Set.range e') :
    ∑ x : Fin m → Fin a, L (x ∘ e) * L (x ∘ e') = (Fintype.card (Fin m → Fin a) : ℝ) := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ ha'
  rw [← avg (fun x => L (x ∘ e) * L (x ∘ e')) (e i)]
  have : ∀ x : Fin m → Fin a,
      ∑ v, L (Function.update x (e i) v ∘ e) * L (Function.update x (e i) v ∘ e') =
        a * L (x ∘ e') := by
    intro x
    simp only [Function.update_comp_eq_of_injective x e.injective,
      Function.update_comp_eq_of_notMem_range x _ hi, ← Finset.sum_mul]
    have h := hU i (x ∘ e)
    simp only [Fintype.card_fin] at h
    rw [h]
  simp only [this, ← Finset.mul_sum, sumL L hn ha hU e']

lemma sumLL_le (hn : 0 < n) (ha : 1 ≤ a) (hU : OMA.S_mo_248118.uniformDeletions L)
    (hL : ∀ x, 0 ≤ L x) (e e' : Fin n ↪ Fin m) :
    ∑ x : Fin m → Fin a, L (x ∘ e) * L (x ∘ e') ≤
      (Fintype.card (Fin m → Fin a) : ℝ) *
        (1 + if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0) := by
  have hc : (0 : ℝ) ≤ (Fintype.card (Fin m → Fin a) : ℝ) := by positivity
  by_cases hb : ∀ i, e i ∈ Set.range e'
  · rw [if_pos hb]
    calc ∑ x : Fin m → Fin a, L (x ∘ e) * L (x ∘ e')
        ≤ ∑ x : Fin m → Fin a, L (x ∘ e) * a := by
          apply Finset.sum_le_sum; intro x _
          exact mul_le_mul_of_nonneg_left (L_le L hn hU hL _) (hL _)
      _ = (Fintype.card (Fin m → Fin a) : ℝ) * a := by
          rw [← Finset.sum_mul, sumL L hn ha hU e]
      _ ≤ _ := by nlinarith
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    rw [sumLL_good L hn ha hU e e' i hi]
    have : (0:ℝ) ≤ if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0 := by
      split_ifs <;> positivity
    nlinarith

lemma bad_count (hn : 0 < n) (e' : Fin n ↪ Fin m) :
    ((Finset.univ.filter (fun e : Fin n ↪ Fin m => ∀ i, e i ∈ Set.range e')).card) ≤ n ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Finset.card_le_card_of_injOn (fun e : Fin n ↪ Fin m => Function.invFun e' ∘ e)
    (s := Finset.univ.filter (fun e : Fin n ↪ Fin m => ∀ i, e i ∈ Set.range e'))
    (t := (Finset.univ : Finset (Fin n → Fin n))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro e₁ h₁ e₂ h₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    ext i
    have := congrFun heq i
    simp only [Function.comp] at this
    have k1 := Function.invFun_eq (h₁ i)
    have k2 := Function.invFun_eq (h₂ i)
    rw [← k1, ← k2, this]

lemma bound (r : ℕ) (hn : 0 < n) (ha : 1 ≤ a) (hU : OMA.S_mo_248118.uniformDeletions L)
    (hL : ∀ x, 0 ≤ L x)
    (hnum : a * n ^ n * n ^ (2 * r) ≤ Fintype.card (Fin n ↪ Fin m)) :
    OMA.S_mo_248118.shuffledTV L m ≤ 1 / (n : ℝ) ^ r := by
  unfold OMA.S_mo_248118.shuffledTV
  simp only [Fintype.expect_eq_sum_div_card]
  set K : ℝ := (Fintype.card (Fin n ↪ Fin m) : ℝ) with hKdef
  set cX : ℝ := (Fintype.card (Fin m → Fin a) : ℝ) with hcX
  have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hnum' : (a : ℝ) * (n : ℝ) ^ n * ((n : ℝ) ^ r) ^ 2 ≤ K := by
    rw [hKdef, ← pow_mul, mul_comm r 2]; exact_mod_cast hnum
  have hK : 0 < K := by
    have : (0 : ℝ) < (a : ℝ) * (n : ℝ) ^ n * ((n : ℝ) ^ r) ^ 2 := by
      have : (0:ℝ) < a := by exact_mod_cast ha
      positivity
    linarith
  have hcpos : 0 < cX := by
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    rw [hcX]; exact_mod_cast Fintype.card_pos
  set D : (Fin m → Fin a) → ℝ := fun x => (∑ e : Fin n ↪ Fin m, L (x ∘ e)) / K with hD
  -- first moment
  have S1 : ∑ x, D x = cX := by
    simp only [hD, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [sumL L hn ha hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    rfl
  -- bad pairs
  have hB : ∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
      (if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0) ≤ K * ((a : ℝ) * (n : ℝ) ^ n) := by
    rw [Finset.sum_comm]
    have : ∀ e' : Fin n ↪ Fin m, ∑ e : Fin n ↪ Fin m,
        (if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0) ≤ (a : ℝ) * (n : ℝ) ^ n := by
      intro e'
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast bad_count hn e'
    calc _ ≤ ∑ e' : Fin n ↪ Fin m, (a : ℝ) * (n : ℝ) ^ n := Finset.sum_le_sum fun e' _ => this e'
      _ = _ := by simp [Finset.sum_const, hKdef]
  -- second moment
  have S2 : ∑ x, D x ^ 2 ≤ cX * (1 + (a : ℝ) * (n : ℝ) ^ n / K) := by
    have e1 : ∑ x, D x ^ 2 = (∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
        ∑ x : Fin m → Fin a, L (x ∘ e) * L (x ∘ e')) / K ^ 2 := by
      calc ∑ x, D x ^ 2 = ∑ x : Fin m → Fin a, (∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
            L (x ∘ e) * L (x ∘ e')) / K ^ 2 := by
            apply Finset.sum_congr rfl; intro x _
            simp only [hD]
            rw [sq, div_mul_div_comm, Finset.sum_mul_sum, sq]
        _ = (∑ x : Fin m → Fin a, ∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
            L (x ∘ e) * L (x ∘ e')) / K ^ 2 := by rw [Finset.sum_div]
        _ = _ := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_comm]
    rw [e1, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
          cX * (1 + if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0) :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ =>
            sumLL_le L hn ha hU hL e e'
      _ = cX * (K * K) + cX * ∑ e : Fin n ↪ Fin m, ∑ e' : Fin n ↪ Fin m,
          (if (∀ i, e i ∈ Set.range e') then (a : ℝ) else 0) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum, hKdef]
          ring
      _ ≤ cX * (K * K) + cX * (K * ((a : ℝ) * (n : ℝ) ^ n)) := by
          have := mul_le_mul_of_nonneg_left hB hcpos.le
          linarith
      _ = _ := by field_simp
  -- variance
  have S3 : ∑ x, (D x - 1) ^ 2 ≤ cX * ((a : ℝ) * (n : ℝ) ^ n / K) := by
    have : ∑ x, (D x - 1) ^ 2 = ∑ x, D x ^ 2 - 2 * ∑ x, D x + cX := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one, one_pow,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcX]
    rw [this, S1]
    nlinarith [S2]
  -- Cauchy-Schwarz
  have S4 : (∑ x, |D x - 1|) ^ 2 ≤ (∑ x, (D x - 1) ^ 2) * cX := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |D x - 1|) (fun _ => (1 : ℝ))
    simpa [sq_abs, hcX] using this
  have hq : (a : ℝ) * (n : ℝ) ^ n / K ≤ (1 / (n : ℝ) ^ r) ^ 2 := by
    rw [div_le_iff₀ hK, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hnum'
  have S5 : (∑ x, |D x - 1|) ^ 2 ≤ (cX * (1 / (n : ℝ) ^ r)) ^ 2 := by
    calc _ ≤ (∑ x, (D x - 1) ^ 2) * cX := S4
      _ ≤ cX * ((a : ℝ) * (n : ℝ) ^ n / K) * cX := mul_le_mul_of_nonneg_right S3 hcpos.le
      _ ≤ cX * (1 / (n : ℝ) ^ r) ^ 2 * cX := by
          apply mul_le_mul_of_nonneg_right _ hcpos.le
          exact mul_le_mul_of_nonneg_left hq hcpos.le
      _ = _ := by ring
  have S6 : ∑ x, |D x - 1| ≤ cX * (1 / (n : ℝ) ^ r) :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun x _ => abs_nonneg _) (by positivity)
      (by norm_num)).mp S5
  have hDx : ∀ x : Fin m → Fin a, (∑ e : Fin n ↪ Fin m, L (x ∘ e)) / K = D x := fun x => rfl
  simp only [hDx]
  rw [div_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ cX * (1 / (n : ℝ) ^ r) := by positivity
  nlinarith

end OMA.W265_248118

theorem OMA.solution : type_of% @OMA.S_mo_248118.main := by
  refine ⟨3, by norm_num, fun C r => ⟨max 2 (max (2 * r) (C + 1)), le_max_left _ _, ?_⟩⟩
  intro n hN a ha haC L hL hU
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hN
  have hnr : 2 * r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hnC : C + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  apply OMA.W265_248118.bound L r (by omega) ha hU hL
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h1 : n ^ (2 * r) ≤ n ^ n := Nat.pow_le_pow_right (by omega) hnr
  have h2 : C * n ^ 2 ≤ n ^ 3 + 1 - n := by
    have : C * n ^ 2 + n ≤ n ^ 3 := by
      have : (C + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hnC
      nlinarith
    omega
  calc a * n ^ n * n ^ (2 * r) ≤ C ^ n * n ^ n * n ^ n := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_right _ haC) h1
    _ = (C * n ^ 2) ^ n := by ring
    _ ≤ (n ^ 3 + 1 - n) ^ n := Nat.pow_le_pow_left h2 n
    _ ≤ (n ^ 3).descFactorial n := Nat.pow_sub_le_descFactorial _ _
