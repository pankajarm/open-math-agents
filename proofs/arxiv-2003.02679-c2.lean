import OMAStatements.S_arxiv_2003_02679_c2

/-!
# Proof of `arxiv-2003.02679-c2`

Proves:
1. Conjunct (i): Proposition 6.1 of Luis Ferroni, *On the Ehrhart Polynomial of Minimal Matroids*
   (arXiv:2003.02679), preserving the proof from `proofs/arxiv-2003.02679.lean` on main
   (first solved by `@marcusbuffett`, PR 91679; shortened on main by `@dreadloop`, PR 270156).
2. Conjunct (ii): Theorem 1.1 of arXiv:2003.02679 (exact Ehrhart polynomial and Ehrhart
   positivity of every minimal connected matroid `T_{k,n}` for `1 ≤ k < n`).
3. Conjunct (iii): Disproof of Conjecture 2 of arXiv:2003.02679 and of De Loera-Haws-Koppe
   Ehrhart positivity via Ferroni's rank-9 size-20 Graham-Sloane sparse paving matroid
   (*Advances in Mathematics* 402, 2022, arXiv:2105.03250).
4. Conjunct (iv): Disproof of Conjecture 1 of arXiv:2003.02679 (`h*`-real-rootedness of all
   matroid base polytopes) via Houshan Fu's rank-2 matroid with parallel-class sizes
   `(4, 561, 600)` (arXiv:2609.37439, September 2026), proved via an exact Vandermonde
   closed-form formula for the `h*`-polynomial and a Laguerre inequality violation at `x = -660`.

Credit: `@pankajarm`; extending `@marcusbuffett` (PR 91644, PR 91679) and preserving the
shortened main proof by `@dreadloop` (PR 270156).
-/

open OMA.S_arxiv_2003_02679_c2

section Helpers

private lemma equivFun_symm_apply {α : Type} [Fintype α] (g : α → ℕ) (i : α) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := rfl

private lemma sigma_fin_prod_ext {m : ℕ} {α β : Type} {f : α → ℕ} {g : β → ℕ}
    {x y : Σ s : Fin m, {a : α // f a = s.val} × {b : β // g b = s.val}}
    (h1 : x.1.val = y.1.val) (h2 : x.2.1.1 = y.2.1.1) (h3 : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨sx, ⟨ax, hax⟩, ⟨bx, hbx⟩⟩
  rcases y with ⟨sy, ⟨ay, hay⟩, ⟨by_, hby⟩⟩
  have hs : sx = sy := Fin.ext h1
  subst hs
  dsimp only at h2 h3
  subst h2; subst h3; rfl

/-! ### Part 1: Parent Proposition 6.1 -/

private lemma prop61 :
    ∀ (k n : ℕ) (c : Fin (k + 1) → ℕ),
      Antitone c → (∑ i : Fin k, c i.castSucc) ≤ n →
      Nat.card {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} =
        if n ≤ (∑ i, c i) then (k + ((∑ i, c i) - n)).choose k else 0 := by
  intro k n c hc hn
  classical
  split_ifs with h
  swap
  · have : IsEmpty {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} :=
      ⟨fun a => h (a.2.2 ▸ Finset.sum_le_sum fun i _ => a.2.1 i)⟩
    exact Nat.card_of_isEmpty
  let free := (∑ i, c i) - n
  have hfree (i : Fin (k + 1)) : free ≤ c i := by
    simp [free, Fin.sum_univ_castSucc]
    have := hc (Fin.le_last i)
    omega
  have hsum (a : Fin (k + 1) → ℕ) (ha : ∀ i, a i ≤ c i) :
      (∑ i, (c i - a i)) + (∑ i, a i) = ∑ i, c i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (ha i))
  have hle (a : {a : Fin (k + 1) → ℕ // ∑ i, a i = free}) (i : Fin (k + 1)) : a.val i ≤ c i :=
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j))
      (Finset.mem_univ i)).trans_eq a.prop).trans (hfree i)
  let e : {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} ≃
      {a : Fin (k + 1) → ℕ // ∑ i, a i = free} :=
    { toFun := fun a => ⟨fun i => c i - a.val i, by
        have he := hsum a.val a.prop.1
        rw [a.prop.2] at he
        dsimp [free]
        omega⟩
      invFun := fun a => by
        refine ⟨fun i => c i - a.val i, ⟨fun i => Nat.sub_le _ _, ?_⟩⟩
        have he := hsum a.val (hle a)
        rw [a.prop] at he
        dsimp [free] at he
        change (∑ i, (c i - a.val i)) = n
        omega
      left_inv := fun a => by
        apply Subtype.ext
        funext i
        exact Nat.sub_sub_self (a.prop.1 i)
      right_inv := fun a => by
        apply Subtype.ext
        funext i
        exact Nat.sub_sub_self (hle a i) }
  let e' : {a : Fin (k + 1) → ℕ // ∑ i, a i = free} ≃
      (Finset.univ : Finset (Fin (k + 1))).finsuppAntidiag free :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show k + 1 + free - 1 = k + free by omega]
  exact Nat.choose_symm_add.symm

/-! ### Part 2: Rising binomial polynomials and minimal Ehrhart polynomial -/

private lemma card_nat_fun_sum_eq {α : Type} [Fintype α] [DecidableEq α]
    (hpos : 1 ≤ Fintype.card α) (s : ℕ) :
    Nat.card {f : α → ℕ // ∑ i : α, f i = s} = (s + Fintype.card α - 1).choose (Fintype.card α - 1) := by
  let e : {f : α → ℕ // ∑ i : α, f i = s} ≃
      (Finset.univ : Finset α).finsuppAntidiag s :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  have h1 : s + Fintype.card α - 1 = Fintype.card α + s - 1 := by omega
  have h2 : s + (Fintype.card α - 1) = s + Fintype.card α - 1 := by omega
  rw [← h1, ← h2]
  exact Nat.choose_symm_add

private lemma succ_mul_choose :
    ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.succ_eq_add_one, add_mul]
    have h1 := succ_mul_choose n (k + 1)
    have h2 := succ_mul_choose n k
    have h3 : (n + 1) * (n + 1).choose (k + 1) =
        (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) := by
      rw [Nat.choose_succ_succ n k, mul_add]
    linarith

private lemma risingBinomPoly_eval_nat (m t : ℕ) :
    (risingBinomPoly m).eval (t : ℚ) = ((t + m).choose m : ℚ) := by
  induction m with
  | zero =>
    simp [risingBinomPoly]
  | succ m ih =>
    unfold risingBinomPoly at ih ⊢
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod] at ih ⊢
    rw [Finset.prod_range_succ]
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, mul_inv_rev, mul_comm ((m.factorial : ℚ)⁻¹),
      mul_assoc ((m + 1 : ℕ) : ℚ)⁻¹, ← mul_assoc ((m.factorial : ℚ)⁻¹), ih]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hch : (t + m + 1) * (t + m).choose m = (t + m + 1).choose (m + 1) * (m + 1) :=
      succ_mul_choose (t + m) m
    have hchQ : (((t + m + 1 : ℕ) : ℚ) * ((t + m).choose m : ℚ)) =
        (((t + m + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) := by
      exact_mod_cast hch
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have heq : ((t : ℚ) + ((m + 1 : ℕ) : ℚ)) = ((t + m + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [show t + (m + 1) = t + m + 1 by omega, heq]
    field_simp [hm1]
    linarith

private lemma risingBinomPoly_eval_sub_one (m t : ℕ) (hm : 1 ≤ m) :
    (risingBinomPoly m).eval ((t : ℚ) - 1) =
      if t = 0 then 0 else ((t - 1 + m).choose m : ℚ) := by
  cases t with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, ↓reduceIte]
    unfold risingBinomPoly
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hprod : ∏ r ∈ Finset.range m,
        (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)).eval (-1 : ℚ) = 0 := by
      apply Finset.prod_eq_zero h0
      simp
    rw [hprod, mul_zero]
  | succ s =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hcast : ((s + 1 : ℕ) : ℚ) - 1 = (s : ℚ) := by push_cast; ring
    rw [hcast]
    exact risingBinomPoly_eval_nat m s

private lemma risingBinomPoly_coeff_spec (m : ℕ) :
    ∀ d : ℕ, (d ≤ m → 0 < (risingBinomPoly m).coeff d) ∧
      (m < d → (risingBinomPoly m).coeff d = 0) := by
  induction m with
  | zero =>
    intro d
    constructor
    · intro hd
      have : d = 0 := by omega
      subst this
      simp [risingBinomPoly]
    · intro hd
      have : d ≠ 0 := by omega
      simp [risingBinomPoly, Polynomial.coeff_one, this]
  | succ m ih =>
    intro d
    have hstep : risingBinomPoly (m + 1) =
        (((m + 1 : ℕ) : ℚ)⁻¹) •
          (risingBinomPoly m * (Polynomial.X + Polynomial.C ((m + 1 : ℕ) : ℚ))) := by
      unfold risingBinomPoly
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm,
        smul_mul_assoc, mul_smul]
    rw [hstep, Polynomial.coeff_smul, smul_eq_mul]
    have hcpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ)⁻¹ := by positivity
    have hm1pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have hmul_coeff :
        (risingBinomPoly m * (Polynomial.X + Polynomial.C ((m + 1 : ℕ) : ℚ))).coeff d =
          (if d = 0 then 0 else (risingBinomPoly m).coeff (d - 1)) +
          (risingBinomPoly m).coeff d * ((m + 1 : ℕ) : ℚ) := by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      congr 1
      cases d with
      | zero => simp
      | succ d' => simp [Polynomial.coeff_mul_X]
    rw [hmul_coeff]
    constructor
    · intro hd
      apply mul_pos hcpos
      cases d with
      | zero =>
        simp only [↓reduceIte, zero_add]
        exact mul_pos ((ih 0).1 (Nat.zero_le m)) hm1pos
      | succ d' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : 0 < (risingBinomPoly m).coeff d' := (ih d').1 (by omega)
        have h2 : 0 ≤ (risingBinomPoly m).coeff (d' + 1) * ((m + 1 : ℕ) : ℚ) := by
          by_cases hle : d' + 1 ≤ m
          · exact le_of_lt (mul_pos ((ih (d' + 1)).1 hle) hm1pos)
          · rw [(ih (d' + 1)).2 (by omega), zero_mul]
        linarith
    · intro hd
      cases d with
      | zero => omega
      | succ d' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [(ih d').2 (by omega), (ih (d' + 1)).2 (by omega), zero_mul, add_zero, mul_zero]

private lemma risingBinomPoly_coeff_nonneg (m d : ℕ) : 0 ≤ (risingBinomPoly m).coeff d := by
  by_cases h : d ≤ m
  · exact le_of_lt ((risingBinomPoly_coeff_spec m d).1 h)
  · rw [(risingBinomPoly_coeff_spec m d).2 (by omega)]

private lemma minimalEhrhartPoly_coeff_pos (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (d : ℕ) (hd : d ≤ n - 1) : 0 < (minimalEhrhartPoly k n).coeff d := by
  unfold minimalEhrhartPoly
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hden : 0 < (((n - 1).choose (k - 1) : ℚ)⁻¹) := by
    have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
    positivity
  apply mul_pos hden
  set Q : Polynomial ℚ := ∑ j ∈ Finset.range k,
    (((n - k - 1 + j).choose j : ℕ) : ℚ) • risingBinomPoly j
  have hQ_nonneg : ∀ e : ℕ, 0 ≤ Q.coeff e := by
    intro e
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (risingBinomPoly_coeff_nonneg j e)
  have hQ_pos : ∀ e : ℕ, e ≤ k - 1 → 0 < Q.coeff e := by
    intro e he
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
    have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hterm : 0 < (((n - k - 1 + (k - 1)).choose (k - 1) : ℕ) : ℚ) *
        (risingBinomPoly (k - 1)).coeff e := by
      apply mul_pos
      · have : 0 < (n - k - 1 + (k - 1)).choose (k - 1) := Nat.choose_pos (by omega)
        positivity
      · exact (risingBinomPoly_coeff_spec (k - 1) e).1 he
    calc
      0 < (((n - k - 1 + (k - 1)).choose (k - 1) : ℕ) : ℚ) *
          (risingBinomPoly (k - 1)).coeff e := hterm
      _ ≤ ∑ j ∈ Finset.range k, (((n - k - 1 + j).choose j : ℕ) : ℚ) *
          (risingBinomPoly j).coeff e := by
        exact Finset.single_le_sum (fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (risingBinomPoly_coeff_nonneg j e)) hmem
  rw [Polynomial.coeff_mul]
  let a : ℕ := min d (n - k)
  let e : ℕ := d - a
  have hae : (a, e) ∈ Finset.HasAntidiagonal.antidiagonal d :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp [a, e]; omega)
  have ha_le : a ≤ n - k := min_le_right d (n - k)
  have he_le : e ≤ k - 1 := by dsimp [a, e]; omega
  have hterm : 0 < (risingBinomPoly (n - k)).coeff a * Q.coeff e :=
    mul_pos ((risingBinomPoly_coeff_spec (n - k) a).1 ha_le) (hQ_pos e he_le)
  calc
    0 < (risingBinomPoly (n - k)).coeff a * Q.coeff e := hterm
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        (risingBinomPoly (n - k)).coeff x.1 * Q.coeff x.2 := by
      exact Finset.single_le_sum (fun x _ =>
        mul_nonneg (risingBinomPoly_coeff_nonneg (n - k) x.1) (hQ_nonneg x.2)) hae

private lemma hockey_stick_nat (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.range k, (m - 1 + j).choose j = (m + k - 1).choose (k - 1)
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [Finset.sum_range_succ, hockey_stick_nat m hm (k + 1) (by omega)]
    have h1 : m + (k + 2) - 1 = (m + k) + 1 := by omega
    have h2 : m + (k + 1) - 1 = m + k := by omega
    have h3 : m - 1 + (k + 1) = m + k := by omega
    rw [h1, h2, h3, show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]
    exact (Nat.choose_succ_succ (m + k) k).symm

private lemma minimalEhrhart_sum_identity (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ t : ℕ,
      (((t + m).choose m : ℚ) *
        ∑ j ∈ Finset.range k, (((m - 1 + j).choose j : ℕ) : ℚ) * (((t + j).choose j : ℕ) : ℚ)) =
      (((m + k - 1).choose (k - 1) : ℕ) : ℚ) *
        ∑ s ∈ Finset.range (t + 1),
          ((((s + k - 1).choose (k - 1) : ℕ) : ℚ) * (((s + m - 1).choose (m - 1) : ℕ) : ℚ)) := by
  intro t
  induction t with
  | zero =>
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Finset.range_one,
      Finset.sum_singleton, mul_one]
    have hhs := hockey_stick_nat m hm k hk
    have hhsQ : (∑ j ∈ Finset.range k, (((m - 1 + j).choose j : ℕ) : ℚ)) =
        (((m + k - 1).choose (k - 1) : ℕ) : ℚ) := by
      exact_mod_cast hhs
    rw [hhsQ]
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    set A : ℕ → ℚ := fun j =>
      (((m + j).choose j : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ)
    have hstep_j : ∀ j : ℕ,
        (((m - 1 + j).choose j : ℕ) : ℚ) *
          ((((t + 1 + m : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ)) -
            (((t + 1 : ℕ) : ℚ) * (((t + j).choose j : ℕ) : ℚ))) =
        (m : ℚ) * (A j - if j = 0 then 0 else A (j - 1)) := by
      intro j
      cases j with
      | zero =>
        simp only [A, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
          ↓reduceIte, sub_zero]
        push_cast
        ring
      | succ j =>
        simp only [A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : (m + j + 1) * (m + j).choose (j + 1) = (m + j + 1).choose (j + 1) * m := by
          have hsym1 : (m + j).choose (j + 1) = (m + j).choose (m - 1) := by
            rw [← Nat.choose_symm (by omega : j + 1 ≤ m + j)]
            congr 1; omega
          have hsym2 : (m + j + 1).choose (j + 1) = (m + j + 1).choose m := by
            rw [← Nat.choose_symm (by omega : j + 1 ≤ m + j + 1)]
            congr 1; omega
          rw [hsym1, hsym2]
          have hc := succ_mul_choose (m + j) (m - 1)
          rw [show m - 1 + 1 = m by omega] at hc
          exact hc
        have h2 : (j + 1) * (m + j).choose (j + 1) = (m + j).choose j * m := by
          have hc := Nat.choose_succ_right_eq (m + j) j
          have : m + j - j = m := by omega
          rw [this] at hc
          linarith
        have h3 : (t + 1 + j + 1) * (t + 1 + j).choose j =
            (t + 1 + j + 1).choose (j + 1) * (j + 1) :=
          succ_mul_choose (t + 1 + j) j
        have h4 : (t + 1 + j + 1).choose (j + 1) =
            (t + 1 + j).choose j + (t + 1 + j).choose (j + 1) :=
          Nat.choose_succ_succ (t + 1 + j) j
        have h1Q : (((m + j + 1 : ℕ) : ℚ) * (((m + j).choose (j + 1) : ℕ) : ℚ)) =
            (((m + j + 1).choose (j + 1) : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h1
        have h2Q : (((j + 1 : ℕ) : ℚ) * (((m + j).choose (j + 1) : ℕ) : ℚ)) =
            (((m + j).choose j : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h2
        have h3Q : (((t + 1 + j + 1 : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ)) =
            (((t + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast h3
        have h4Q : (((t + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) =
            (((t + 1 + j).choose j : ℕ) : ℚ) + (((t + 1 + j).choose (j + 1) : ℕ) : ℚ) := by
          exact_mod_cast h4
        rw [show m - 1 + (j + 1) = m + j by omega,
          show t + 1 + (j + 1) = t + 1 + j + 1 by omega,
          show t + (j + 1) = t + 1 + j by omega,
          show m + (j + 1) = m + j + 1 by omega]
        push_cast at h1Q h2Q h3Q ⊢
        linear_combination
          (((t + 1 + j + 1).choose (j + 1) : ℕ) : ℚ) * h1Q -
          (((t + 1 + j).choose j : ℕ) : ℚ) * h2Q +
          (((m + j).choose (j + 1) : ℕ) : ℚ) * h3Q +
          (((m + j).choose (j + 1) : ℕ) : ℚ) * ((t : ℚ) + 1) * h4Q
    have htel : ∀ r : ℕ, 1 ≤ r →
        ∑ j ∈ Finset.range r, (A j - if j = 0 then 0 else A (j - 1)) = A (r - 1) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r' ihr =>
        cases r' with
        | zero => simp
        | succ r'' =>
          rw [Finset.sum_range_succ, ihr (by omega)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
    have hm_ne : (m : ℚ) ≠ 0 := by positivity
    have hcm1 : (m : ℚ) * (((t + 1 + m).choose m : ℕ) : ℚ) =
        (((t + 1 + m : ℕ) : ℚ) * (((t + m).choose (m - 1) : ℕ) : ℚ)) := by
      have hc := succ_mul_choose (t + m) (m - 1)
      rw [show m - 1 + 1 = m by omega, show t + m + 1 = t + 1 + m by omega] at hc
      have hcQ : (((t + 1 + m : ℕ) : ℚ) * (((t + m).choose (m - 1) : ℕ) : ℚ)) =
          (((t + 1 + m).choose m : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast hc
      linarith
    have hcm2 : (m : ℚ) * (((t + m).choose m : ℕ) : ℚ) =
        (((t + 1 : ℕ) : ℚ) * (((t + m).choose (m - 1) : ℕ) : ℚ)) := by
      have hc := Nat.choose_succ_right_eq (t + m) (m - 1)
      rw [show m - 1 + 1 = m by omega, show t + m - (m - 1) = t + 1 by omega] at hc
      have hcQ : (((t + m).choose m : ℕ) : ℚ) * (m : ℚ) =
          (((t + m).choose (m - 1) : ℕ) : ℚ) * ((t + 1 : ℕ) : ℚ) := by exact_mod_cast hc
      linarith
    have hdiff :
        (m : ℚ) *
          ((((t + 1 + m).choose m : ℕ) : ℚ) *
            ∑ j ∈ Finset.range k,
              (((m - 1 + j).choose j : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ) -
           (((t + m).choose m : ℕ) : ℚ) *
            ∑ j ∈ Finset.range k,
              (((m - 1 + j).choose j : ℕ) : ℚ) * (((t + j).choose j : ℕ) : ℚ)) =
        (m : ℚ) *
          ((((m + k - 1).choose (k - 1) : ℕ) : ℚ) *
            ((((t + 1 + k - 1).choose (k - 1) : ℕ) : ℚ) *
             (((t + 1 + m - 1).choose (m - 1) : ℕ) : ℚ))) := by
      calc
        (m : ℚ) *
          ((((t + 1 + m).choose m : ℕ) : ℚ) *
            ∑ j ∈ Finset.range k,
              (((m - 1 + j).choose j : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ) -
           (((t + m).choose m : ℕ) : ℚ) *
            ∑ j ∈ Finset.range k,
              (((m - 1 + j).choose j : ℕ) : ℚ) * (((t + j).choose j : ℕ) : ℚ))
            = (((t + m).choose (m - 1) : ℕ) : ℚ) *
                ∑ j ∈ Finset.range k,
                  (((m - 1 + j).choose j : ℕ) : ℚ) *
                    ((((t + 1 + m : ℕ) : ℚ) * (((t + 1 + j).choose j : ℕ) : ℚ)) -
                      (((t + 1 : ℕ) : ℚ) * (((t + j).choose j : ℕ) : ℚ))) := by
              rw [mul_sub, ← mul_assoc, hcm1, ← mul_assoc, hcm2]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (((t + m).choose (m - 1) : ℕ) : ℚ) *
              ∑ j ∈ Finset.range k, (m : ℚ) * (A j - if j = 0 then 0 else A (j - 1)) := by
              congr 1
              exact Finset.sum_congr rfl fun j _ => hstep_j j
        _ = (m : ℚ) * ((((t + m).choose (m - 1) : ℕ) : ℚ) * A (k - 1)) := by
              rw [← Finset.mul_sum, htel k hk]
              ring
        _ = (m : ℚ) *
              ((((m + k - 1).choose (k - 1) : ℕ) : ℚ) *
                ((((t + 1 + k - 1).choose (k - 1) : ℕ) : ℚ) *
                 (((t + 1 + m - 1).choose (m - 1) : ℕ) : ℚ))) := by
              dsimp only [A]
              rw [show m + (k - 1) = m + k - 1 by omega,
                show t + 1 + (k - 1) = t + 1 + k - 1 by omega,
                show t + 1 + m - 1 = t + m by omega]
              ring
    have hdiff' := mul_left_cancel₀ hm_ne hdiff
    linarith

private lemma minimalEhrhartPoly_eval_nat (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    (minimalEhrhartPoly k n).eval (t : ℚ) =
      ∑ s ∈ Finset.range (t + 1),
        ((((s + k - 1).choose (k - 1) : ℕ) : ℚ) *
          (((s + (n - k) - 1).choose (n - k - 1) : ℕ) : ℚ)) := by
  unfold minimalEhrhartPoly
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul, risingBinomPoly_eval_nat]
  have hid := minimalEhrhart_sum_identity k (n - k) hk (by omega) t
  rw [show n - k + k - 1 = n - 1 by omega] at hid
  rw [hid]
  have hden : (((n - 1).choose (k - 1) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
    positivity
  rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]

/-! ### Part 3: Minimal matroid `T_{k,n}` properties -/

private lemma minimal_matroid_thm (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    IsMatroidBases (minimalMatroidBases k n) ∧
    IsConnectedMatroid (minimalMatroidBases k n) ∧
    matroidRank (minimalMatroidBases k n) Finset.univ = k ∧
    (∀ t : ℕ, (ehrhartCount (minimalMatroidBases k n) t : ℚ) =
      (minimalEhrhartPoly k n).eval (t : ℚ)) ∧
    (∀ d : ℕ, d ≤ n - 1 → 0 < (minimalEhrhartPoly k n).coeff d) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  let B : Finset (Finset (Fin n)) := minimalMatroidBases k n
  have hB_mem : ∀ b : Finset (Fin n), b ∈ B ↔ b.card = k ∧ (b \ A).card ≤ 1 := by
    intro b
    simp [B, minimalMatroidBases, A]
  have hA_card : A.card = k := by
    have e : A ≃ Fin k :=
      { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun x => Subtype.ext (Fin.ext rfl)
        right_inv := fun y => Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hAc_card : Aᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  have hA_in_B : A ∈ B := (hB_mem A).mpr ⟨hA_card, by simp⟩
  have hswap_in_B : ∀ a ∈ A, ∀ z ∉ A, insert z (A.erase a) ∈ B := by
    intro a ha z hz
    have hza : z ∉ A.erase a := fun h => hz (Finset.mem_of_mem_erase h)
    rw [hB_mem]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hza, Finset.card_erase_of_mem ha, hA_card]
      omega
    · have hs : insert z (A.erase a) \ A = {z} := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, huA⟩, hu⟩
          · rfl
          · exact absurd huA hu
        · rintro rfl
          exact ⟨Or.inl rfl, hz⟩
      rw [hs, Finset.card_singleton]
  have hMat : IsMatroidBases B := by
    refine ⟨⟨A, hA_in_B⟩, ?_⟩
    intro b₁ hb₁ b₂ hb₂ x hx
    obtain ⟨hb₁c, hb₁A⟩ := (hB_mem b₁).mp hb₁
    obtain ⟨hb₂c, hb₂A⟩ := (hB_mem b₂).mp hb₂
    obtain ⟨hxb₁, hxb₂⟩ := Finset.mem_sdiff.mp hx
    have hne : (b₂ \ b₁).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have heq : b₂ = b₁ := Finset.eq_of_subset_of_card_le hempty (by omega)
      exact hxb₂ (heq ▸ hxb₁)
    by_cases hxA : x ∈ A
    · by_cases hb₁0 : (b₁ \ A).card = 0
      · obtain ⟨y, hy⟩ := hne
        obtain ⟨hyb₂, hyb₁⟩ := Finset.mem_sdiff.mp hy
        refine ⟨y, hy, (hB_mem _).mpr ⟨?_, ?_⟩⟩
        · rw [Finset.card_insert_of_notMem (fun h => hyb₁ (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hxb₁, hb₁c]
          omega
        · have hb₁sub : b₁ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hb₁0)
          have hsub : insert y (b₁.erase x) \ A ⊆ {y} := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hu
            rcases hu.1 with rfl | ⟨_, hub₁⟩
            · exact Finset.mem_singleton_self _
            · exact absurd (hb₁sub hub₁) hu.2
          exact (Finset.card_le_card hsub).trans (by simp)
      · have hb₁1 : (b₁ \ A).card = 1 := by omega
        have hb₁inter : (b₁ ∩ A).card = k - 1 := by
          have := Finset.card_sdiff_add_card_inter b₁ A
          omega
        have hAsub_ne : (A \ b₁).Nonempty := by
          have hlt : (b₁ ∩ A).card < A.card := by omega
          by_contra he
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
          have : b₁ ∩ A = A := Finset.inter_eq_right.mpr he
          rw [this] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨a, ha⟩ := hAsub_ne
        obtain ⟨haA, hab₁⟩ := Finset.mem_sdiff.mp ha
        have hax : a ≠ x := fun h => hab₁ (h ▸ hxb₁)
        have hb₂inter_ge : k - 1 ≤ (b₂ ∩ A).card := by
          have := Finset.card_sdiff_add_card_inter b₂ A
          omega
        have hb₂sub : b₂ ∩ A ⊆ A.erase x := by
          intro u hu
          rw [Finset.mem_inter] at hu
          exact Finset.mem_erase.mpr ⟨fun h => hxb₂ (h ▸ hu.1), hu.2⟩
        have hb₂eq : b₂ ∩ A = A.erase x :=
          Finset.eq_of_subset_of_card_le hb₂sub (by
            rw [Finset.card_erase_of_mem hxA, hA_card]; omega)
        have hab₂ : a ∈ b₂ := by
          have : a ∈ A.erase x := Finset.mem_erase.mpr ⟨hax, haA⟩
          rw [← hb₂eq, Finset.mem_inter] at this
          exact this.1
        refine ⟨a, Finset.mem_sdiff.mpr ⟨hab₂, hab₁⟩, (hB_mem _).mpr ⟨?_, ?_⟩⟩
        · rw [Finset.card_insert_of_notMem (fun h => hab₁ (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hxb₁, hb₁c]
          omega
        · have hsub : insert a (b₁.erase x) \ A ⊆ b₁ \ A := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hu ⊢
            rcases hu.1 with rfl | ⟨_, hub₁⟩
            · exact absurd haA hu.2
            · exact ⟨hub₁, hu.2⟩
          exact (Finset.card_le_card hsub).trans hb₁A
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨hyb₂, hyb₁⟩ := Finset.mem_sdiff.mp hy
      have hb₁_sdiff : b₁ \ A = {x} := by
        have hxmem : x ∈ b₁ \ A := Finset.mem_sdiff.mpr ⟨hxb₁, hxA⟩
        have h1 : (b₁ \ A).card = 1 := by
          have := Finset.card_pos.mpr ⟨x, hxmem⟩
          omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        rw [hw] at hxmem ⊢
        rw [Finset.mem_singleton.mp hxmem]
      refine ⟨y, hy, (hB_mem _).mpr ⟨?_, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem (fun h => hyb₁ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hxb₁, hb₁c]
        omega
      · have hsub : insert y (b₁.erase x) \ A ⊆ {y} := by
          intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hu
          rcases hu.1 with rfl | ⟨hux, hub₁⟩
          · exact Finset.mem_singleton_self _
          · have : u ∈ b₁ \ A := Finset.mem_sdiff.mpr ⟨hub₁, hu.2⟩
            rw [hb₁_sdiff, Finset.mem_singleton] at this
            exact absurd this hux
        exact (Finset.card_le_card hsub).trans (by simp)
  have hConn : IsConnectedMatroid B := by
    have hcirc_z : ∀ z ∉ A, IsCircuit B (insert z A) := by
      intro z hz
      constructor
      · rintro ⟨b, hb, hsub⟩
        have hcard : (insert z A).card ≤ b.card := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz, hA_card, ((hB_mem b).mp hb).1] at hcard
        omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huA
        · refine ⟨A, hA_in_B, ?_⟩
          rw [Finset.erase_insert hz]
        · refine ⟨insert z (A.erase u), hswap_in_B u huA z hz, ?_⟩
          intro w hw
          simp only [Finset.mem_erase, Finset.mem_insert] at hw ⊢
          rcases hw.2 with rfl | hwA
          · exact Or.inl rfl
          · exact Or.inr ⟨hw.1, hwA⟩
    have hcirc_pair : ∀ z₁ ∉ A, ∀ z₂ ∉ A, z₁ ≠ z₂ → IsCircuit B {z₁, z₂} := by
      intro z₁ hz₁ z₂ hz₂ hne
      have ha0 : (⟨0, by omega⟩ : Fin n) ∈ A := by
        simp [A]; omega
      constructor
      · rintro ⟨b, hb, hsub⟩
        have hsub' : {z₁, z₂} ⊆ b \ A := by
          intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨hsub hu, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | h
          · exact hz₁
          · rw [Finset.mem_singleton.mp h]; exact hz₂
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_pair hne] at hc
        have := ((hB_mem b).mp hb).2
        omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · refine ⟨insert z₂ (A.erase ⟨0, by omega⟩), hswap_in_B _ ha0 z₂ hz₂, ?_⟩
          intro w hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw.2 with rfl | rfl
          · exact absurd rfl hw.1
          · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp h]
          refine ⟨insert z₁ (A.erase ⟨0, by omega⟩), hswap_in_B _ ha0 z₁ hz₁, ?_⟩
          intro w hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw.2 with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact absurd rfl hw.1
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · have hz : (⟨k, hkn⟩ : Fin n) ∉ A := by simp [A]
      exact ⟨insert ⟨k, hkn⟩ A, hcirc_z _ hz,
        Finset.mem_insert_of_mem hi, Finset.mem_insert_of_mem hj⟩
    · exact ⟨insert j A, hcirc_z j hj, Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
    · exact ⟨insert i A, hcirc_z i hi, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hj⟩
    · exact ⟨{i, j}, hcirc_pair i hi j hj hij, by simp, by simp⟩
  have hRank_univ : matroidRank B Finset.univ = k := by
    apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      rw [Finset.univ_inter]
      exact le_of_eq ((hB_mem b).mp hb).1
    · calc
        k = (Finset.univ ∩ A).card := by rw [Finset.univ_inter, hA_card]
        _ ≤ matroidRank B Finset.univ := Finset.le_sup (f := fun b => (Finset.univ ∩ b).card) hA_in_B
  have hRank_single : ∀ i : Fin n, matroidRank B {i} ≤ 1 := by
    intro i
    apply Finset.sup_le
    intro b _
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have hRank_Ac : matroidRank B Aᶜ ≤ 1 := by
    apply Finset.sup_le
    intro b hb
    have heq : Aᶜ ∩ b = b \ A := by
      ext u; simp [and_comm]
    rw [heq]
    exact ((hB_mem b).mp hb).2
  have hEhrhart : ∀ t : ℕ, (ehrhartCount B t : ℚ) = (minimalEhrhartPoly k n).eval (t : ℚ) := by
    intro t
    rw [minimalEhrhartPoly_eval_nat k n hk hkn t]
    have hcount : ehrhartCount B t =
        ∑ s ∈ Finset.range (t + 1),
          (s + k - 1).choose (k - 1) * (s + (n - k) - 1).choose (n - k - 1) := by
      let P := {x : Fin n → ℕ //
        (∑ i : Fin n, x i = k * t) ∧ (∀ i : Fin n, x i ≤ t) ∧ (∑ i ∈ Aᶜ, x i ≤ t)}
      let e1 : {x : Fin n → ℕ //
          (∑ i : Fin n, x i = matroidRank B Finset.univ * t) ∧
          (∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ matroidRank B S * t)} ≃ P :=
        Equiv.subtypeEquivRight fun x => by
          rw [hRank_univ]
          constructor
          · rintro ⟨hsum, hS⟩
            refine ⟨hsum, ?_, ?_⟩
            · intro i
              have hi := hS {i}
              simp only [Finset.sum_singleton] at hi
              exact hi.trans ((Nat.mul_le_mul_right t (hRank_single i)).trans_eq (one_mul t))
            · exact (hS Aᶜ).trans ((Nat.mul_le_mul_right t hRank_Ac).trans_eq (one_mul t))
          · rintro ⟨hsum, hle, hAc⟩
            refine ⟨hsum, ?_⟩
            intro S
            by_cases hSA : S ⊆ A
            · have hr : S.card ≤ matroidRank B S := by
                calc
                  S.card = (S ∩ A).card := by rw [Finset.inter_eq_left.mpr hSA]
                  _ ≤ matroidRank B S := Finset.le_sup (f := fun b => (S ∩ b).card) hA_in_B
              calc
                ∑ i ∈ S, x i ≤ ∑ _i ∈ S, t := Finset.sum_le_sum fun i _ => hle i
                _ = S.card * t := by simp
                _ ≤ matroidRank B S * t := Nat.mul_le_mul_right t hr
            · obtain ⟨z, hzS, hzA⟩ := Finset.not_subset.mp hSA
              by_cases hfull : (S ∩ A).card = k
              · have hr : k ≤ matroidRank B S := by
                  calc
                    k = (S ∩ A).card := hfull.symm
                    _ ≤ matroidRank B S := Finset.le_sup (f := fun b => (S ∩ b).card) hA_in_B
                calc
                  ∑ i ∈ S, x i ≤ ∑ i : Fin n, x i :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
                  _ = k * t := hsum
                  _ ≤ matroidRank B S * t := Nat.mul_le_mul_right t hr
              · have hlt : (S ∩ A).card < A.card := by
                  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := A))
                  omega
                have hne : (A \ (S ∩ A)).Nonempty := by
                  by_contra he
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
                  have := Finset.card_le_card he
                  omega
                obtain ⟨a, ha⟩ := hne
                obtain ⟨haA, haSA⟩ := Finset.mem_sdiff.mp ha
                let b := insert z (A.erase a)
                have hb : b ∈ B := hswap_in_B a haA z hzA
                have hsub_b : insert z (S ∩ A) ⊆ S ∩ b := by
                  intro u hu
                  simp only [Finset.mem_insert, Finset.mem_inter, b, Finset.mem_erase] at hu ⊢
                  rcases hu with rfl | ⟨huS, huA⟩
                  · exact ⟨hzS, Or.inl rfl⟩
                  · exact ⟨huS, Or.inr ⟨fun h => haSA (h ▸ Finset.mem_inter.mpr ⟨huS, huA⟩), huA⟩⟩
                have hr : (S ∩ A).card + 1 ≤ matroidRank B S := by
                  have hzSA : z ∉ S ∩ A := fun h => hzA (Finset.mem_inter.mp h).2
                  calc
                    (S ∩ A).card + 1 = (insert z (S ∩ A)).card :=
                      (Finset.card_insert_of_notMem hzSA).symm
                    _ ≤ (S ∩ b).card := Finset.card_le_card hsub_b
                    _ ≤ matroidRank B S := Finset.le_sup (f := fun b' => (S ∩ b').card) hb
                have hsplit : ∑ i ∈ S, x i = (∑ i ∈ S ∩ A, x i) + (∑ i ∈ S \ A, x i) := by
                  have hd : Disjoint (S ∩ A) (S \ A) := by
                    rw [Finset.disjoint_left]
                    intro u hu1 hu2
                    exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).2
                  rw [← Finset.sum_union hd]
                  congr 1
                  ext u
                  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                  tauto
                have h1 : ∑ i ∈ S ∩ A, x i ≤ (S ∩ A).card * t := by
                  calc
                    ∑ i ∈ S ∩ A, x i ≤ ∑ _i ∈ S ∩ A, t := Finset.sum_le_sum fun i _ => hle i
                    _ = (S ∩ A).card * t := by simp
                have h2 : ∑ i ∈ S \ A, x i ≤ t := by
                  have hsubAc : S \ A ⊆ Aᶜ := by
                    intro u hu; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hu).2
                  exact (Finset.sum_le_sum_of_subset hsubAc).trans hAc
                calc
                  ∑ i ∈ S, x i = (∑ i ∈ S ∩ A, x i) + (∑ i ∈ S \ A, x i) := hsplit
                  _ ≤ (S ∩ A).card * t + t := Nat.add_le_add h1 h2
                  _ = ((S ∩ A).card + 1) * t := by ring
                  _ ≤ matroidRank B S * t := Nat.mul_le_mul_right t hr
      let Ac : Finset (Fin n) := Aᶜ
      let Q := Σ s : Fin (t + 1),
        {y : A → ℕ // ∑ i : A, y i = s.val} × {z : Ac → ℕ // ∑ i : Ac, z i = s.val}
      let e2 : P ≃ Q :=
        { toFun := fun x =>
            ⟨⟨∑ i ∈ Aᶜ, x.1 i, Nat.lt_succ_of_le x.2.2.2⟩,
              ⟨fun i => t - x.1 i.1, by
                have hsplit : (∑ i ∈ A, x.1 i) + (∑ i ∈ Aᶜ, x.1 i) = ∑ i : Fin n, x.1 i :=
                  Finset.sum_add_sum_compl A x.1
                have hsub : (∑ i : A, (t - x.1 i.1)) + (∑ i ∈ A, x.1 i) = k * t := by
                  rw [Finset.sum_coe_sort A (fun i => t - x.1 i), ← Finset.sum_add_distrib]
                  have heq : ∑ i ∈ A, (t - x.1 i + x.1 i) = ∑ _i ∈ A, t :=
                    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (x.2.2.1 i)
                  rw [heq, Finset.sum_const, smul_eq_mul, hA_card]
                have htot := x.2.1
                change (∑ i : A, (t - x.1 i.1)) = ∑ i ∈ Aᶜ, x.1 i
                omega⟩,
              ⟨fun i => x.1 i.1, by rw [Finset.sum_coe_sort Ac x.1]⟩⟩
          invFun := fun q =>
            ⟨fun i => if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩ else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩,
              by
                have hy_le : ∀ i : A, q.2.1.1 i ≤ t := by
                  intro i
                  have h1 : q.2.1.1 i ≤ ∑ j : A, q.2.1.1 j :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  have h2 := q.2.1.2
                  have h3 := q.1.2
                  omega
                have hz_le : ∀ i : Ac, q.2.2.1 i ≤ t := by
                  intro i
                  have h1 : q.2.2.1 i ≤ ∑ j : Ac, q.2.2.1 j :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  have h2 := q.2.2.2
                  have h3 := q.1.2
                  omega
                have hsumA : ∑ i ∈ A, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                    else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = k * t - q.1.val := by
                  have h1 : ∑ i ∈ A, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                      else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : A, (t - q.2.1.1 i) := by
                    rw [← Finset.sum_coe_sort A]
                    apply Finset.sum_congr rfl
                    intro i _
                    simp [i.2]
                  rw [h1]
                  have h2 : (∑ i : A, (t - q.2.1.1 i)) + (∑ i : A, q.2.1.1 i) = k * t := by
                    rw [← Finset.sum_add_distrib]
                    have heq : ∑ i : A, (t - q.2.1.1 i + q.2.1.1 i) = ∑ _i : A, t :=
                      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hy_le i)
                    rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hA_card,
                      smul_eq_mul]
                  rw [q.2.1.2] at h2
                  omega
                have hsumAc : ∑ i ∈ Ac, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                    else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = q.1.val := by
                  have h1 : ∑ i ∈ Ac, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                      else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : Ac, q.2.2.1 i := by
                    rw [← Finset.sum_coe_sort Ac]
                    apply Finset.sum_congr rfl
                    intro i _
                    have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
                    simp [hnot]
                  rw [h1, q.2.2.2]
                refine ⟨?_, ?_, ?_⟩
                · rw [← Finset.sum_add_sum_compl A, hsumA, hsumAc]
                  have hqle : q.1.val ≤ t := Nat.lt_succ_iff.mp q.1.2
                  have hkt : t ≤ k * t := Nat.le_mul_of_pos_left t (by omega)
                  omega
                · intro i
                  by_cases hi : i ∈ A
                  · simp [hi]
                  · simp only [hi, ↓reduceDIte]
                    exact hz_le ⟨i, Finset.mem_compl.mpr hi⟩
                · rw [hsumAc]
                  exact Nat.lt_succ_iff.mp q.1.2⟩
          left_inv := fun x => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ A
            · simp only [hi, ↓reduceDIte]
              exact Nat.sub_sub_self (x.2.2.1 i)
            · simp [hi]
          right_inv := fun q => by
            have hy_le : ∀ i : A, q.2.1.1 i ≤ t := by
              intro i
              have h1 : q.2.1.1 i ≤ ∑ j : A, q.2.1.1 j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have h2 := q.2.1.2
              have h3 := q.1.2
              omega
            have hsumAc : ∑ i ∈ Ac, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = q.1.val := by
              have h1 : ∑ i ∈ Ac, (if hi : i ∈ A then t - q.2.1.1 ⟨i, hi⟩
                  else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : Ac, q.2.2.1 i := by
                rw [← Finset.sum_coe_sort Ac]
                apply Finset.sum_congr rfl
                intro i _
                have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
                simp [hnot]
              rw [h1, q.2.2.2]
            apply sigma_fin_prod_ext
            · exact hsumAc
            · funext i
              simp only [i.2, ↓reduceDIte]
              exact Nat.sub_sub_self (hy_le i)
            · funext i
              have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
              simp [hnot] }
      have hcardQ : Nat.card Q = ∑ s ∈ Finset.range (t + 1),
          (s + k - 1).choose (k - 1) * (s + (n - k) - 1).choose (n - k - 1) := by
        have : ∀ s : Fin (t + 1), Finite {y : A → ℕ // ∑ i : A, y i = s.val} := fun s =>
          Finite.of_equiv ((Finset.univ : Finset A).finsuppAntidiag s.val)
            (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
        have : ∀ s : Fin (t + 1), Finite {z : Ac → ℕ // ∑ i : Ac, z i = s.val} := fun s =>
          Finite.of_equiv ((Finset.univ : Finset Ac).finsuppAntidiag s.val)
            (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
        rw [Nat.card_sigma]
        rw [Fin.sum_univ_eq_sum_range (fun s =>
          Nat.card ({y : A → ℕ // ∑ i : A, y i = s} × {z : Ac → ℕ // ∑ i : Ac, z i = s}))]
        apply Finset.sum_congr rfl
        intro s _
        rw [Nat.card_prod,
          card_nat_fun_sum_eq (by rw [Fintype.card_coe, hA_card]; omega),
          card_nat_fun_sum_eq (by rw [Fintype.card_coe]; exact hAc_card ▸ (by omega)),
          Fintype.card_coe, Fintype.card_coe, hA_card]
        exact congrArg (fun u => (s + k - 1).choose (k - 1) * (s + u - 1).choose (u - 1)) hAc_card
      exact (Nat.card_congr (e1.trans e2)).trans hcardQ
    rw [hcount]
    push_cast
    rfl
  exact ⟨hMat, hConn, hRank_univ, hEhrhart, minimalEhrhartPoly_coeff_pos k n hk hkn⟩

/-! ### Part 4: Uniform matroid `U_{9, 20}` Ehrhart polynomial via inclusion-exclusion -/

private noncomputable def uniformEhrhart920 : Polynomial ℚ :=
  ∑ j ∈ Finset.range 9,
    ((((-1 : ℚ) ^ j) * ((20 : ℕ).choose j : ℚ) * ((19 : ℕ).factorial : ℚ)⁻¹)) •
      ∏ r ∈ Finset.range 19,
        (Polynomial.C ((9 - j : ℕ) : ℚ) * Polynomial.X +
          Polynomial.C ((((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ))

private lemma sum_powerset_neg_one_pow {α : Type} [DecidableEq α] (S : Finset α) :
    ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy h => by
        have hx' : a ∉ x := fun hax => ha (Finset.mem_powerset.mp hx hax)
        have hy' : a ∉ y := fun hay => ha (Finset.mem_powerset.mp hy hay)
        have := congrArg (fun u => Finset.erase u a) h
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this)]
      have hneg : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hax, pow_succ]
        ring
      rw [hneg, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
      exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a v))

private lemma sum_finset_eq_sum_powersetCard {n : ℕ} (f : Finset (Fin n) → ℤ) :
    ∑ J : Finset (Fin n), f J =
      ∑ j ∈ Finset.range (n + 1), ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j, f J := by
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext J
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun _ => Finset.mem_univ J, fun _ =>
      ⟨J.card, by
        have := Finset.card_le_univ J
        rw [Fintype.card_fin] at this
        omega, rfl⟩⟩
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro J h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private lemma uniform920_count_eq (t : ℕ) :
    (Nat.card {x : Fin 20 → ℕ // (∀ i : Fin 20, x i ≤ t) ∧ ∑ i : Fin 20, x i = 9 * t} : ℚ) =
      uniformEhrhart920.eval (t : ℚ) := by
  let W_fin : Finset (Fin 20 →₀ ℕ) := (Finset.univ : Finset (Fin 20)).finsuppAntidiag (9 * t)
  have hW_mem : ∀ f : Fin 20 →₀ ℕ, f ∈ W_fin ↔ ∑ i : Fin 20, f i = 9 * t := by
    intro f
    simp [W_fin, Finset.mem_finsuppAntidiag]
  let bad : (Fin 20 →₀ ℕ) → Finset (Fin 20) := fun f => Finset.univ.filter (fun i => t + 1 ≤ f i)
  have hgood_eq :
      Nat.card {x : Fin 20 → ℕ // (∀ i : Fin 20, x i ≤ t) ∧ ∑ i : Fin 20, x i = 9 * t} =
        (W_fin.filter (fun f => bad f = ∅)).card := by
    let e : {x : Fin 20 → ℕ // (∀ i : Fin 20, x i ≤ t) ∧ ∑ i : Fin 20, x i = 9 * t} ≃
        {f : Fin 20 →₀ ℕ // f ∈ W_fin.filter (fun f => bad f = ∅)} :=
      Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm fun x => by
        simp only [Finset.mem_filter, hW_mem, equivFun_symm_apply,
          Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_le, Nat.lt_succ_iff, bad]
        exact and_comm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hie : ((W_fin.filter (fun f => bad f = ∅)).card : ℤ) =
      ∑ J : Finset (Fin 20), (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) := by
    calc
      ((W_fin.filter (fun f => bad f = ∅)).card : ℤ)
          = ∑ f ∈ W_fin, if bad f = ∅ then (1 : ℤ) else 0 := by
            simp [Finset.sum_boole]
      _ = ∑ f ∈ W_fin, ∑ J ∈ (bad f).powerset, (-1 : ℤ) ^ J.card := by
            apply Finset.sum_congr rfl
            intro f _
            exact (sum_powerset_neg_one_pow (bad f)).symm
      _ = ∑ f ∈ W_fin, ∑ J : Finset (Fin 20), if J ⊆ bad f then (-1 : ℤ) ^ J.card else 0 := by
            apply Finset.sum_congr rfl
            intro f _
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext J
            simp [Finset.mem_powerset]
      _ = ∑ J : Finset (Fin 20), ∑ f ∈ W_fin, if J ⊆ bad f then (-1 : ℤ) ^ J.card else 0 :=
            Finset.sum_comm
      _ = ∑ J : Finset (Fin 20), (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) := by
            apply Finset.sum_congr rfl
            intro J _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hJ_card : ∀ J : Finset (Fin 20),
      (W_fin.filter (fun f => J ⊆ bad f)).card =
        if J.card * (t + 1) ≤ 9 * t then (9 * t - J.card * (t + 1) + 19).choose 19 else 0 := by
    intro J
    split_ifs with hle
    · let m := 9 * t - J.card * (t + 1)
      let eJ : {f : Fin 20 →₀ ℕ // f ∈ W_fin.filter (fun f => J ⊆ bad f)} ≃
          {y : Fin 20 → ℕ // ∑ i : Fin 20, y i = m} :=
        { toFun := fun f =>
            ⟨fun i => if i ∈ J then f.1 i - (t + 1) else f.1 i, by
              have hmem := Finset.mem_filter.mp f.2
              have hsum := (hW_mem f.1).mp hmem.1
              have hsub : ∀ i ∈ J, t + 1 ≤ f.1 i := fun i hi =>
                (Finset.mem_filter.mp (hmem.2 hi)).2
              have hadd : (∑ i : Fin 20, (if i ∈ J then f.1 i - (t + 1) else f.1 i)) +
                  J.card * (t + 1) = ∑ i : Fin 20, f.1 i := by
                have hJsum : J.card * (t + 1) = ∑ i : Fin 20, (if i ∈ J then t + 1 else 0) := by
                  simp
                rw [hJsum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i _
                by_cases hi : i ∈ J
                · simp only [hi, ↓reduceIte]
                  exact Nat.sub_add_cancel (hsub i hi)
                · simp [hi]
              change (∑ i : Fin 20, (if i ∈ J then f.1 i - (t + 1) else f.1 i)) =
                9 * t - J.card * (t + 1)
              omega⟩
          invFun := fun y =>
            ⟨Finsupp.equivFunOnFinite.symm (fun i => if i ∈ J then y.1 i + (t + 1) else y.1 i), by
              rw [Finset.mem_filter, hW_mem]
              constructor
              · simp only [equivFun_symm_apply]
                have hsplit : ∑ i : Fin 20, (if i ∈ J then y.1 i + (t + 1) else y.1 i) =
                    (∑ i : Fin 20, y.1 i) + ∑ i : Fin 20, (if i ∈ J then t + 1 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i _
                  by_cases hi : i ∈ J <;> simp [hi]
                rw [hsplit, y.2]
                have hJsum : ∑ i : Fin 20, (if i ∈ J then t + 1 else 0) = J.card * (t + 1) := by
                  simp
                rw [hJsum]
                dsimp [m]
                omega
              · intro i hi
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [equivFun_symm_apply, hi, ↓reduceIte]
                omega⟩
          left_inv := fun f => by
            apply Subtype.ext
            ext i
            have hmem := Finset.mem_filter.mp f.2
            simp only [equivFun_symm_apply]
            by_cases hi : i ∈ J
            · simp only [hi, ↓reduceIte]
              exact Nat.sub_add_cancel (Finset.mem_filter.mp (hmem.2 hi)).2
            · simp [hi]
          right_inv := fun y => by
            apply Subtype.ext
            funext i
            simp only [equivFun_symm_apply]
            by_cases hi : i ∈ J <;> simp [hi] }
      have hcard := Nat.card_congr eJ
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
      rw [hcard, card_nat_fun_sum_eq (by simp)]
      simp [m]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hsub
      have hsum := (hW_mem f).mp hf
      have hge : J.card * (t + 1) ≤ ∑ i ∈ J, f i := by
        calc
          J.card * (t + 1) = ∑ _i ∈ J, (t + 1) := by simp
          _ ≤ ∑ i ∈ J, f i := Finset.sum_le_sum fun i hi =>
            (Finset.mem_filter.mp (hsub hi)).2
      have hle_tot : ∑ i ∈ J, f i ≤ ∑ i : Fin 20, f i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
  have hgroup :
      (∑ J : Finset (Fin 20), (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ)) =
        ∑ j ∈ Finset.range 9, (-1 : ℤ) ^ j * ((20 : ℕ).choose j : ℤ) *
          (if j * (t + 1) ≤ 9 * t then ((9 * t - j * (t + 1) + 19).choose 19 : ℤ) else 0) := by
    have hsplit : ∑ J : Finset (Fin 20),
          (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) =
        ∑ j ∈ Finset.range 21, ∑ J ∈ (Finset.univ : Finset (Fin 20)).powersetCard j,
          (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) :=
      sum_finset_eq_sum_powersetCard _
    rw [hsplit]
    have hterm : ∀ j ∈ Finset.range 21,
        ∑ J ∈ (Finset.univ : Finset (Fin 20)).powersetCard j,
          (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) =
        (-1 : ℤ) ^ j * ((20 : ℕ).choose j : ℤ) *
          (if j * (t + 1) ≤ 9 * t then ((9 * t - j * (t + 1) + 19).choose 19 : ℤ) else 0) := by
      intro j _
      have hcongr : ∀ J ∈ (Finset.univ : Finset (Fin 20)).powersetCard j,
          (-1 : ℤ) ^ J.card * ((W_fin.filter (fun f => J ⊆ bad f)).card : ℤ) =
          (-1 : ℤ) ^ j *
            (if j * (t + 1) ≤ 9 * t then ((9 * t - j * (t + 1) + 19).choose 19 : ℤ) else 0) := by
        intro J hJ
        rw [hJ_card J, (Finset.mem_powersetCard.mp hJ).2]
        split_ifs
        · rfl
        · rw [Nat.cast_zero, mul_zero]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 9 ≤ 21))]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1 hj2
    have hgt : ¬ j * (t + 1) ≤ 9 * t := by nlinarith
    rw [if_neg hgt, mul_zero]
  rw [hgood_eq]
  have hieQ : ((W_fin.filter (fun f => bad f = ∅)).card : ℚ) =
      ∑ j ∈ Finset.range 9, (-1 : ℚ) ^ j * ((20 : ℕ).choose j : ℚ) *
        (if j * (t + 1) ≤ 9 * t then ((9 * t - j * (t + 1) + 19).choose 19 : ℚ) else 0) := by
    have hZ : ((W_fin.filter (fun f => bad f = ∅)).card : ℤ) =
        ∑ j ∈ Finset.range 9, (-1 : ℤ) ^ j * ((20 : ℕ).choose j : ℤ) *
          (if j * (t + 1) ≤ 9 * t then ((9 * t - j * (t + 1) + 19).choose 19 : ℤ) else 0) :=
      hie.trans hgroup
    have hQ := congrArg (fun z : ℤ => (z : ℚ)) hZ
    push_cast at hQ
    convert hQ using 2
  rw [hieQ]
  unfold uniformEhrhart920
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_assoc ((-1 : ℚ) ^ j * ((20 : ℕ).choose j : ℚ))]
  congr 1
  split_ifs with hle
  · let m := 9 * t - j * (t + 1)
    have hrb := risingBinomPoly_eval_nat 19 m
    unfold risingBinomPoly at hrb
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod] at hrb
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hrb
    rw [← hrb]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    have h1 : (9 - j) * t + j * t = 9 * t := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : j * (t + 1) = j * t + j := by ring
    have hm_nat : m + j = (9 - j) * t := by dsimp [m]; omega
    have hm_eq : (m : ℤ) = ((9 - j : ℕ) : ℤ) * (t : ℤ) - (j : ℤ) := by
      have hm_z : (m : ℤ) + (j : ℤ) = ((9 - j : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hm_nat
      omega
    have hmQ : (m : ℚ) + ((r + 1 : ℕ) : ℚ) =
        ((9 - j : ℕ) : ℚ) * (t : ℚ) + ((((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ) := by
      have : ((m : ℤ) + ((r + 1 : ℕ) : ℤ)) =
          ((9 - j : ℕ) : ℤ) * (t : ℤ) + (((r + 1 : ℕ) : ℤ) - (j : ℤ)) := by omega
      exact_mod_cast this
    exact hmQ
  · have hlt : (9 - j) * t < j := by
      have h1 : (9 - j) * t + j * t = 9 * t := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : j * (t + 1) = j * t + j := by ring
      omega
    let r₀ : ℕ := j - (9 - j) * t - 1
    have hr₀ : r₀ ∈ Finset.range 19 := Finset.mem_range.mpr (by dsimp [r₀]; omega)
    have hprod0 : ∏ r ∈ Finset.range 19,
        (((9 - j : ℕ) : ℚ) * (t : ℚ) + ((((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ)) = 0 := by
      apply Finset.prod_eq_zero hr₀
      have h0 : ((9 - j : ℕ) : ℤ) * (t : ℤ) + (((r₀ + 1 : ℕ) : ℤ) - (j : ℤ)) = 0 := by
        dsimp [r₀]; omega
      exact_mod_cast h0
    rw [hprod0, mul_zero]

/-! ### Part 5: Truncated `(coeff 0, coeff 1, coeff 2)` arithmetic -/

private def trunc3 (p : Polynomial ℚ) : ℚ × ℚ × ℚ :=
  (p.coeff 0, p.coeff 1, p.coeff 2)

private def tAdd (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private def tScale (c : ℚ) (u : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (c * u.1, c * u.2.1, c * u.2.2)

private def tMul (u v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1)

private lemma trunc3_zero : trunc3 0 = (0, 0, 0) := by
  simp [trunc3]

private lemma trunc3_one : trunc3 1 = (1, 0, 0) := by
  simp [trunc3, Polynomial.coeff_one]

private lemma trunc3_add (p q : Polynomial ℚ) :
    trunc3 (p + q) = tAdd (trunc3 p) (trunc3 q) := by
  simp [trunc3, tAdd]

private lemma trunc3_sub (p q : Polynomial ℚ) :
    trunc3 (p - q) = tAdd (trunc3 p) (tScale (-1) (trunc3 q)) := by
  simp [trunc3, tAdd, tScale, sub_eq_add_neg]

private lemma trunc3_smul (c : ℚ) (p : Polynomial ℚ) :
    trunc3 (c • p) = tScale c (trunc3 p) := by
  simp [trunc3, tScale]

private lemma trunc3_mul (p q : Polynomial ℚ) :
    trunc3 (p * q) = tMul (trunc3 p) (trunc3 q) := by
  have h0 : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have h1 : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    rw [Polynomial.coeff_mul]
    have ha1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [ha1]
    simp
  have h2 : (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
    rw [Polynomial.coeff_mul]
    have ha2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [ha2]
    simp
    ring
  exact Prod.ext h0 (Prod.ext h1 h2)

private lemma trunc3_lin (a b : ℚ) :
    trunc3 (Polynomial.C a * Polynomial.X + Polynomial.C b) = (b, a, 0) := by
  simp [trunc3, Polynomial.coeff_C]

private def tMulZ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | (u0, u1, u2), (v0, v1, v2) => (u0 * v0, u0 * v1 + u1 * v0, u0 * v2 + u1 * v1 + u2 * v0)

private def tProdRangeZ (f : ℕ → ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | m + 1 =>
    match tProdRangeZ f m, f m with
    | (u0, u1, u2), (v0, v1, v2) => (u0 * v0, u0 * v1 + u1 * v0, u0 * v2 + u1 * v1 + u2 * v0)

private def liftZ3 (u : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  ((u.1 : ℚ), (u.2.1 : ℚ), (u.2.2 : ℚ))

private lemma liftZ3_mul (u v : ℤ × ℤ × ℤ) :
    liftZ3 (tMulZ u v) = tMul (liftZ3 u) (liftZ3 v) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp [liftZ3, tMulZ, tMul]

private lemma trunc3_prod_range_int (f : ℕ → Polynomial ℚ) (g : ℕ → ℤ × ℤ × ℤ)
    (h : ∀ r, trunc3 (f r) = liftZ3 (g r)) :
    ∀ m, trunc3 (∏ r ∈ Finset.range m, f r) = liftZ3 (tProdRangeZ g m)
  | 0 => by simp [tProdRangeZ, liftZ3, trunc3_one]
  | m + 1 => by
    rw [Finset.prod_range_succ, trunc3_mul, trunc3_prod_range_int f g h m, h m]
    have hstep : tProdRangeZ g (m + 1) = tMulZ (tProdRangeZ g m) (g m) := by
      simp [tProdRangeZ, tMulZ]
    rw [hstep, liftZ3_mul]

private def tSumRange (f : ℕ → ℚ × ℚ × ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (0, 0, 0)
  | m + 1 => tAdd (tSumRange f m) (f m)

private lemma trunc3_sum_range (f : ℕ → Polynomial ℚ) (g : ℕ → ℚ × ℚ × ℚ)
    (h : ∀ r, trunc3 (f r) = g r) :
    ∀ m, trunc3 (∑ r ∈ Finset.range m, f r) = tSumRange g m
  | 0 => by simp [tSumRange, trunc3_zero]
  | m + 1 => by
    rw [Finset.sum_range_succ, trunc3_add, trunc3_sum_range f g h m, h m, tSumRange]

private lemma risingBinomPoly_comp_sub_one (m : ℕ) :
    (risingBinomPoly m).comp (Polynomial.X - 1) =
      ((m.factorial : ℚ)⁻¹) •
        ∏ r ∈ Finset.range m, (Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)) := by
  unfold risingBinomPoly
  rw [Polynomial.smul_comp, Polynomial.prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp only [map_one, one_mul]
  rw [show ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 by push_cast; ring, map_add, map_one]
  ring

private noncomputable def ferroniPoly : Polynomial ℚ :=
  uniformEhrhart920 - ((8398 : ℕ) : ℚ) • (minimalEhrhartPoly 9 20).comp (Polynomial.X - 1)

private lemma ferroniPoly_coeff_two :
    ferroniPoly.coeff 2 = -(142179543511 : ℚ) / 15437822400 := by
  let uZ : ℕ → ℤ × ℤ × ℤ := fun j =>
    tProdRangeZ (fun r => (((r + 1 : ℕ) : ℤ) - (j : ℤ), ((9 - j : ℕ) : ℤ), 0)) 19
  let tZ : ℕ → ℤ × ℤ × ℤ := fun j =>
    tProdRangeZ (fun r => ((r : ℤ), 1, 0)) j
  have hU : trunc3 uniformEhrhart920 =
      tSumRange (fun j =>
        tScale (((-1 : ℚ) ^ j) * ((20 : ℕ).choose j : ℚ) * ((19 : ℕ).factorial : ℚ)⁻¹)
          (liftZ3 (uZ j))) 9 := by
    unfold uniformEhrhart920
    apply trunc3_sum_range
    intro j
    rw [trunc3_smul]
    congr 1
    apply trunc3_prod_range_int
    intro r
    simpa [liftZ3] using trunc3_lin ((9 - j : ℕ) : ℚ) ((((r + 1 : ℕ) : ℤ) - (j : ℤ)) : ℚ)
  have hTcomp : (minimalEhrhartPoly 9 20).comp (Polynomial.X - 1) =
      (((19 : ℕ).choose 8 : ℚ)⁻¹) •
        ((risingBinomPoly 11).comp (Polynomial.X - 1) *
          ∑ j ∈ Finset.range 9,
            (((10 + j).choose j : ℕ) : ℚ) • (risingBinomPoly j).comp (Polynomial.X - 1)) := by
    unfold minimalEhrhartPoly
    rw [Polynomial.smul_comp, Polynomial.mul_comp, Polynomial.sum_comp]
    simp only [Polynomial.smul_comp]
  have hT : trunc3 ((minimalEhrhartPoly 9 20).comp (Polynomial.X - 1)) =
      tScale (((19 : ℕ).choose 8 : ℚ)⁻¹)
        (tMul
          (tScale (((11 : ℕ).factorial : ℚ)⁻¹) (liftZ3 (tZ 11)))
          (tSumRange (fun j =>
            tScale (((10 + j).choose j : ℕ) : ℚ)
              (tScale (((j.factorial : ℚ)⁻¹)) (liftZ3 (tZ j)))) 9)) := by
    rw [hTcomp, trunc3_smul, trunc3_mul, risingBinomPoly_comp_sub_one 11, trunc3_smul]
    congr 1
    congr 1
    · congr 1
      apply trunc3_prod_range_int
      intro r
      simpa [liftZ3] using trunc3_lin 1 (r : ℚ)
    · apply trunc3_sum_range
      intro j
      rw [trunc3_smul, risingBinomPoly_comp_sub_one j, trunc3_smul]
      congr 2
      apply trunc3_prod_range_int
      intro r
      simpa [liftZ3] using trunc3_lin 1 (r : ℚ)
  have hF : trunc3 ferroniPoly =
      tAdd (trunc3 uniformEhrhart920)
        (tScale (-1) (tScale ((8398 : ℕ) : ℚ)
          (trunc3 ((minimalEhrhartPoly 9 20).comp (Polynomial.X - 1))))) := by
    unfold ferroniPoly
    rw [trunc3_sub, trunc3_smul]
  have hu0 : uZ 0 = (121645100408832000, 3884086321358745600, 54157388157633415680) := by decide
  have hu1 : uZ 1 = (0, 51218989645824000, 1432127235745382400) := by decide
  have hu2 : uZ 2 = (0, -2489811996672000, -42518189961676800) := by decide
  have hu3 : uZ 3 = (0, 251073478656000, 2833207024435200) := by decide
  have hu4 : uZ 4 = (0, -39230231040000, -291263999040000) := by decide
  have hu5 : uZ 5 = (0, 8369115955200, 39108175626240) := by decide
  have hu6 : uZ 6 = (0, -2241727488000, -6031146470400) := by decide
  have hu7 : uZ 7 = (0, 689762304000, 901120204800) := by decide
  have hu8 : uZ 8 = (0, -201180672000, -85908211200) := by decide
  have ht11 : tZ 11 = (0, 3628800, 10628640) := by decide
  have ht0 : tZ 0 = (1, 0, 0) := by decide
  have ht1 : tZ 1 = (0, 1, 0) := by decide
  have ht2 : tZ 2 = (0, 1, 1) := by decide
  have ht3 : tZ 3 = (0, 2, 3) := by decide
  have ht4 : tZ 4 = (0, 6, 11) := by decide
  have ht5 : tZ 5 = (0, 24, 50) := by decide
  have ht6 : tZ 6 = (0, 120, 274) := by decide
  have ht7 : tZ 7 = (0, 720, 1764) := by decide
  have ht8 : tZ 8 = (0, 5040, 13068) := by decide
  have hc20_0 : (20 : ℕ).choose 0 = 1 := rfl
  have hc20_1 : (20 : ℕ).choose 1 = 20 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_2 : (20 : ℕ).choose 2 = 190 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_3 : (20 : ℕ).choose 3 = 1140 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_4 : (20 : ℕ).choose 4 = 4845 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_5 : (20 : ℕ).choose 5 = 15504 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_6 : (20 : ℕ).choose 6 = 38760 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_7 : (20 : ℕ).choose 7 = 77520 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc20_8 : (20 : ℕ).choose 8 = 125970 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc19_8 : (19 : ℕ).choose 8 = 75582 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_0 : (10 + 0).choose 0 = 1 := rfl
  have hc10_1 : (10 + 1).choose 1 = 11 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_2 : (10 + 2).choose 2 = 66 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_3 : (10 + 3).choose 3 = 286 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_4 : (10 + 4).choose 4 = 1001 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_5 : (10 + 5).choose 5 = 3003 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_6 : (10 + 6).choose 6 = 8008 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_7 : (10 + 7).choose 7 = 19448 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hc10_8 : (10 + 8).choose 8 = 43758 := by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
  have hf19 : (19 : ℕ).factorial = 121645100408832000 := rfl
  have hf11 : (11 : ℕ).factorial = 39916800 := rfl
  have hf0 : (0 : ℕ).factorial = 1 := rfl
  have hf1 : (1 : ℕ).factorial = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  have hf4 : (4 : ℕ).factorial = 24 := rfl
  have hf5 : (5 : ℕ).factorial = 120 := rfl
  have hf6 : (6 : ℕ).factorial = 720 := rfl
  have hf7 : (7 : ℕ).factorial = 5040 := rfl
  have hf8 : (8 : ℕ).factorial = 40320 := rfl
  have hU2 : (trunc3 uniformEhrhart920).2.2 = (1506987616129 : ℚ) / 15437822400 := by
    rw [hU]
    simp only [tSumRange, tAdd, tScale, liftZ3, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8,
      hc20_0, hc20_1, hc20_2, hc20_3, hc20_4, hc20_5, hc20_6, hc20_7, hc20_8, hf19]
    norm_num
  have hT2 : (trunc3 ((minimalEhrhartPoly 9 20).comp (Polynomial.X - 1))).2.2 =
      (577 : ℚ) / 45360 := by
    rw [hT]
    simp only [tSumRange, tAdd, tMul, tScale, liftZ3, ht11, ht0, ht1, ht2, ht3, ht4, ht5, ht6,
      ht7, ht8, hc19_8, hc10_0, hc10_1, hc10_2, hc10_3, hc10_4, hc10_5, hc10_6, hc10_7, hc10_8,
      hf11, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    norm_num
  have hc2 : ferroniPoly.coeff 2 = (trunc3 ferroniPoly).2.2 := rfl
  rw [hc2, hF]
  simp only [tAdd, tScale, hU2, hT2]
  norm_num

/-! ### Part 6: Ferroni's Graham-Sloane sparse paving matroid on `Fin 20` -/

private def gsHyperplanes : Finset (Finset (Fin 20)) :=
  (Finset.univ.powersetCard 9).filter (fun S => (∑ i ∈ S, (i.val : ZMod 20)) = 0)

private def gsBases : Finset (Finset (Fin 20)) :=
  (Finset.univ.powersetCard 9).filter (fun S => S ∉ gsHyperplanes)

private lemma gsHyperplanes_card_aux (U : Finset (Finset (Fin 20)))
    (hU : U = Finset.univ.powersetCard 9) :
    (U.filter (fun S => (∑ i ∈ S, (i.val : ZMod 20)) = 0)).card = 8398 := by
  let cls : ZMod 20 → Finset (Finset (Fin 20)) := fun r =>
    U.filter (fun S => (∑ i ∈ S, (i.val : ZMod 20)) = r)
  let shiftFin : ZMod 20 → Equiv.Perm (Fin 20) := fun a =>
    { toFun := fun i => ⟨((i.val : ZMod 20) + a).val, ZMod.val_lt _⟩
      invFun := fun i => ⟨((i.val : ZMod 20) - a).val, ZMod.val_lt _⟩
      left_inv := fun i => by
        apply Fin.ext
        change (((((i.val : ZMod 20) + a).val : ZMod 20) - a).val) = i.val
        rw [ZMod.natCast_zmod_val, add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        apply Fin.ext
        change (((((i.val : ZMod 20) - a).val : ZMod 20) + a).val) = i.val
        rw [ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt i.2] }
  have hshift_sum : ∀ (a : ZMod 20) (S : Finset (Fin 20)),
      ∑ i ∈ S.map (shiftFin a).toEmbedding, (i.val : ZMod 20) =
        (∑ i ∈ S, (i.val : ZMod 20)) + (S.card : ZMod 20) * a := by
    intro a S
    rw [Finset.sum_map]
    have heq : ∀ i : Fin 20, (((shiftFin a i).val : ZMod 20)) = (i.val : ZMod 20) + a := by
      intro i
      change ((((i.val : ZMod 20) + a).val : ZMod 20)) = (i.val : ZMod 20) + a
      exact ZMod.natCast_zmod_val _
    simp only [Equiv.toEmbedding_apply, heq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : ∀ r : ZMod 20, (cls r).card = (cls 0).card := by
    intro r
    let a : ZMod 20 := 9 * r
    have h9a : (9 : ZMod 20) * a = r := by
      dsimp [a]
      have h81 : (9 : ZMod 20) * 9 = 1 := by decide
      rw [← mul_assoc, h81, one_mul]
    symm
    apply Finset.card_bij (fun S _ => S.map (shiftFin a).toEmbedding)
    · intro S hS
      rw [Finset.mem_filter, hU, Finset.mem_powersetCard] at hS ⊢
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS.1.2]⟩, ?_⟩
      rw [hshift_sum, hS.2, hS.1.2, zero_add]
      simpa using h9a
    · intro S₁ _ S₂ _ h
      ext i
      have := Finset.ext_iff.mp h (shiftFin a i)
      simpa using this
    · intro T hT
      refine ⟨T.map (shiftFin a).symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_filter, hU, Finset.mem_powersetCard] at hT ⊢
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hT.1.2]⟩, ?_⟩
        have hback : (T.map (shiftFin a).symm.toEmbedding).map (shiftFin a).toEmbedding = T := by
          ext i; simp
        have hs := hshift_sum a (T.map (shiftFin a).symm.toEmbedding)
        rw [hback, hT.2, Finset.card_map, hT.1.2] at hs
        simp only [Nat.cast_ofNat] at hs
        rw [h9a] at hs
        have : ∑ i ∈ T.map (shiftFin a).symm.toEmbedding, (i.val : ZMod 20) + r = 0 + r := by
          rw [zero_add]; exact hs.symm
        exact add_right_cancel this
      · ext i; simp
  have htot : U.card = ∑ r : ZMod 20, (cls r).card := by
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have htot' : (20 : ℕ).choose 9 = 20 * (cls 0).card := by
    rw [hU, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at htot
    rw [htot]
    simp only [hcard_eq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hch : (20 : ℕ).choose 9 = 167960 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  change (cls 0).card = 8398
  omega

private lemma gsHyperplanes_card : gsHyperplanes.card = 8398 :=
  gsHyperplanes_card_aux (Finset.univ.powersetCard 9) rfl

private lemma gsHyperplanes_inter_le :
    ∀ H₁ ∈ gsHyperplanes, ∀ H₂ ∈ gsHyperplanes, H₁ ≠ H₂ → (H₁ ∩ H₂).card ≤ 7 := by
  intro H₁ hH₁ H₂ hH₂ hne
  obtain ⟨h1c, h1s⟩ := Finset.mem_filter.mp hH₁
  obtain ⟨h2c, h2s⟩ := Finset.mem_filter.mp hH₂
  have hc1 : H₁.card = 9 := (Finset.mem_powersetCard.mp h1c).2
  have hc2 : H₂.card = 9 := (Finset.mem_powersetCard.mp h2c).2
  have hlt : (H₁ ∩ H₂).card < 9 := by
    have hle : (H₁ ∩ H₂).card ≤ 9 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hc1
    by_contra hge
    have heq1 : H₁ ∩ H₂ = H₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : H₁ ∩ H₂ = H₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  by_contra hgt
  have hi8 : (H₁ ∩ H₂).card = 8 := by omega
  have hd1 : (H₁ \ (H₁ ∩ H₂)).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := H₁) (s₂ := H₂))
    omega
  have hd2 : (H₂ \ (H₁ ∩ H₂)).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := H₁) (s₂ := H₂))
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hd2
  have hsum1 : ∑ i ∈ H₁, (i.val : ZMod 20) =
      (a.val : ZMod 20) + ∑ i ∈ H₁ ∩ H₂, (i.val : ZMod 20) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := H₁) (s₂ := H₂)), ha,
      Finset.sum_singleton]
  have hsum2 : ∑ i ∈ H₂, (i.val : ZMod 20) =
      (b.val : ZMod 20) + ∑ i ∈ H₁ ∩ H₂, (i.val : ZMod 20) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := H₁) (s₂ := H₂)), hb,
      Finset.sum_singleton]
  have habZ : (a.val : ZMod 20) = (b.val : ZMod 20) := by
    have : (a.val : ZMod 20) + ∑ i ∈ H₁ ∩ H₂, (i.val : ZMod 20) =
        (b.val : ZMod 20) + ∑ i ∈ H₁ ∩ H₂, (i.val : ZMod 20) := by
      rw [← hsum1, ← hsum2, h1s, h2s]
    exact add_right_cancel this
  have hab : a = b := by
    apply Fin.ext
    have h1 := congrArg ZMod.val habZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h1
    exact h1
  have ha1 : a ∈ H₁ \ (H₁ ∩ H₂) := by rw [ha]; exact Finset.mem_singleton_self _
  have hb2 : a ∈ H₂ \ (H₁ ∩ H₂) := by rw [hab, hb]; exact Finset.mem_singleton_self _
  rw [Finset.mem_sdiff] at ha1 hb2
  exact ha1.2 (Finset.mem_inter.mpr ⟨ha1.1, hb2.1⟩)

private lemma gs_not_hyperplane_of_inter_eight {H S : Finset (Fin 20)}
    (hH : H ∈ gsHyperplanes) (hS : S.card = 9) (hne : S ≠ H) (h8 : 8 ≤ (S ∩ H).card) :
    S ∈ gsBases := by
  rw [gsBases, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ _, hS⟩, fun hSH => ?_⟩
  have := gsHyperplanes_inter_le S hSH H hH hne
  omega

private lemma gs_exists_pair_hyperplane (i j : Fin 20) (hij : i ≠ j) :
    ∃ H ∈ gsHyperplanes, i ∈ H ∧ j ∈ H := by
  let U : Finset (Fin 20) := Finset.univ \ {i, j}
  have hU_card : U.card = 18 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq (show 5 ≤ U.card by omega)
  let W : Finset (Fin 20) := U \ T
  have hW_card : W.card = 13 := by
    rw [Finset.card_sdiff_of_subset hTU, hU_card, hTc]
  let target : ZMod 20 := -((i.val : ZMod 20) + (j.val : ZMod 20) + ∑ u ∈ T, (u.val : ZMod 20))
  let refl : Equiv.Perm (Fin 20) :=
    { toFun := fun x => ⟨(target - (x.val : ZMod 20)).val, ZMod.val_lt _⟩
      invFun := fun x => ⟨(target - (x.val : ZMod 20)).val, ZMod.val_lt _⟩
      left_inv := fun x => by
        apply Fin.ext
        change ((target - ((target - (x.val : ZMod 20)).val : ZMod 20)).val) = x.val
        rw [ZMod.natCast_zmod_val, sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt x.2]
      right_inv := fun x => by
        apply Fin.ext
        change ((target - ((target - (x.val : ZMod 20)).val : ZMod 20)).val) = x.val
        rw [ZMod.natCast_zmod_val, sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt x.2] }
  let W' : Finset (Fin 20) := W.map refl.toEmbedding
  have hW'_card : W'.card = 13 := by rw [Finset.card_map, hW_card]
  have hinter_ge : 6 ≤ (W ∩ W').card := by
    have hu := Finset.card_union_add_card_inter W W'
    have hle : (W ∪ W').card ≤ 20 := by
      have := Finset.card_le_univ (W ∪ W')
      simpa using this
    omega
  let fixed : Finset (Fin 20) := (W ∩ W').filter (fun x => refl x = x)
  have hfixed_le : fixed.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ fixed.card := by omega
    obtain ⟨S3, hS3sub, hS3c⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS3c
    have hfix : ∀ u ∈ ({x, y, z} : Finset (Fin 20)), (2 : ZMod 20) * (u.val : ZMod 20) = target := by
      intro u hu
      have hfu := (Finset.mem_filter.mp (hS3sub hu)).2
      have hv := congrArg (fun w : Fin 20 => (w.val : ZMod 20)) hfu
      change (((target - (u.val : ZMod 20)).val : ZMod 20)) = (u.val : ZMod 20) at hv
      rw [ZMod.natCast_zmod_val] at hv
      linear_combination -hv
    have hx2 := hfix x (by simp)
    have hy2 := hfix y (by simp)
    have hz2 := hfix z (by simp)
    have hxy0 : (2 : ZMod 20) * ((x.val : ZMod 20) - (y.val : ZMod 20)) = 0 := by
      linear_combination hx2 - hy2
    have hxz0 : (2 : ZMod 20) * ((x.val : ZMod 20) - (z.val : ZMod 20)) = 0 := by
      linear_combination hx2 - hz2
    have hyz0 : (2 : ZMod 20) * ((y.val : ZMod 20) - (z.val : ZMod 20)) = 0 := by
      linear_combination hy2 - hz2
    have h2zero : ∀ u v : Fin 20, u ≠ v →
        (2 : ZMod 20) * ((u.val : ZMod 20) - (v.val : ZMod 20)) = 0 →
        (u.val : ZMod 20) - (v.val : ZMod 20) = 10 := by
      intro u v huv h2
      have hd_ne : (u.val : ZMod 20) - (v.val : ZMod 20) ≠ 0 := by
        intro h0
        apply huv
        apply Fin.ext
        have heq : (u.val : ZMod 20) = (v.val : ZMod 20) := sub_eq_zero.mp h0
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt u.2, Nat.mod_eq_of_lt v.2] at this
        exact this
      have hall : ∀ d : ZMod 20, (2 : ZMod 20) * d = 0 → d = 0 ∨ d = 10 := by decide
      rcases hall _ h2 with h0 | h10
      · exact absurd h0 hd_ne
      · exact h10
    have h1 := h2zero x y hxy hxy0
    have h2 := h2zero x z hxz hxz0
    have h3 := h2zero y z hyz hyz0
    have h10 : (10 : ZMod 20) = 0 := by linear_combination -h1 + h2 - h3
    exact absurd h10 (by decide)
  have hnonfix : ((W ∩ W') \ fixed).Nonempty := by
    have hsub : fixed ⊆ W ∩ W' := Finset.filter_subset _ _
    have hc := Finset.card_sdiff_of_subset hsub
    exact Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hnonfix
  obtain ⟨hbWW', hbnfix⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hbW, hbW'⟩ := Finset.mem_inter.mp hbWW'
  have hbne : refl b ≠ b := fun heq => hbnfix (Finset.mem_filter.mpr ⟨hbWW', heq⟩)
  let c : Fin 20 := refl b
  have hcW : c ∈ W := by
    obtain ⟨w, hwW, hwb⟩ := Finset.mem_map.mp hbW'
    have hcw : c = w := by
      dsimp [c]
      rw [← hwb]
      exact refl.left_inv w
    rw [hcw]
    exact hwW
  have hbc_ne : b ≠ c := hbne.symm
  have hbc_sum : (b.val : ZMod 20) + (c.val : ZMod 20) = target := by
    have hcval : (c.val : ZMod 20) = target - (b.val : ZMod 20) := by
      change ((target - (b.val : ZMod 20)).val : ZMod 20) = target - (b.val : ZMod 20)
      exact ZMod.natCast_zmod_val _
    rw [hcval]
    ring
  have hbU : b ∈ U := (Finset.mem_sdiff.mp hbW).1
  have hbT : b ∉ T := (Finset.mem_sdiff.mp hbW).2
  have hcU : c ∈ U := (Finset.mem_sdiff.mp hcW).1
  have hcT : c ∉ T := (Finset.mem_sdiff.mp hcW).2
  have hbi : b ≠ i := fun h => by
    rw [h] at hbU; simp [U] at hbU
  have hbj : b ≠ j := fun h => by
    rw [h] at hbU; simp [U] at hbU
  have hci : c ≠ i := fun h => by
    rw [h] at hcU; simp [U] at hcU
  have hcj : c ≠ j := fun h => by
    rw [h] at hcU; simp [U] at hcU
  have hiT : i ∉ T := fun h => by
    have := hTU h; simp [U] at this
  have hjT : j ∉ T := fun h => by
    have := hTU h; simp [U] at this
  let H : Finset (Fin 20) := insert i (insert j (insert b (insert c T)))
  refine ⟨H, ?_, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [gsHyperplanes, Finset.mem_filter, Finset.mem_powersetCard]
  have h4 : c ∉ T := hcT
  have h3 : b ∉ insert c T := by simp [hbc_ne, hbT]
  have h2 : j ∉ insert b (insert c T) := by simp [hbj.symm, hcj.symm, hjT]
  have h1 : i ∉ insert j (insert b (insert c T)) := by simp [hij, hbi.symm, hci.symm, hiT]
  refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · dsimp [H]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, hTc]
  · dsimp [H]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert h4]
    dsimp [target] at hbc_sum
    linear_combination hbc_sum

private lemma gsBases_nonempty : gsBases.Nonempty := by
  have hsub : gsHyperplanes ⊆ Finset.univ.powersetCard 9 := Finset.filter_subset _ _
  have hcard : gsBases.card = (Finset.univ.powersetCard 9 : Finset (Finset (Fin 20))).card -
      gsHyperplanes.card := by
    have hs : gsBases = (Finset.univ.powersetCard 9) \ gsHyperplanes := by
      ext S; simp [gsBases, Finset.mem_sdiff]
    rw [hs, Finset.card_sdiff_of_subset hsub]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, gsHyperplanes_card] at hcard
  have hch : (20 : ℕ).choose 9 = 167960 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  exact Finset.card_pos.mp (by omega)

private lemma gsBases_isMatroid : IsMatroidBases gsBases := by
  refine ⟨gsBases_nonempty, ?_⟩
  intro b₁ hb₁ b₂ hb₂ x hx
  obtain ⟨hb₁c, _⟩ := Finset.mem_filter.mp hb₁
  obtain ⟨hb₂c, _⟩ := Finset.mem_filter.mp hb₂
  have hc1 : b₁.card = 9 := (Finset.mem_powersetCard.mp hb₁c).2
  have hc2 : b₂.card = 9 := (Finset.mem_powersetCard.mp hb₂c).2
  obtain ⟨hxb₁, hxb₂⟩ := Finset.mem_sdiff.mp hx
  have hpos : 1 ≤ (b₂ \ b₁).card := by
    by_contra h0
    have he : b₂ \ b₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq : b₂ = b₁ := Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp he) (by omega)
    exact hxb₂ (heq ▸ hxb₁)
  by_cases h1 : (b₂ \ b₁).card = 1
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
    have hy_mem : y ∈ b₂ \ b₁ := by rw [hy]; exact Finset.mem_singleton_self _
    have hyb₂ : y ∈ b₂ := (Finset.mem_sdiff.mp hy_mem).1
    have hyb₁ : y ∉ b₁ := (Finset.mem_sdiff.mp hy_mem).2
    have hb1sdiff : b₁ \ b₂ = {x} := by
      have hs1 := Finset.card_sdiff_add_card_inter b₁ b₂
      have hs2 := Finset.card_sdiff_add_card_inter b₂ b₁
      have hint : (b₁ ∩ b₂).card = (b₂ ∩ b₁).card := by rw [Finset.inter_comm]
      have h1' : (b₁ \ b₂).card = 1 := by omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1'
      rw [hw] at hx ⊢
      rw [Finset.mem_singleton.mp hx]
    have heq : insert y (b₁.erase x) = b₂ := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hux, hub₁⟩)
        · exact hyb₂
        · by_contra hub₂
          have : u ∈ b₁ \ b₂ := Finset.mem_sdiff.mpr ⟨hub₁, hub₂⟩
          rw [hb1sdiff, Finset.mem_singleton] at this
          exact hux this
      · intro hub₂
        by_cases hub₁ : u ∈ b₁
        · exact Or.inr ⟨fun h => hxb₂ (h ▸ hub₂), hub₁⟩
        · have : u ∈ b₂ \ b₁ := Finset.mem_sdiff.mpr ⟨hub₂, hub₁⟩
          rw [hy, Finset.mem_singleton] at this
          exact Or.inl this
    exact ⟨y, hy_mem, heq ▸ hb₂⟩
  · have h2 : 2 ≤ (b₂ \ b₁).card := by omega
    obtain ⟨P2, hP2sub, hP2c⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hP2c
    have hy₁ : y₁ ∈ b₂ \ b₁ := hP2sub (by simp)
    have hy₂ : y₂ ∈ b₂ \ b₁ := hP2sub (by simp)
    have hy₁b₁ : y₁ ∉ b₁ := (Finset.mem_sdiff.mp hy₁).2
    have hy₂b₁ : y₂ ∉ b₁ := (Finset.mem_sdiff.mp hy₂).2
    let s₁ := insert y₁ (b₁.erase x)
    let s₂ := insert y₂ (b₁.erase x)
    have hs₁c : s₁.card = 9 := by
      rw [Finset.card_insert_of_notMem (fun h => hy₁b₁ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hxb₁, hc1]
    have hs₂c : s₂.card = 9 := by
      rw [Finset.card_insert_of_notMem (fun h => hy₂b₁ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hxb₁, hc1]
    by_cases hH₁ : s₁ ∈ gsHyperplanes
    · have hsne : s₂ ≠ s₁ := by
        intro heq
        have : y₂ ∈ s₁ := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h | h
        · exact hyne h.symm
        · exact hy₂b₁ (Finset.mem_of_mem_erase h)
      have hsub : b₁.erase x ⊆ s₂ ∩ s₁ := fun u hu =>
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hu⟩
      have h8 : 8 ≤ (s₂ ∩ s₁).card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxb₁, hc1] at this
        omega
      exact ⟨y₂, hy₂, gs_not_hyperplane_of_inter_eight hH₁ hs₂c hsne h8⟩
    · exact ⟨y₁, hy₁, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₁c⟩, hH₁⟩⟩

private lemma gsBases_isConnected : IsConnectedMatroid gsBases := by
  intro i j hij
  obtain ⟨H, hH, hiH, hjH⟩ := gs_exists_pair_hyperplane i j hij
  refine ⟨H, ?_, hiH, hjH⟩
  have hHc : H.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
  constructor
  · rintro ⟨b, hb, hsub⟩
    have hbc : b.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    have heq : H = b := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact (Finset.mem_filter.mp hb).2 (heq ▸ hH)
  · intro x hxH
    have hcompl : (Finset.univ \ H).Nonempty := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ H)
      rw [Finset.card_univ, Fintype.card_fin, hHc] at this
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hcompl
    have hyH : y ∉ H := (Finset.mem_sdiff.mp hy).2
    let b := insert y (H.erase x)
    have hbc : b.card = 9 := by
      rw [Finset.card_insert_of_notMem (fun h => hyH (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hxH, hHc]
    have hbne : b ≠ H := fun heq => hyH (heq ▸ Finset.mem_insert_self _ _)
    have hsub8 : H.erase x ⊆ b ∩ H := fun u hu =>
      Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, Finset.mem_of_mem_erase hu⟩
    have h8 : 8 ≤ (b ∩ H).card := by
      have := Finset.card_le_card hsub8
      rw [Finset.card_erase_of_mem hxH, hHc] at this
      omega
    exact ⟨b, gs_not_hyperplane_of_inter_eight hH hbc hbne h8, Finset.subset_insert _ _⟩

private lemma gsBases_rank_univ : matroidRank gsBases Finset.univ = 9 := by
  obtain ⟨b₀, hb₀⟩ := gsBases_nonempty
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    rw [Finset.univ_inter]
    exact le_of_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
  · calc
      9 = (Finset.univ ∩ b₀).card := by
        rw [Finset.univ_inter]
        exact ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb₀).1).2).symm
      _ ≤ matroidRank gsBases Finset.univ :=
        Finset.le_sup (f := fun b => (Finset.univ ∩ b).card) hb₀

private lemma gsBases_rank_nonH (S : Finset (Fin 20)) (hSnH : S ∉ gsHyperplanes) :
    min S.card 9 ≤ matroidRank gsBases S := by
  by_cases h9 : S.card ≤ 8
  · have hle8 : 8 - S.card ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨E, hEsub, hEc⟩ := Finset.exists_subset_card_eq hle8
    let T := S ∪ E
    have hdisj : Disjoint S E := Finset.disjoint_left.mpr fun u huS huE =>
      (Finset.mem_sdiff.mp (hEsub huE)).2 huS
    have hTc : T.card = 8 := by rw [Finset.card_union_of_disjoint hdisj, hEc]; omega
    have hcomp : 2 ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTc]
      omega
    obtain ⟨P2, hP2sub, hP2c⟩ := Finset.exists_subset_card_eq hcomp
    obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hP2c
    have hy₁T : y₁ ∉ T := (Finset.mem_sdiff.mp (hP2sub (by simp))).2
    have hy₂T : y₂ ∉ T := (Finset.mem_sdiff.mp (hP2sub (by simp))).2
    let b₁ := insert y₁ T
    let b₂ := insert y₂ T
    have hb₁c : b₁.card = 9 := by rw [Finset.card_insert_of_notMem hy₁T, hTc]
    have hb₂c : b₂.card = 9 := by rw [Finset.card_insert_of_notMem hy₂T, hTc]
    have hex : ∃ b ∈ gsBases, S ⊆ b := by
      by_cases hH₁ : b₁ ∈ gsHyperplanes
      · have hne : b₂ ≠ b₁ := fun heq => by
          have : y₂ ∈ b₁ := heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp this with h | h
          · exact hyne h.symm
          · exact hy₂T h
        have h8 : 8 ≤ (b₂ ∩ b₁).card := by
          have : T ⊆ b₂ ∩ b₁ := fun u hu =>
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hu⟩
          exact hTc ▸ Finset.card_le_card this
        exact ⟨b₂, gs_not_hyperplane_of_inter_eight hH₁ hb₂c hne h8,
          Finset.subset_union_left.trans (Finset.subset_insert _ _)⟩
      · exact ⟨b₁, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb₁c⟩, hH₁⟩,
          Finset.subset_union_left.trans (Finset.subset_insert _ _)⟩
    obtain ⟨b, hb, hSb⟩ := hex
    have hmin : min S.card 9 = S.card := min_eq_left (by omega)
    rw [hmin]
    calc
      S.card = (S ∩ b).card := by rw [Finset.inter_eq_left.mpr hSb]
      _ ≤ matroidRank gsBases S := Finset.le_sup (f := fun b' => (S ∩ b').card) hb
  · by_cases hEq9 : S.card = 9
    · have hSB : S ∈ gsBases := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hEq9⟩, hSnH⟩
      rw [min_eq_right (by omega)]
      calc
        9 = (S ∩ S).card := by rw [Finset.inter_self, hEq9]
        _ ≤ matroidRank gsBases S := Finset.le_sup (f := fun b' => (S ∩ b').card) hSB
    · have hge10 : 10 ≤ S.card := by omega
      obtain ⟨b, hbS, hbc⟩ := Finset.exists_subset_card_eq (show 9 ≤ S.card by omega)
      have hex : ∃ b' ∈ gsBases, b' ⊆ S := by
        by_cases hbH : b ∈ gsHyperplanes
        · have hdiff : (S \ b).Nonempty := by
            have := Finset.card_sdiff_of_subset hbS
            exact Finset.card_pos.mp (by omega)
          obtain ⟨y, hy⟩ := hdiff
          obtain ⟨hyS, hyb⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨x, hxb⟩ := Finset.card_pos.mp (by omega : 0 < b.card)
          let b' := insert y (b.erase x)
          have hb'c : b'.card = 9 := by
            rw [Finset.card_insert_of_notMem (fun h => hyb (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hxb, hbc]
          have hb'ne : b' ≠ b := fun heq => hyb (heq ▸ Finset.mem_insert_self _ _)
          have h8 : 8 ≤ (b' ∩ b).card := by
            have : b.erase x ⊆ b' ∩ b := fun u hu =>
              Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, Finset.mem_of_mem_erase hu⟩
            have := Finset.card_le_card this
            rw [Finset.card_erase_of_mem hxb, hbc] at this
            omega
          refine ⟨b', gs_not_hyperplane_of_inter_eight hbH hb'c hb'ne h8, ?_⟩
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hyS
          · exact hbS (Finset.mem_of_mem_erase hu')
        · exact ⟨b, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hbc⟩, hbH⟩, hbS⟩
      obtain ⟨b', hb', hb'S⟩ := hex
      have hb'c : b'.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb').1).2
      rw [min_eq_right (by omega)]
      calc
        9 = (S ∩ b').card := by rw [Finset.inter_eq_right.mpr hb'S, hb'c]
        _ ≤ matroidRank gsBases S := Finset.le_sup (f := fun b'' => (S ∩ b'').card) hb'

private lemma gsBases_cut_card (t : ℕ) (H : Finset (Fin 20)) (hHc : H.card = 9) :
    (((((Finset.univ : Finset (Fin 20)).finsuppAntidiag (9 * t)).filter
        (fun f => ∀ i, f i ≤ t)).filter (fun f => 8 * t < ∑ i ∈ H, f i)).card : ℚ) =
      (minimalEhrhartPoly 9 20).eval ((t : ℚ) - 1) := by
  let Ufin : Finset (Fin 20 →₀ ℕ) :=
    ((Finset.univ : Finset (Fin 20)).finsuppAntidiag (9 * t)).filter (fun f => ∀ i, f i ≤ t)
  have hUfin_mem : ∀ f : Fin 20 →₀ ℕ,
      f ∈ Ufin ↔ (∀ i : Fin 20, f i ≤ t) ∧ ∑ i : Fin 20, f i = 9 * t := by
    intro f
    simp [Ufin, Finset.mem_finsuppAntidiag, and_comm]
  let Hc : Finset (Fin 20) := Hᶜ
  have hHcc : Hc.card = 11 := by rw [Finset.card_compl, Fintype.card_fin, hHc]
  have hcut_nat : (Ufin.filter (fun f => 8 * t < ∑ i ∈ H, f i)).card =
      ∑ s ∈ Finset.range t, (s + 8).choose 8 * (s + 10).choose 10 := by
    let Q := Σ s : Fin t,
      {y : H → ℕ // ∑ i : H, y i = s.val} × {z : Hc → ℕ // ∑ i : Hc, z i = s.val}
    let eC : {f : Fin 20 →₀ ℕ // f ∈ Ufin.filter (fun f => 8 * t < ∑ i ∈ H, f i)} ≃ Q :=
      { toFun := fun f =>
          have hmem := Finset.mem_filter.mp f.2
          have hU := (hUfin_mem f.1).mp hmem.1
          have hgt := hmem.2
          have hsplit : (∑ i ∈ H, f.1 i) + (∑ i ∈ Hc, f.1 i) = 9 * t := by
            rw [Finset.sum_add_sum_compl H (fun i => f.1 i), hU.2]
          ⟨⟨∑ i ∈ Hc, f.1 i, by omega⟩,
            ⟨fun i => t - f.1 i.1, by
              have hsub : (∑ i : H, (t - f.1 i.1)) + (∑ i ∈ H, f.1 i) = 9 * t := by
                rw [Finset.sum_coe_sort H (fun i => t - f.1 i), ← Finset.sum_add_distrib]
                have heq : ∑ i ∈ H, (t - f.1 i + f.1 i) = ∑ _i ∈ H, t :=
                  Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hU.1 i)
                rw [heq, Finset.sum_const, smul_eq_mul, hHc]
              change (∑ i : H, (t - f.1 i.1)) = ∑ i ∈ Hc, f.1 i
              omega⟩,
            ⟨fun i => f.1 i.1, by rw [Finset.sum_coe_sort Hc (fun i => f.1 i)]⟩⟩
        invFun := fun q =>
          ⟨Finsupp.equivFunOnFinite.symm (fun i =>
              if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
              else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩), by
            have hy_le : ∀ i : H, q.2.1.1 i ≤ t := by
              intro i
              have h1 : q.2.1.1 i ≤ ∑ j : H, q.2.1.1 j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have h2 := q.2.1.2
              have h3 := q.1.2
              omega
            have hz_le : ∀ i : Hc, q.2.2.1 i ≤ t := by
              intro i
              have h1 : q.2.2.1 i ≤ ∑ j : Hc, q.2.2.1 j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have h2 := q.2.2.2
              have h3 := q.1.2
              omega
            have hsumH : ∑ i ∈ H, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
                else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = 9 * t - q.1.val := by
              have h1 : ∑ i ∈ H, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
                  else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : H, (t - q.2.1.1 i) := by
                rw [← Finset.sum_coe_sort H]
                apply Finset.sum_congr rfl
                intro i _; simp [i.2]
              rw [h1]
              have h2 : (∑ i : H, (t - q.2.1.1 i)) + (∑ i : H, q.2.1.1 i) = 9 * t := by
                rw [← Finset.sum_add_distrib]
                have heq : ∑ i : H, (t - q.2.1.1 i + q.2.1.1 i) = ∑ _i : H, t :=
                  Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hy_le i)
                rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hHc, smul_eq_mul]
              rw [q.2.1.2] at h2
              omega
            have hsumHc : ∑ i ∈ Hc, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
                else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = q.1.val := by
              have h1 : ∑ i ∈ Hc, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
                  else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : Hc, q.2.2.1 i := by
                rw [← Finset.sum_coe_sort Hc]
                apply Finset.sum_congr rfl
                intro i _
                have hnot : i.1 ∉ H := Finset.mem_compl.mp i.2
                simp [hnot]
              rw [h1, q.2.2.2]
            rw [Finset.mem_filter, hUfin_mem]
            simp only [equivFun_symm_apply]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro i
              by_cases hi : i ∈ H
              · simp [hi]
              · simp only [hi, ↓reduceDIte]
                exact hz_le ⟨i, Finset.mem_compl.mpr hi⟩
            · rw [← Finset.sum_add_sum_compl H, hsumH, hsumHc]
              have hq := q.1.2
              omega
            · rw [hsumH]
              have hq := q.1.2
              omega⟩
        left_inv := fun f => by
          apply Subtype.ext
          ext i
          have hU := (hUfin_mem f.1).mp (Finset.mem_filter.mp f.2).1
          simp only [equivFun_symm_apply]
          by_cases hi : i ∈ H
          · simp only [hi, ↓reduceDIte]
            exact Nat.sub_sub_self (hU.1 i)
          · simp [hi]
        right_inv := fun q => by
          have hy_le : ∀ i : H, q.2.1.1 i ≤ t := by
            intro i
            have h1 : q.2.1.1 i ≤ ∑ j : H, q.2.1.1 j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have h2 := q.2.1.2
            have h3 := q.1.2
            omega
          have hsumHc : ∑ i ∈ Hc, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
              else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = q.1.val := by
            have h1 : ∑ i ∈ Hc, (if hi : i ∈ H then t - q.2.1.1 ⟨i, hi⟩
                else q.2.2.1 ⟨i, Finset.mem_compl.mpr hi⟩) = ∑ i : Hc, q.2.2.1 i := by
              rw [← Finset.sum_coe_sort Hc]
              apply Finset.sum_congr rfl
              intro i _
              have hnot : i.1 ∉ H := Finset.mem_compl.mp i.2
              simp [hnot]
            rw [h1, q.2.2.2]
          apply sigma_fin_prod_ext
          · simpa [equivFun_symm_apply] using hsumHc
          · funext i
            simp only [equivFun_symm_apply, i.2, ↓reduceDIte]
            exact Nat.sub_sub_self (hy_le i)
          · funext i
            have hnot : i.1 ∉ H := Finset.mem_compl.mp i.2
            simp [hnot] }
    have : ∀ s : Fin t, Finite {y : H → ℕ // ∑ i : H, y i = s.val} := fun s =>
      Finite.of_equiv ((Finset.univ : Finset H).finsuppAntidiag s.val)
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have : ∀ s : Fin t, Finite {z : Hc → ℕ // ∑ i : Hc, z i = s.val} := fun s =>
      Finite.of_equiv ((Finset.univ : Finset Hc).finsuppAntidiag s.val)
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have hc := Nat.card_congr eC
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    rw [hc, Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun s =>
      Nat.card ({y : H → ℕ // ∑ i : H, y i = s} × {z : Hc → ℕ // ∑ i : Hc, z i = s}))]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.card_prod,
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hHc]; omega),
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hHcc]; omega),
      Fintype.card_coe, Fintype.card_coe, hHc, hHcc]
    simp only [show 9 - 1 = 8 by rfl, show 11 - 1 = 10 by rfl,
      show s + 9 - 1 = s + 8 by omega, show s + 11 - 1 = s + 10 by omega]
  rw [show (((((Finset.univ : Finset (Fin 20)).finsuppAntidiag (9 * t)).filter
      (fun f => ∀ i, f i ≤ t)).filter (fun f => 8 * t < ∑ i ∈ H, f i)).card : ℚ) =
      ((Ufin.filter (fun f => 8 * t < ∑ i ∈ H, f i)).card : ℚ) from rfl, hcut_nat]
  cases t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_sub]
    unfold minimalEhrhartPoly
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul]
    have h0 := risingBinomPoly_eval_sub_one 11 0 (by omega)
    simp only [Nat.cast_zero, zero_sub, ↓reduceIte] at h0
    rw [show (20 : ℕ) - 9 = 11 by rfl, h0, zero_mul, mul_zero]
  | succ s =>
    have hcast : ((s + 1 : ℕ) : ℚ) - 1 = (s : ℚ) := by push_cast; ring
    rw [hcast, minimalEhrhartPoly_eval_nat 9 20 (by omega) (by omega) s]
    push_cast
    rfl

private def gsUfin (t : ℕ) : Finset (Fin 20 →₀ ℕ) :=
  ((Finset.univ : Finset (Fin 20)).finsuppAntidiag (9 * t)).filter (fun f => ∀ i, f i ≤ t)

private lemma mem_gsUfin {t : ℕ} (f : Fin 20 →₀ ℕ) :
    f ∈ gsUfin t ↔ (∀ i : Fin 20, f i ≤ t) ∧ ∑ i : Fin 20, f i = 9 * t := by
  simp [gsUfin, Finset.mem_finsuppAntidiag, and_comm]

private def gsMfin (t : ℕ) : Finset (Fin 20 →₀ ℕ) :=
  (gsUfin t).filter (fun f => ∀ H ∈ gsHyperplanes, ∑ i ∈ H, f i ≤ 8 * t)

private lemma gsBases_M_card (t : ℕ) : ehrhartCount gsBases t = (gsMfin t).card := by
  have hRank_univ : matroidRank gsBases Finset.univ = 9 := gsBases_rank_univ
  have hRank_single : ∀ i : Fin 20, matroidRank gsBases {i} ≤ 1 := by
    intro i
    apply Finset.sup_le
    intro b _
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have hRank_H : ∀ H ∈ gsHyperplanes, matroidRank gsBases H ≤ 8 := by
    intro H hH
    have hHc : H.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
    apply Finset.sup_le
    intro b hb
    have hbc : b.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    have hle : (H ∩ b).card ≤ 9 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hHc
    by_contra hgt
    have h9 : (H ∩ b).card = 9 := by omega
    have heq1 : H ∩ b = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : H ∩ b = b := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact (Finset.mem_filter.mp hb).2 ((heq1.symm.trans heq2) ▸ hH)
  let eM : {x : Fin 20 → ℕ //
      (∑ i : Fin 20, x i = matroidRank gsBases Finset.univ * t) ∧
      (∀ S : Finset (Fin 20), ∑ i ∈ S, x i ≤ matroidRank gsBases S * t)} ≃
      {f : Fin 20 →₀ ℕ // f ∈ gsMfin t} :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm fun x => by
      simp only [gsMfin, Finset.mem_filter, mem_gsUfin, equivFun_symm_apply, hRank_univ]
      constructor
      · rintro ⟨hsum, hS⟩
        refine ⟨⟨fun i => ?_, hsum⟩, fun H hH => ?_⟩
        · have hi := hS {i}
          simp only [Finset.sum_singleton] at hi
          exact hi.trans ((Nat.mul_le_mul_right t (hRank_single i)).trans_eq (one_mul t))
        · exact (hS H).trans (Nat.mul_le_mul_right t (hRank_H H hH))
      · rintro ⟨⟨hle, hsum⟩, hH⟩
        refine ⟨hsum, fun S => ?_⟩
        by_cases hSH : S ∈ gsHyperplanes
        · have h8 : 8 ≤ matroidRank gsBases S := by
            have hSc : S.card = 9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSH).1).2
            obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hcomp : (Finset.univ \ S).Nonempty := by
              have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
              rw [Finset.card_univ, Fintype.card_fin, hSc] at this
              exact Finset.card_pos.mp (by omega)
            obtain ⟨y, hy⟩ := hcomp
            have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
            let b := insert y (S.erase x₀)
            have hbc : b.card = 9 := by
              rw [Finset.card_insert_of_notMem (fun h => hyS (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hx₀, hSc]
            have hbne : b ≠ S := fun heq => hyS (heq ▸ Finset.mem_insert_self _ _)
            have hsub8 : S.erase x₀ ⊆ b ∩ S := fun u hu =>
              Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu, Finset.mem_of_mem_erase hu⟩
            have h8b : 8 ≤ (b ∩ S).card := by
              have := Finset.card_le_card hsub8
              rw [Finset.card_erase_of_mem hx₀, hSc] at this
              omega
            have hb : b ∈ gsBases := gs_not_hyperplane_of_inter_eight hSH hbc hbne h8b
            rw [Finset.inter_comm] at h8b
            exact h8b.trans (Finset.le_sup (f := fun b' => (S ∩ b').card) hb)
          exact (hH S hSH).trans (Nat.mul_le_mul_right t h8)
        · have hmin := gsBases_rank_nonH S hSH
          have h1 : ∑ i ∈ S, x i ≤ S.card * t := by
            calc
              ∑ i ∈ S, x i ≤ ∑ _i ∈ S, t := Finset.sum_le_sum fun i _ => hle i
              _ = S.card * t := by simp
          have h2 : ∑ i ∈ S, x i ≤ 9 * t := by
            rw [← hsum]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have h3 : ∑ i ∈ S, x i ≤ min S.card 9 * t := by
            by_cases hle9 : S.card ≤ 9
            · rw [min_eq_left hle9]; exact h1
            · rw [min_eq_right (by omega)]; exact h2
          exact h3.trans (Nat.mul_le_mul_right t hmin)
  rw [ehrhartCount, Nat.card_congr eM, Nat.card_eq_fintype_card, Fintype.card_coe]

set_option maxRecDepth 2000 in
private lemma gsBases_ehrhart (t : ℕ) :
    (ehrhartCount gsBases t : ℚ) = ferroniPoly.eval (t : ℚ) := by
  let Ufin : Finset (Fin 20 →₀ ℕ) := gsUfin t
  have hUfin_mem : ∀ f : Fin 20 →₀ ℕ,
      f ∈ Ufin ↔ (∀ i : Fin 20, f i ≤ t) ∧ ∑ i : Fin 20, f i = 9 * t := mem_gsUfin
  let Mfin : Finset (Fin 20 →₀ ℕ) := gsMfin t
  let Cut : Finset (Fin 20) → Finset (Fin 20 →₀ ℕ) := fun H =>
    Ufin.filter (fun f => 8 * t < ∑ i ∈ H, f i)
  have hU_card : (Ufin.card : ℚ) = uniformEhrhart920.eval (t : ℚ) := by
    rw [← uniform920_count_eq t]
    apply congrArg Nat.cast
    let eU : {x : Fin 20 → ℕ // (∀ i : Fin 20, x i ≤ t) ∧ ∑ i : Fin 20, x i = 9 * t} ≃
        {f : Fin 20 →₀ ℕ // f ∈ Ufin} :=
      Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm fun x => by
        simp [hUfin_mem]
    rw [Nat.card_congr eU, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hM_card : ehrhartCount gsBases t = Mfin.card := gsBases_M_card t
  have hCut_disj : Set.PairwiseDisjoint (gsHyperplanes : Set (Finset (Fin 20))) Cut := by
    intro H₁ hH₁ H₂ hH₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨hfU, hgt1⟩ := Finset.mem_filter.mp hf1
    obtain ⟨_, hgt2⟩ := Finset.mem_filter.mp hf2
    obtain ⟨hfle, hfsum⟩ := (hUfin_mem f).mp hfU
    have hinc : (∑ i ∈ H₁, f i) + (∑ i ∈ H₂, f i) =
        (∑ i ∈ H₁ ∪ H₂, f i) + (∑ i ∈ H₁ ∩ H₂, f i) :=
      (Finset.sum_union_inter (s₁ := H₁) (s₂ := H₂) (f := fun i => f i)).symm
    have hu : ∑ i ∈ H₁ ∪ H₂, f i ≤ 9 * t := by
      rw [← hfsum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hi : ∑ i ∈ H₁ ∩ H₂, f i ≤ 7 * t := by
      have h7 := gsHyperplanes_inter_le H₁ hH₁ H₂ hH₂ hne
      calc
        ∑ i ∈ H₁ ∩ H₂, f i ≤ ∑ _i ∈ H₁ ∩ H₂, t := Finset.sum_le_sum fun i _ => hfle i
        _ = (H₁ ∩ H₂).card * t := by simp
        _ ≤ 7 * t := Nat.mul_le_mul_right t h7
    omega
  have hU_part : Ufin = Mfin ∪ gsHyperplanes.biUnion Cut := by
    ext f
    simp only [Finset.mem_union, Mfin, gsMfin, Finset.mem_filter, Finset.mem_biUnion, Cut]
    constructor
    · intro hf
      by_cases hall : ∀ H ∈ gsHyperplanes, ∑ i ∈ H, f i ≤ 8 * t
      · exact Or.inl ⟨hf, hall⟩
      · push Not at hall
        obtain ⟨H, hH, hgt⟩ := hall
        exact Or.inr ⟨H, hH, hf, hgt⟩
    · rintro (⟨hf, _⟩ | ⟨_, _, hf, _⟩) <;> exact hf
  have hM_disj : Disjoint Mfin (gsHyperplanes.biUnion Cut) := by
    rw [Finset.disjoint_left]
    intro f hfM hfC
    obtain ⟨_, hall⟩ := Finset.mem_filter.mp (show f ∈ gsMfin t from hfM)
    rw [Finset.mem_biUnion] at hfC
    obtain ⟨H, hH, hfCut⟩ := hfC
    have hgt := (Finset.mem_filter.mp hfCut).2
    have hle := hall H hH
    omega
  have hCut_card : ∀ H ∈ gsHyperplanes,
      ((Cut H).card : ℚ) = (minimalEhrhartPoly 9 20).eval ((t : ℚ) - 1) := fun H hH =>
    gsBases_cut_card t H (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
  have hcard_eq_nat : Ufin.card = Mfin.card + ∑ H ∈ gsHyperplanes, (Cut H).card := by
    rw [hU_part, Finset.card_union_of_disjoint hM_disj, Finset.card_biUnion hCut_disj]
  have hcard_eq_Q : (Ufin.card : ℚ) =
      (Mfin.card : ℚ) + ∑ H ∈ gsHyperplanes, ((Cut H).card : ℚ) := by
    exact_mod_cast hcard_eq_nat
  have hsumCut : ∑ H ∈ gsHyperplanes, ((Cut H).card : ℚ) =
      ((8398 : ℕ) : ℚ) * (minimalEhrhartPoly 9 20).eval ((t : ℚ) - 1) := by
    rw [Finset.sum_congr rfl hCut_card, Finset.sum_const, gsHyperplanes_card, nsmul_eq_mul]
  rw [hM_card]
  unfold ferroniPoly
  rw [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  linarith [hU_card, hcard_eq_Q, hsumCut]

private lemma ferroni_counterexample :
    ∃ (B : Finset (Finset (Fin 20))) (E : Polynomial ℚ),
      IsMatroidBases B ∧
      IsConnectedMatroid B ∧
      matroidRank B Finset.univ = 9 ∧
      (∀ t : ℕ, (ehrhartCount B t : ℚ) = E.eval (t : ℚ)) ∧
      E.coeff 2 < 0 ∧
      E.coeff 2 < (minimalEhrhartPoly 9 20).coeff 2 := by
  have hneg : ferroniPoly.coeff 2 < 0 := by rw [ferroniPoly_coeff_two]; norm_num
  have hpos : 0 < (minimalEhrhartPoly 9 20).coeff 2 :=
    minimalEhrhartPoly_coeff_pos 9 20 (by omega) (by omega) 2 (by omega)
  exact ⟨gsBases, ferroniPoly, gsBases_isMatroid, gsBases_isConnected, gsBases_rank_univ,
    gsBases_ehrhart, hneg, hneg.trans hpos⟩

/-! ### Part 7: Disproof of Conjecture 1 (`h*`-real-rootedness) via Fu's `M(4, 561, 600)` -/

private lemma laguerre_poly_real (c : ℝ) (r : Multiset ℝ) (x : ℝ) :
    let P : Polynomial ℝ := Polynomial.C c * (r.map (fun a => Polynomial.X - Polynomial.C a)).prod
    0 ≤ (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x := by
  induction r using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    let Q : Polynomial ℝ := Polynomial.C c * (s.map (fun b => Polynomial.X - Polynomial.C b)).prod
    let P : Polynomial ℝ :=
      Polynomial.C c * ((a ::ₘ s).map (fun b => Polynomial.X - Polynomial.C b)).prod
    have hPQ : P = (Polynomial.X - Polynomial.C a) * Q := by
      dsimp only [P, Q]
      rw [Multiset.map_cons, Multiset.prod_cons]
      ring
    have hP1 : P.derivative = Q + (Polynomial.X - Polynomial.C a) * Q.derivative := by
      rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have hP2 : P.derivative.derivative =
        2 * Q.derivative + (Polynomial.X - Polynomial.C a) * Q.derivative.derivative := by
      rw [hP1]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      ring
    have hstep :
        (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x =
          (Q.eval x) ^ 2 + (x - a) ^ 2 *
            ((Q.derivative.eval x) ^ 2 - Q.eval x * Q.derivative.derivative.eval x) := by
      rw [hP2, hP1, hPQ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
      ring
    change 0 ≤ (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x
    rw [hstep]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

private lemma laguerre_of_isRealRooted {p : Polynomial ℚ} (hp : IsRealRooted p) (x : ℝ) :
    let P := p.map (algebraMap ℚ ℝ)
    0 ≤ (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x := by
  obtain ⟨c, r, hcr⟩ := hp
  change 0 ≤ ((p.map (algebraMap ℚ ℝ)).derivative.eval x) ^ 2 -
    (p.map (algebraMap ℚ ℝ)).eval x * (p.map (algebraMap ℚ ℝ)).derivative.derivative.eval x
  rw [hcr]
  exact laguerre_poly_real c r x

private lemma chu_vandermonde_conv :
    ∀ (A B c d N : ℕ), c ≤ A → d ≤ B →
      ∑ u ∈ Finset.range N, (N - 1 - u + c).choose A * (u + d).choose B =
        (N + c + d).choose (A + B + 1)
  | 0, B, c, d, N, hc, hd => by
    have hc0 : c = 0 := by omega
    subst hc0
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ N ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, one_mul] at ih ⊢
      rw [ih, show N + 1 + 0 + d = (N + d) + 1 by omega,
        show N + 0 + d = N + d by omega,
        show 0 + B + 1 = B + 1 by omega, Nat.choose_succ_succ, add_comm]
  | A + 1, B, c, d, N, hc, hd => by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ N ihN =>
      rw [Finset.sum_range_succ]
      have hlast : (N + 1 - 1 - N + c).choose (A + 1) = c.choose (A + 1) := by
        congr 1; omega
      rw [hlast]
      have hsplit : ∑ u ∈ Finset.range N, (N + 1 - 1 - u + c).choose (A + 1) * (u + d).choose B =
          (∑ u ∈ Finset.range N, (N - 1 - u + c).choose (A + 1) * (u + d).choose B) +
          (∑ u ∈ Finset.range N, (N - 1 - u + c).choose A * (u + d).choose B) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_range] at hu
        rw [show N + 1 - 1 - u + c = (N - 1 - u + c) + 1 by omega,
          Nat.choose_succ_succ, add_mul, add_comm]
      rw [hsplit, ihN]
      have hsec :
          (∑ u ∈ Finset.range N, (N - 1 - u + c).choose A * (u + d).choose B) +
            c.choose (A + 1) * (N + d).choose B = (N + c + d).choose (A + B + 1) := by
        by_cases hcA : c ≤ A
        · rw [Nat.choose_eq_zero_of_lt (by omega : c < A + 1), zero_mul, add_zero]
          exact chu_vandermonde_conv A B c d N hcA hd
        · have hceq : c = A + 1 := by omega
          subst hceq
          have hsum_full :
              ∑ u ∈ Finset.range (N + 1), (N + 1 - 1 - u + A).choose A * (u + d).choose B =
                (N + 1 + A + d).choose (A + B + 1) :=
            chu_vandermonde_conv A B A d (N + 1) (le_refl A) hd
          rw [Finset.sum_range_succ] at hsum_full
          have hcongr : ∑ u ∈ Finset.range N, (N - 1 - u + (A + 1)).choose A * (u + d).choose B =
              ∑ u ∈ Finset.range N, (N + 1 - 1 - u + A).choose A * (u + d).choose B := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.mem_range] at hu
            rw [show N - 1 - u + (A + 1) = N + 1 - 1 - u + A by omega]
          rw [hcongr, Nat.choose_self, one_mul]
          have hl : (N + 1 - 1 - N + A).choose A = 1 := by
            rw [show N + 1 - 1 - N + A = A by omega, Nat.choose_self]
          rw [hl, one_mul] at hsum_full
          rw [hsum_full]
          congr 1; omega
      rw [add_assoc, hsec, show N + 1 + c + d = (N + c + d) + 1 by omega,
        show A + 1 + B + 1 = (A + B + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]

private lemma vandermonde_range (a b n : ℕ) :
    (a + b).choose n = ∑ r ∈ Finset.range (n + 1), a.choose r * b.choose (n - r) := by
  rw [Nat.add_choose_eq]
  symm
  apply Finset.sum_nbij (fun r => (r, n - r))
  · intro r hr
    rw [Finset.mem_range] at hr
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · intro r₁ _ r₂ _ h
    exact (Prod.mk.inj h).1
  · intro x hx
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_coe.mp hx)
    refine ⟨x.1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    exact Prod.ext rfl (by dsimp; omega)
  · intro r _
    rfl

private lemma choose_mul_assoc_nat (t q r : ℕ) :
    (t + q).choose q * t.choose r = (t + q).choose (q + r) * (q + r).choose q := by
  have h1 := Nat.choose_mul (n := t + q) (k := q + r) (s := q) (by omega)
  rw [show t + q - q = t by omega, show q + r - q = r by omega] at h1
  linarith

private lemma choose_mul_choose_hstar (p q t : ℕ) :
    (t + p).choose p * (t + q).choose q =
      ∑ k ∈ Finset.range (p + 1), p.choose k * q.choose k * (t + p + q - k).choose (p + q) := by
  have h1 : (t + p).choose p * (t + q).choose q =
      ∑ r ∈ Finset.range (p + 1),
        (t + q).choose (q + r) * (q + r).choose q * p.choose r := by
    rw [vandermonde_range t p p, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hsym : p.choose (p - r) = p.choose r := Nat.choose_symm (by omega)
    rw [hsym, show t.choose r * p.choose r * (t + q).choose q =
      ((t + q).choose q * t.choose r) * p.choose r by ring, choose_mul_assoc_nat]
  have h2 : ∀ r ∈ Finset.range (p + 1),
      (q + r).choose q = ∑ k ∈ Finset.range (p + 1), q.choose k * r.choose k := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [add_comm q r, vandermonde_range r q q]
    have hrange1 : ∑ k ∈ Finset.range (q + 1), r.choose k * q.choose (q - k) =
        ∑ k ∈ Finset.range (min q p + 1), q.choose k * r.choose k := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : min q p + 1 ≤ q + 1))]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Nat.choose_symm (by omega), mul_comm]
      · intro k hk1 hk2
        rw [Finset.mem_range] at hk1 hk2
        rw [Nat.choose_eq_zero_of_lt (by omega : r < k), zero_mul]
    have hrange2 : ∑ k ∈ Finset.range (p + 1), q.choose k * r.choose k =
        ∑ k ∈ Finset.range (min q p + 1), q.choose k * r.choose k := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : min q p + 1 ≤ p + 1))]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1 hk2
      rw [Nat.choose_eq_zero_of_lt (by omega : q < k), zero_mul]
    rw [hrange1, hrange2]
  rw [h1]
  have h3 : ∑ r ∈ Finset.range (p + 1), (t + q).choose (q + r) * (q + r).choose q * p.choose r =
      ∑ k ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (p + 1),
        (t + q).choose (q + r) * (q.choose k * r.choose k) * p.choose r := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    rw [h2 r hr, Finset.mul_sum, Finset.sum_mul]
  rw [h3]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hinner : ∑ r ∈ Finset.range (p + 1),
        (t + q).choose (q + r) * (q.choose k * r.choose k) * p.choose r =
      p.choose k * q.choose k *
        ∑ s ∈ Finset.range (p - k + 1), (t + q).choose (q + k + s) * (p - k).choose (p - k - s) := by
    have hzero : ∑ r ∈ Finset.range (p + 1),
          (t + q).choose (q + r) * (q.choose k * r.choose k) * p.choose r =
        ∑ r ∈ Finset.Ico k (p + 1),
          (t + q).choose (q + r) * (q.choose k * r.choose k) * p.choose r := by
      symm
      apply Finset.sum_subset (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
      intro r hr1 hr2
      rw [Finset.mem_range] at hr1
      rw [Finset.mem_Ico] at hr2
      have hlt : r < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero, zero_mul]
    rw [hzero, Finset.mul_sum]
    symm
    apply Finset.sum_nbij (fun s => k + s)
    · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Ico.mpr (by omega)
    · intro s₁ _ s₂ _ h; dsimp at h; omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Ico] at hr
      exact ⟨r - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro s hs
      rw [Finset.mem_range] at hs
      have hcm := Nat.choose_mul (n := p) (k := k + s) (s := k) (by omega)
      rw [show k + s - k = s by omega] at hcm
      have hsym : (p - k).choose (p - k - s) = (p - k).choose s := Nat.choose_symm (by omega)
      rw [hsym, show q + (k + s) = q + k + s by omega]
      calc
        p.choose k * q.choose k * ((t + q).choose (q + k + s) * (p - k).choose s)
            = (t + q).choose (q + k + s) * q.choose k * (p.choose k * (p - k).choose s) := by ring
        _ = (t + q).choose (q + k + s) * q.choose k * (p.choose (k + s) * (k + s).choose k) := by
              rw [hcm]
        _ = (t + q).choose (q + k + s) * (q.choose k * (k + s).choose k) * p.choose (k + s) := by
              ring
  rw [hinner]
  congr 1
  have hvan := vandermonde_range (t + q) (p - k) (p + q)
  rw [show t + q + (p - k) = t + p + q - k by omega] at hvan
  rw [hvan]
  symm
  have hsub : ∑ r ∈ Finset.range (p + q + 1), (t + q).choose r * (p - k).choose (p + q - r) =
      ∑ r ∈ Finset.Ico (q + k) (p + q + 1), (t + q).choose r * (p - k).choose (p + q - r) := by
    symm
    apply Finset.sum_subset (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
    intro r hr1 hr2
    rw [Finset.mem_range] at hr1
    rw [Finset.mem_Ico] at hr2
    rw [Nat.choose_eq_zero_of_lt (by omega : p - k < p + q - r), mul_zero]
  rw [hsub]
  symm
  apply Finset.sum_nbij (fun s => q + k + s)
  · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Ico.mpr (by omega)
  · intro s₁ _ s₂ _ h; dsimp at h; omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_Ico] at hr
    exact ⟨r - (q + k), Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
  · intro s hs; rw [Finset.mem_range] at hs; congr 2; omega

private lemma choose_two_rat (m : ℕ) :
    ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have h' : 2 * ((m + 1).choose 2) = m * (m + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hQ : 2 * (((m + 1).choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast h'
    push_cast at hQ ⊢
    linarith

private lemma choose_three_rat (m : ℕ) :
    ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases m with _ | _ | m
  · simp
  · norm_num [Nat.choose]
  · have h1 := Nat.choose_succ_right_eq (m + 2) 2
    have h2 := choose_two_rat (m + 2)
    have h1Q : (((m + 2).choose 3 : ℕ) : ℚ) * 3 = (((m + 2).choose 2 : ℕ) : ℚ) * (m : ℚ) := by
      have : m + 2 - 2 = m := by omega
      rw [this] at h1
      exact_mod_cast h1
    rw [h2] at h1Q
    push_cast at h1Q ⊢
    linarith

private lemma cut4_poly_identities (v : ℕ) :
    (((2 * v + 5).choose 0 : ℕ) : ℚ) = ((v.choose 0 : ℕ) : ℚ) ∧
    (((2 * v + 5).choose 1 : ℕ) : ℚ) = 5 * (((v + 1).choose 1 : ℕ) : ℚ) - 3 * ((v.choose 1 : ℕ) : ℚ) ∧
    (((2 * v + 5).choose 2 : ℕ) : ℚ) =
      10 * (((v + 2).choose 2 : ℕ) : ℚ) - 9 * (((v + 1).choose 2 : ℕ) : ℚ) +
        3 * ((v.choose 2 : ℕ) : ℚ) ∧
    (((2 * v + 5).choose 3 : ℕ) : ℚ) =
      10 * (((v + 3).choose 3 : ℕ) : ℚ) - 5 * (((v + 2).choose 3 : ℕ) : ℚ) +
        4 * (((v + 1).choose 3 : ℕ) : ℚ) - ((v.choose 3 : ℕ) : ℚ) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [Nat.choose_one_right]; push_cast; ring
  · rw [choose_two_rat, choose_two_rat, choose_two_rat, choose_two_rat]; push_cast; ring
  · rw [choose_three_rat, choose_three_rat, choose_three_rat, choose_three_rat, choose_three_rat]
    push_cast; ring

private lemma cut4_hstar_identity (m : ℕ) (hm : 2 ≤ m) (t : ℕ) :
    (∑ u ∈ Finset.range t,
      (((2 * t - u + 3).choose 3 * (u + m - 1).choose (m - 1) : ℕ) : ℚ)) =
    10 * (((t + m + 2).choose (m + 3) : ℕ) : ℚ) +
    ((5 + 10 * (m - 1) : ℕ) : ℚ) * (((t + m + 1).choose (m + 3) : ℕ) : ℚ) +
    (((m - 1) + 5 * (m - 1).choose 2 : ℕ) : ℚ) * (((t + m).choose (m + 3) : ℕ) : ℚ) +
    (((m - 1).choose 3 : ℕ) : ℚ) * (((t + m - 1).choose (m + 3) : ℕ) : ℚ) := by
  have hconv : ∀ (j r : ℕ), j ≤ 3 → r ≤ 3 - j →
      ∑ u ∈ Finset.range t,
        (((t - 1 - u + (3 - j - r)).choose (3 - j) *
          (u + (m - 1)).choose (m - 1 + j) : ℕ) : ℚ) =
      (((t + m + 2 - j - r).choose (m + 3) : ℕ) : ℚ) := by
    intro j r hj hr
    have hnat := chu_vandermonde_conv (3 - j) (m - 1 + j) (3 - j - r) (m - 1) t
      (by omega) (by omega)
    rw [show t + (3 - j - r) + (m - 1) = t + m + 2 - j - r by omega,
      show 3 - j + (m - 1 + j) + 1 = m + 3 by omega] at hnat
    exact_mod_cast hnat
  have hterm : ∀ u ∈ Finset.range t,
      (((2 * t - u + 3).choose 3 * (u + m - 1).choose (m - 1) : ℕ) : ℚ) =
      ∑ j ∈ Finset.range 4,
        (((m - 1 + j).choose j : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose (3 - j) : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + j) : ℕ) : ℚ)) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have h2t : 2 * t - u + 3 = (2 * (t - 1 - u) + 5) + u := by omega
    rw [h2t, vandermonde_range (2 * (t - 1 - u) + 5) u 3, Finset.sum_mul, Nat.cast_sum]
    rw [show (3 + 1 : ℕ) = 4 by rfl]
    rw [← Finset.sum_range_reflect (fun j =>
      (((2 * (t - 1 - u) + 5).choose j * u.choose (3 - j) * (u + m - 1).choose (m - 1) : ℕ) : ℚ)) 4]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show 4 - 1 - j = 3 - j by omega, show 3 - (3 - j) = j by omega]
    have hmul : u.choose j * (u + m - 1).choose (m - 1) =
        (m - 1 + j).choose j * (u + (m - 1)).choose (m - 1 + j) := by
      rw [show u + m - 1 = u + (m - 1) by omega]
      have h' := Nat.choose_mul (n := u + (m - 1)) (k := m - 1 + j) (s := m - 1) (by omega)
      rw [show u + (m - 1) - (m - 1) = u by omega, show m - 1 + j - (m - 1) = j by omega] at h'
      have hsym : (m - 1 + j).choose (m - 1) = (m - 1 + j).choose j := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ m - 1 + j)]; congr 1; omega
      rw [hsym] at h'
      linarith
    have hmulQ : ((u.choose j : ℕ) : ℚ) * (((u + m - 1).choose (m - 1) : ℕ) : ℚ) =
        (((m - 1 + j).choose j : ℕ) : ℚ) * (((u + (m - 1)).choose (m - 1 + j) : ℕ) : ℚ) := by
      exact_mod_cast hmul
    push_cast
    linear_combination (((2 * (t - 1 - u) + 5).choose (3 - j) : ℕ) : ℚ) * hmulQ
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hsum0 : ∑ u ∈ Finset.range t,
        (((m - 1 + 0).choose 0 : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose 3 : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + 0) : ℕ) : ℚ)) =
      10 * (((t + m + 2).choose (m + 3) : ℕ) : ℚ) -
      5 * (((t + m + 1).choose (m + 3) : ℕ) : ℚ) +
      4 * (((t + m).choose (m + 3) : ℕ) : ℚ) -
      (((t + m - 1).choose (m + 3) : ℕ) : ℚ) := by
    have h0 := hconv 0 0 (by omega) (by omega)
    have h1 := hconv 0 1 (by omega) (by omega)
    have h2 := hconv 0 2 (by omega) (by omega)
    have h3 := hconv 0 3 (by omega) (by omega)
    have hrew : ∀ u ∈ Finset.range t,
        (((m - 1 + 0).choose 0 : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose 3 : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + 0) : ℕ) : ℚ)) =
        10 * ((((t - 1 - u + 3).choose 3 * (u + (m - 1)).choose (m - 1) : ℕ) : ℚ)) -
        5 * ((((t - 1 - u + 2).choose 3 * (u + (m - 1)).choose (m - 1) : ℕ) : ℚ)) +
        4 * ((((t - 1 - u + 1).choose 3 * (u + (m - 1)).choose (m - 1) : ℕ) : ℚ)) -
        ((((t - 1 - u + 0).choose 3 * (u + (m - 1)).choose (m - 1) : ℕ) : ℚ)) := by
      intro u _
      have hi := (cut4_poly_identities (t - 1 - u)).2.2.2
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_mul]
      rw [hi]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Nat.sub_zero, add_zero] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [show t + m + 2 - 1 = t + m + 1 by omega,
      show t + m + 2 - 2 = t + m by omega,
      show t + m + 2 - 3 = t + m - 1 by omega]
  have hsum1 : ∑ u ∈ Finset.range t,
        (((m - 1 + 1).choose 1 : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose 2 : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + 1) : ℕ) : ℚ)) =
      (((m - 1 + 1).choose 1 : ℕ) : ℚ) *
        (10 * (((t + m + 1).choose (m + 3) : ℕ) : ℚ) -
          9 * (((t + m).choose (m + 3) : ℕ) : ℚ) +
          3 * (((t + m - 1).choose (m + 3) : ℕ) : ℚ)) := by
    have h0 := hconv 1 0 (by omega) (by omega)
    have h1 := hconv 1 1 (by omega) (by omega)
    have h2 := hconv 1 2 (by omega) (by omega)
    rw [← Finset.mul_sum]
    congr 1
    have hrew : ∀ u ∈ Finset.range t,
        (((2 * (t - 1 - u) + 5).choose 2 : ℕ) : ℚ) *
          (((u + (m - 1)).choose (m - 1 + 1) : ℕ) : ℚ) =
        10 * ((((t - 1 - u + 2).choose 2 * (u + (m - 1)).choose (m - 1 + 1) : ℕ) : ℚ)) -
        9 * ((((t - 1 - u + 1).choose 2 * (u + (m - 1)).choose (m - 1 + 1) : ℕ) : ℚ)) +
        3 * ((((t - 1 - u + 0).choose 2 * (u + (m - 1)).choose (m - 1 + 1) : ℕ) : ℚ)) := by
      intro u _
      have hi := (cut4_poly_identities (t - 1 - u)).2.2.1
      simp only [add_zero, Nat.cast_mul]
      rw [hi]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Nat.reduceSub, Nat.sub_zero] at h0 h1 h2
    rw [h0, h1, h2]
    rw [show t + m + 2 - 1 - 1 = t + m by omega,
      show t + m + 2 - 1 - 2 = t + m - 1 by omega,
      show t + m + 2 - 1 = t + m + 1 by omega]
  have hsum2 : ∑ u ∈ Finset.range t,
        (((m - 1 + 2).choose 2 : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose 1 : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + 2) : ℕ) : ℚ)) =
      (((m - 1 + 2).choose 2 : ℕ) : ℚ) *
        (5 * (((t + m).choose (m + 3) : ℕ) : ℚ) -
          3 * (((t + m - 1).choose (m + 3) : ℕ) : ℚ)) := by
    have h0 := hconv 2 0 (by omega) (by omega)
    have h1 := hconv 2 1 (by omega) (by omega)
    rw [← Finset.mul_sum]
    congr 1
    have hrew : ∀ u ∈ Finset.range t,
        (((2 * (t - 1 - u) + 5).choose 1 : ℕ) : ℚ) *
          (((u + (m - 1)).choose (m - 1 + 2) : ℕ) : ℚ) =
        5 * ((((t - 1 - u + 1).choose 1 * (u + (m - 1)).choose (m - 1 + 2) : ℕ) : ℚ)) -
        3 * ((((t - 1 - u + 0).choose 1 * (u + (m - 1)).choose (m - 1 + 2) : ℕ) : ℚ)) := by
      intro u _
      have hi := (cut4_poly_identities (t - 1 - u)).2.1
      simp only [add_zero, Nat.cast_mul]
      rw [hi]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Nat.reduceSub, Nat.sub_zero] at h0 h1
    rw [h0, h1]
    rw [show t + m + 2 - 2 - 1 = t + m - 1 by omega,
      show t + m + 2 - 2 = t + m by omega]
  have hsum3 : ∑ u ∈ Finset.range t,
        (((m - 1 + 3).choose 3 : ℕ) : ℚ) *
          ((((2 * (t - 1 - u) + 5).choose 0 : ℕ) : ℚ) *
            (((u + (m - 1)).choose (m - 1 + 3) : ℕ) : ℚ)) =
      (((m - 1 + 3).choose 3 : ℕ) : ℚ) * (((t + m - 1).choose (m + 3) : ℕ) : ℚ) := by
    have h0 := hconv 3 0 (by omega) (by omega)
    rw [← Finset.mul_sum]
    congr 1
    simp only [Nat.reduceSub, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      add_zero] at h0 ⊢
    rw [show t + m + 2 - 3 = t + m - 1 by omega] at h0
    simpa [Nat.cast_mul] using h0
  simp only [Nat.reduceSub, Nat.sub_zero] at hsum0 hsum1 hsum2 hsum3 ⊢
  rw [hsum0, hsum1, hsum2, hsum3]
  -- Algebraic simplification of the 4 binomial coefficients in m
  have hm1 : (((m - 1 + 1).choose 1 : ℕ) : ℚ) = ((m - 1 : ℕ) : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have hm2 : (((m - 1 + 2).choose 2 : ℕ) : ℚ) =
      (((m - 1).choose 2 : ℕ) : ℚ) + 2 * ((m - 1 : ℕ) : ℚ) + 1 := by
    have h1 : (m - 1 + 2).choose 2 = (m - 1 + 1).choose 1 + (m - 1 + 1).choose 2 :=
      Nat.choose_succ_succ (m - 1 + 1) 1
    have h2 : (m - 1 + 1).choose 2 = (m - 1).choose 1 + (m - 1).choose 2 :=
      Nat.choose_succ_succ (m - 1) 1
    have h3 : (m - 1 + 2).choose 2 = (m - 1).choose 2 + 2 * (m - 1) + 1 := by
      simp only [Nat.choose_one_right] at h1 h2; omega
    exact_mod_cast h3
  have hm3 : (((m - 1 + 3).choose 3 : ℕ) : ℚ) =
      (((m - 1).choose 3 : ℕ) : ℚ) + 3 * (((m - 1).choose 2 : ℕ) : ℚ) +
        3 * ((m - 1 : ℕ) : ℚ) + 1 := by
    have h1 : (m - 1 + 3).choose 3 = (m - 1 + 2).choose 2 + (m - 1 + 2).choose 3 :=
      Nat.choose_succ_succ (m - 1 + 2) 2
    have h2 : (m - 1 + 2).choose 3 = (m - 1 + 1).choose 2 + (m - 1 + 1).choose 3 :=
      Nat.choose_succ_succ (m - 1 + 1) 2
    have h3 : (m - 1 + 1).choose 3 = (m - 1).choose 2 + (m - 1).choose 3 :=
      Nat.choose_succ_succ (m - 1) 2
    have h4 : (m - 1 + 2).choose 2 = (m - 1 + 1).choose 1 + (m - 1 + 1).choose 2 :=
      Nat.choose_succ_succ (m - 1 + 1) 1
    have h5 : (m - 1 + 1).choose 2 = (m - 1).choose 1 + (m - 1).choose 2 :=
      Nat.choose_succ_succ (m - 1) 1
    have htot : (m - 1 + 3).choose 3 =
        (m - 1).choose 3 + 3 * (m - 1).choose 2 + 3 * (m - 1) + 1 := by
      simp only [Nat.choose_one_right] at h4 h5; omega
    exact_mod_cast htot
  rw [hm1, hm2, hm3]
  push_cast
  ring

private def clsOf (a b c : ℕ) (i : Fin (a + b + c)) : Fin 3 :=
  if i.val < a then 0 else if i.val < a + b then 1 else 2

private def rank2Bases (a b c : ℕ) : Finset (Finset (Fin (a + b + c))) :=
  Finset.univ.filter (fun S => S.card = 2 ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → clsOf a b c i ≠ clsOf a b c j)

private lemma rank2Bases_isMatroid (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsMatroidBases (rank2Bases a b c) := by
  have h01 : ({⟨0, by omega⟩, ⟨a, by omega⟩} : Finset (Fin (a + b + c))) ∈ rank2Bases a b c := by
    rw [rank2Bases, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_pair]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Finset.mem_singleton.mp hj']
        dsimp [clsOf]
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        decide
      · rw [Finset.mem_singleton.mp hi']
        dsimp [clsOf]
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        decide
      · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
        exact absurd rfl hij
  refine ⟨⟨_, h01⟩, ?_⟩
  intro b₁ hb₁ b₂ hb₂ x hx
  obtain ⟨_, hb₁c, hb₁cl⟩ := Finset.mem_filter.mp hb₁
  obtain ⟨_, hb₂c, hb₂cl⟩ := Finset.mem_filter.mp hb₂
  obtain ⟨hxb₁, hxb₂⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨u₁, u₂, hu12, rfl⟩ := Finset.card_eq_two.mp hb₁c
  obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hb₂c
  have hv_cl : clsOf a b c v₁ ≠ clsOf a b c v₂ :=
    hb₂cl v₁ (by simp) v₂ (by simp) hv12
  have hex : ∀ w : Fin (a + b + c),
      (w = u₂ ∧ x = u₁) ∨ (w = u₁ ∧ x = u₂) →
      ∃ y ∈ ({v₁, v₂} : Finset (Fin (a + b + c))) \ {u₁, u₂},
        insert y (({u₁, u₂} : Finset (Fin (a + b + c))).erase x) ∈ rank2Bases a b c := by
    intro w hw
    have herase : ({u₁, u₂} : Finset (Fin (a + b + c))).erase x = {w} := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.erase_insert (by simp [hu12])]
      · rw [Finset.pair_comm, Finset.erase_insert (by simp [hu12.symm])]
    rw [herase]
    have hchoose : ∃ y ∈ ({v₁, v₂} : Finset (Fin (a + b + c))), clsOf a b c y ≠ clsOf a b c w := by
      by_cases h1 : clsOf a b c v₁ = clsOf a b c w
      · exact ⟨v₂, by simp, fun h2 => hv_cl (h1.trans h2.symm)⟩
      · exact ⟨v₁, by simp, h1⟩
    obtain ⟨y, hyv, hycl⟩ := hchoose
    have hyw : y ≠ w := fun h => hycl (h ▸ rfl)
    have hyx : y ≠ x := fun h => hxb₂ (h ▸ hyv)
    have hyb₁ : y ∉ ({u₁, u₂} : Finset (Fin (a + b + c))) := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hyx, hyw]
    refine ⟨y, Finset.mem_sdiff.mpr ⟨hyv, hyb₁⟩, ?_⟩
    rw [rank2Bases, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.card_pair hyw, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi' <;>
      rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact absurd rfl hij
    · rw [Finset.mem_singleton.mp hj']; exact hycl
    · rw [Finset.mem_singleton.mp hi']; exact hycl.symm
    · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
      exact absurd rfl hij
  rcases Finset.mem_insert.mp hxb₁ with rfl | hx2
  · exact hex u₂ (Or.inl ⟨rfl, rfl⟩)
  · exact hex u₁ (Or.inr ⟨rfl, Finset.mem_singleton.mp hx2⟩)

private lemma rank2Bases_isConnected (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsConnectedMatroid (rank2Bases a b c) := by
  have hrep : ∀ r : Fin 3, ∃ w : Fin (a + b + c), clsOf a b c w = r := by
    intro r
    fin_cases r
    · exact ⟨⟨0, by omega⟩, by dsimp [clsOf]; rw [if_pos (by omega)]⟩
    · exact ⟨⟨a, by omega⟩, by dsimp [clsOf]; rw [if_neg (by omega), if_pos (by omega)]⟩
    · exact ⟨⟨a + b, by omega⟩, by dsimp [clsOf]; rw [if_neg (by omega), if_neg (by omega)]⟩
  have hpair_basis : ∀ u v : Fin (a + b + c), clsOf a b c u ≠ clsOf a b c v →
      ({u, v} : Finset (Fin (a + b + c))) ∈ rank2Bases a b c := by
    intro u v hcl
    have huv : u ≠ v := fun h => hcl (h ▸ rfl)
    rw [rank2Bases, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.card_pair huv, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi' <;>
      rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact absurd rfl hij
    · rw [Finset.mem_singleton.mp hj']; exact hcl
    · rw [Finset.mem_singleton.mp hi']; exact hcl.symm
    · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
      exact absurd rfl hij
  intro i j hij
  by_cases hcl : clsOf a b c i = clsOf a b c j
  · refine ⟨{i, j}, ⟨?_, ?_⟩, by simp, by simp⟩
    · rintro ⟨B, hB, hsub⟩
      have hBcl := (Finset.mem_filter.mp hB).2.2
      exact hBcl i (hsub (by simp)) j (hsub (by simp)) hij hcl
    · intro u hu
      have hother : ∃ r : Fin 3, r ≠ clsOf a b c i := by
        generalize clsOf a b c i = ri
        fin_cases ri
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨r, hr⟩ := hother
      obtain ⟨w, hw⟩ := hrep r
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · refine ⟨{j, w}, hpair_basis j w (by rw [← hcl, hw]; exact hr.symm), ?_⟩
        intro z hz; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.2 with rfl | rfl
        · exact absurd rfl hz.1
        · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hu']
        refine ⟨{i, w}, hpair_basis i w (by rw [hw]; exact hr.symm), ?_⟩
        intro z hz; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.2 with rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hz.1
  · have hthird : ∃ r : Fin 3, r ≠ clsOf a b c i ∧ r ≠ clsOf a b c j := by
      generalize hci : clsOf a b c i = ri
      generalize hcj : clsOf a b c j = rj
      rw [hci, hcj] at hcl
      fin_cases ri <;> fin_cases rj
      · exact absurd rfl hcl
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact absurd rfl hcl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hcl
    obtain ⟨r, hri, hrj⟩ := hthird
    obtain ⟨w, hw⟩ := hrep r
    have hwi : w ≠ i := fun h => hri (hw ▸ h ▸ rfl)
    have hwj : w ≠ j := fun h => hrj (hw ▸ h ▸ rfl)
    refine ⟨{i, j, w}, ⟨?_, ?_⟩, by simp, by simp⟩
    · rintro ⟨B, hB, hsub⟩
      have hcB : B.card = 2 := (Finset.mem_filter.mp hB).2.1
      have hc3 : ({i, j, w} : Finset (Fin (a + b + c))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hwi.symm]), Finset.card_pair hwj.symm]
      have := Finset.card_le_card hsub
      omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · refine ⟨{j, w}, hpair_basis j w (by rw [hw]; exact hrj.symm), ?_⟩
        intro z hz; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.2 with rfl | rfl | rfl
        · exact absurd rfl hz.1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · refine ⟨{i, w}, hpair_basis i w (by rw [hw]; exact hri.symm), ?_⟩
          intro z hz; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hz.1
          · exact Or.inr rfl
        · rw [Finset.mem_singleton.mp hu'']
          refine ⟨{i, j}, hpair_basis i j hcl, ?_⟩
          intro z hz; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hz.1

private lemma rank2Bases_rank_univ (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    matroidRank (rank2Bases a b c) Finset.univ = 2 := by
  obtain ⟨b₀, hb₀⟩ := (rank2Bases_isMatroid a b c ha hb hc).1
  apply le_antisymm
  · apply Finset.sup_le
    intro B hB
    rw [Finset.univ_inter]
    exact le_of_eq (Finset.mem_filter.mp hB).2.1
  · calc
      2 = (Finset.univ ∩ b₀).card := by
        rw [Finset.univ_inter]
        exact ((Finset.mem_filter.mp hb₀).2.1).symm
      _ ≤ matroidRank (rank2Bases a b c) Finset.univ :=
        Finset.le_sup (f := fun B => (Finset.univ ∩ B).card) hb₀

private lemma rank2Bases_ehrhart_eq (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (t : ℕ) :
    (ehrhartCount (rank2Bases a b c) t : ℚ) =
      (∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1),
        (((2 * t - s₁ - s₂ + a - 1).choose (a - 1) *
          (s₁ + b - 1).choose (b - 1) *
          (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ)) -
      (∑ u ∈ Finset.range t,
        (((2 * t - u + a - 1).choose (a - 1) *
          (u + b + c - 1).choose (b + c - 1) : ℕ) : ℚ)) := by
  let B := rank2Bases a b c
  let C₀ : Finset (Fin (a + b + c)) := Finset.univ.filter (fun i => clsOf a b c i = 0)
  let C₁ : Finset (Fin (a + b + c)) := Finset.univ.filter (fun i => clsOf a b c i = 1)
  let C₂ : Finset (Fin (a + b + c)) := Finset.univ.filter (fun i => clsOf a b c i = 2)
  have hC0_card : C₀.card = a := by
    have e : C₀ ≃ Fin a :=
      { toFun := fun x => ⟨x.1.val, by
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp [clsOf] at hx; split_ifs at hx
          · assumption
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)⟩
        invFun := fun y => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [clsOf, y.2]⟩⟩
        left_inv := fun x => Subtype.ext (Fin.ext rfl)
        right_inv := fun y => Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hC1_card : C₁.card = b := by
    have e : C₁ ≃ Fin b :=
      { toFun := fun x => ⟨x.1.val - a, by
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp [clsOf] at hx; split_ifs at hx
          · exact absurd hx (by decide)
          · omega
          · exact absurd hx (by decide)⟩
        invFun := fun y => ⟨⟨a + y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [clsOf]; rw [if_neg (by omega), if_pos (by omega)]⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp [clsOf] at hx; split_ifs at hx
          · exact absurd hx (by decide)
          · dsimp; omega
          · exact absurd hx (by decide)
        right_inv := fun y => Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hC2_card : C₂.card = c := by
    have e : C₂ ≃ Fin c :=
      { toFun := fun x => ⟨x.1.val - (a + b), by
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp [clsOf] at hx; split_ifs at hx
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)
          · omega⟩
        invFun := fun y => ⟨⟨a + b + y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [clsOf]; rw [if_neg (by omega), if_neg (by omega)]⟩⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Fin.ext
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp [clsOf] at hx; split_ifs at hx
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)
          · dsimp; omega
        right_inv := fun y => Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hsum3 : ∀ f : Fin (a + b + c) → ℕ,
      (∑ i ∈ C₀, f i) + (∑ i ∈ C₁, f i) + (∑ i ∈ C₂, f i) = ∑ i : Fin (a + b + c), f i := by
    intro f
    have hd01 : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      exact absurd this (by decide)
    have hd012 : Disjoint (C₀ ∪ C₁) C₂ := by
      rw [Finset.disjoint_left]; intro i h01 h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
      · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
    congr 1
    ext i
    simp only [Finset.mem_union, C₀, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize clsOf a b c i = r
    fin_cases r <;> simp
  have hRank_cls : ∀ r : Fin 3,
      matroidRank B (Finset.univ.filter (fun i => clsOf a b c i = r)) ≤ 1 := by
    intro r
    apply Finset.sup_le
    intro b0 hb0
    have hcl := (Finset.mem_filter.mp hb0).2.2
    by_contra hgt
    have h2 : 2 ≤ (Finset.univ.filter (fun i => clsOf a b c i = r) ∩ b0).card := by omega
    obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPc
    have hu := Finset.mem_inter.mp (hPsub (Finset.mem_insert_self u {v}))
    have hv := Finset.mem_inter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    exact hcl u hu.2 v hv.2 huv ((Finset.mem_filter.mp hu.1).2.trans (Finset.mem_filter.mp hv.1).2.symm)
  have hRank_univ := rank2Bases_rank_univ a b c ha hb hc
  -- Identify the lattice points of t * P(M)
  let Wfin : Finset (Fin (a + b + c) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (a + b + c))).finsuppAntidiag (2 * t)
  have hW_mem : ∀ f : Fin (a + b + c) →₀ ℕ,
      f ∈ Wfin ↔ ∑ i : Fin (a + b + c), f i = 2 * t := by
    intro f; simp [Wfin, Finset.mem_finsuppAntidiag]
  let Qfin : Finset (Fin (a + b + c) →₀ ℕ) :=
    Wfin.filter (fun f => (∑ i ∈ C₁, f i) ≤ t ∧ (∑ i ∈ C₂, f i) ≤ t)
  let Pfin : Finset (Fin (a + b + c) →₀ ℕ) :=
    Qfin.filter (fun f => (∑ i ∈ C₀, f i) ≤ t)
  let Cut0 : Finset (Fin (a + b + c) →₀ ℕ) :=
    Qfin.filter (fun f => t < ∑ i ∈ C₀, f i)
  have hP_card : ehrhartCount B t = Pfin.card := by
    let eP : {x : Fin (a + b + c) → ℕ //
        (∑ i, x i = matroidRank B Finset.univ * t) ∧
        (∀ S, ∑ i ∈ S, x i ≤ matroidRank B S * t)} ≃
        {f : Fin (a + b + c) →₀ ℕ // f ∈ Pfin} :=
      Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm fun x => by
        simp only [Pfin, Qfin, Finset.mem_filter, hW_mem, equivFun_symm_apply]
        constructor
        · rintro ⟨hsum, hS⟩
          rw [hRank_univ] at hsum
          refine ⟨⟨hsum, ?_, ?_⟩, ?_⟩
          · exact (hS C₁).trans ((Nat.mul_le_mul_right t (hRank_cls 1)).trans_eq (one_mul t))
          · exact (hS C₂).trans ((Nat.mul_le_mul_right t (hRank_cls 2)).trans_eq (one_mul t))
          · exact (hS C₀).trans ((Nat.mul_le_mul_right t (hRank_cls 0)).trans_eq (one_mul t))
        · rintro ⟨⟨hsum, h1, h2⟩, h0⟩
          refine ⟨by rw [hRank_univ]; exact hsum, fun S => ?_⟩
          by_cases hS0 : S = ∅
          · subst hS0; simp
          · obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
            by_cases hsame : ∀ v ∈ S, clsOf a b c v = clsOf a b c u
            · have hsubC : S ⊆ Finset.univ.filter (fun i => clsOf a b c i = clsOf a b c u) :=
                fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame v hv⟩
              have hle_t : ∑ i ∈ S, x i ≤ t := by
                have hleC := Finset.sum_le_sum_of_subset (f := x) hsubC
                generalize hcu : clsOf a b c u = r at hleC
                fin_cases r
                · exact hleC.trans h0
                · exact hleC.trans h1
                · exact hleC.trans h2
              have hr1 : 1 ≤ matroidRank B S := by
                have hother : ∃ r : Fin 3, r ≠ clsOf a b c u := by
                  generalize clsOf a b c u = ru
                  fin_cases ru
                  · exact ⟨1, by decide⟩
                  · exact ⟨0, by decide⟩
                  · exact ⟨0, by decide⟩
                obtain ⟨r, hr⟩ := hother
                have hrep : ∃ w : Fin (a + b + c), clsOf a b c w = r := by
                  fin_cases r
                  · exact ⟨⟨0, by omega⟩, by dsimp [clsOf]; rw [if_pos (by omega)]⟩
                  · exact ⟨⟨a, by omega⟩, by dsimp [clsOf]; rw [if_neg (by omega), if_pos (by omega)]⟩
                  · exact ⟨⟨a + b, by omega⟩, by dsimp [clsOf]; rw [if_neg (by omega), if_neg (by omega)]⟩
                obtain ⟨w, hw⟩ := hrep
                have hbuw : ({u, w} : Finset (Fin (a + b + c))) ∈ B := by
                  dsimp only [B, rank2Bases]
                  rw [Finset.mem_filter]
                  have huw : u ≠ w := fun h => hr (hw ▸ h ▸ rfl)
                  refine ⟨Finset.mem_univ _, Finset.card_pair huw, ?_⟩
                  intro i hi j hj hij
                  rcases Finset.mem_insert.mp hi with rfl | hi' <;>
                    rcases Finset.mem_insert.mp hj with rfl | hj'
                  · exact absurd rfl hij
                  · rw [Finset.mem_singleton.mp hj', hw]; exact hr.symm
                  · rw [Finset.mem_singleton.mp hi', hw]; exact hr
                  · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
                    exact absurd rfl hij
                calc
                  1 ≤ (S ∩ {u, w}).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huS, by simp⟩⟩
                  _ ≤ matroidRank B S := Finset.le_sup (f := fun b0 => (S ∩ b0).card) hbuw
              have hmul_le := Nat.mul_le_mul_right t hr1
              rw [one_mul] at hmul_le
              exact hle_t.trans hmul_le
            · push Not at hsame
              obtain ⟨v, hvS, hvcl⟩ := hsame
              have huv : u ≠ v := fun h => hvcl (h ▸ rfl)
              have hbuv : ({u, v} : Finset (Fin (a + b + c))) ∈ B := by
                dsimp only [B, rank2Bases]
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, Finset.card_pair huv, ?_⟩
                intro i hi j hj hij
                rcases Finset.mem_insert.mp hi with rfl | hi' <;>
                  rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact absurd rfl hij
                · rw [Finset.mem_singleton.mp hj']; exact hvcl.symm
                · rw [Finset.mem_singleton.mp hi']; exact hvcl
                · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
                  exact absurd rfl hij
              have hr2 : 2 ≤ matroidRank B S := by
                have hsub2 : ({u, v} : Finset (Fin (a + b + c))) ⊆ S ∩ {u, v} := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_inter.mpr ⟨huS, by simp⟩
                  · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hvS, by simp⟩
                calc
                  2 = ({u, v} : Finset (Fin (a + b + c))).card := (Finset.card_pair huv).symm
                  _ ≤ (S ∩ {u, v}).card := Finset.card_le_card hsub2
                  _ ≤ matroidRank B S := Finset.le_sup (f := fun b0 => (S ∩ b0).card) hbuv
              calc
                ∑ i ∈ S, x i ≤ ∑ i : Fin (a + b + c), x i :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                _ = 2 * t := hsum
                _ ≤ matroidRank B S * t := Nat.mul_le_mul_right t hr2
    rw [ehrhartCount, Nat.card_congr eP, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hQ_part : Qfin.card = Pfin.card + Cut0.card := by
    have hu : Qfin = Pfin ∪ Cut0 := by
      ext f
      simp only [Finset.mem_union, Pfin, Cut0, Finset.mem_filter]
      constructor
      · intro hf
        rcases le_or_gt (∑ i ∈ C₀, f i) t with h | h
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hf, h⟩
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hd : Disjoint Pfin Cut0 := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hu, Finset.card_union_of_disjoint hd]
  -- Count Qfin by grouping over (s₁, s₂) ∈ Fin (t + 1) × Fin (t + 1)
  have hmemC2 : ∀ i : Fin (a + b + c), i ∉ C₀ → i ∉ C₁ → i ∈ C₂ := by
    intro i h0 h1
    simp only [C₀, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 ⊢
    generalize clsOf a b c i = r at h0 h1 ⊢
    fin_cases r <;> simp_all
  have hC1_not_C0 : ∀ i, i ∈ C₁ → i ∉ C₀ := by
    intro i hi
    simp only [C₀, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]; decide
  have hC2_not_C0 : ∀ i, i ∈ C₂ → i ∉ C₀ := by
    intro i hi
    simp only [C₀, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]; decide
  have hC2_not_C1 : ∀ i, i ∈ C₂ → i ∉ C₁ := by
    intro i hi
    simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]; decide
  let mk3 (x₀ : C₀ → ℕ) (x₁ : C₁ → ℕ) (x₂ : C₂ → ℕ) : Fin (a + b + c) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i =>
      if h0 : i ∈ C₀ then x₀ ⟨i, h0⟩
      else if h1 : i ∈ C₁ then x₁ ⟨i, h1⟩
      else x₂ ⟨i, hmemC2 i h0 h1⟩
  have hmk3_0 : ∀ x₀ x₁ x₂ (i : C₀), mk3 x₀ x₁ x₂ i.1 = x₀ i := by
    intro x₀ x₁ x₂ i; simp [mk3, i.2]
  have hmk3_1 : ∀ x₀ x₁ x₂ (i : C₁), mk3 x₀ x₁ x₂ i.1 = x₁ i := by
    intro x₀ x₁ x₂ i; simp [mk3, hC1_not_C0 i.1 i.2, i.2]
  have hmk3_2 : ∀ x₀ x₁ x₂ (i : C₂), mk3 x₀ x₁ x₂ i.1 = x₂ i := by
    intro x₀ x₁ x₂ i
    simp [mk3, hC2_not_C0 i.1 i.2, hC2_not_C1 i.1 i.2]
  have hmk3_sum0 : ∀ x₀ x₁ x₂, ∑ i ∈ C₀, mk3 x₀ x₁ x₂ i = ∑ i : C₀, x₀ i := by
    intro x₀ x₁ x₂
    rw [← Finset.sum_coe_sort C₀]
    exact Finset.sum_congr rfl fun i _ => hmk3_0 x₀ x₁ x₂ i
  have hmk3_sum1 : ∀ x₀ x₁ x₂, ∑ i ∈ C₁, mk3 x₀ x₁ x₂ i = ∑ i : C₁, x₁ i := by
    intro x₀ x₁ x₂
    rw [← Finset.sum_coe_sort C₁]
    exact Finset.sum_congr rfl fun i _ => hmk3_1 x₀ x₁ x₂ i
  have hmk3_sum2 : ∀ x₀ x₁ x₂, ∑ i ∈ C₂, mk3 x₀ x₁ x₂ i = ∑ i : C₂, x₂ i := by
    intro x₀ x₁ x₂
    rw [← Finset.sum_coe_sort C₂]
    exact Finset.sum_congr rfl fun i _ => hmk3_2 x₀ x₁ x₂ i
  have hQ_card : Qfin.card =
      ∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1),
        (2 * t - s₁ - s₂ + a - 1).choose (a - 1) *
          (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) := by
    let T := Σ p : Fin (t + 1) × Fin (t + 1),
      {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - p.1.val - p.2.val} ×
      {x₁ : C₁ → ℕ // ∑ i : C₁, x₁ i = p.1.val} ×
      {x₂ : C₂ → ℕ // ∑ i : C₂, x₂ i = p.2.val}
    have hT_ext : ∀ (q₁ q₂ : T), q₁.1 = q₂.1 →
        q₁.2.1.1 = q₂.2.1.1 → q₁.2.2.1.1 = q₂.2.2.1.1 → q₁.2.2.2.1 = q₂.2.2.2.1 → q₁ = q₂ := by
      rintro ⟨p₁, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ⟨p₂, ⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ hp h0 h1 h2
      dsimp at hp h0 h1 h2
      subst hp; subst h0; subst h1; subst h2; rfl
    let eQ : {f : Fin (a + b + c) →₀ ℕ // f ∈ Qfin} ≃ T :=
      { toFun := fun f =>
          have hf := Finset.mem_filter.mp f.2
          have hsum := (hW_mem f.1).mp hf.1
          ⟨(⟨∑ i ∈ C₁, f.1 i, Nat.lt_succ_of_le hf.2.1⟩,
            ⟨∑ i ∈ C₂, f.1 i, Nat.lt_succ_of_le hf.2.2⟩),
            ⟨fun i => f.1 i.1, by
              rw [Finset.sum_coe_sort C₀ (fun i => f.1 i)]
              have := hsum3 (fun i => f.1 i)
              have hle1 := hf.2.1
              have hle2 := hf.2.2
              dsimp; omega⟩,
            ⟨fun i => f.1 i.1, by rw [Finset.sum_coe_sort C₁ (fun i => f.1 i)]⟩,
            ⟨fun i => f.1 i.1, by rw [Finset.sum_coe_sort C₂ (fun i => f.1 i)]⟩⟩
        invFun := fun q =>
          ⟨mk3 q.2.1.1 q.2.2.1.1 q.2.2.2.1, by
            rw [Finset.mem_filter, hW_mem]
            have h0s : ∑ i ∈ C₀, mk3 q.2.1.1 q.2.2.1.1 q.2.2.2.1 i = 2 * t - q.1.1.val - q.1.2.val :=
              (hmk3_sum0 _ _ _).trans q.2.1.2
            have h1s : ∑ i ∈ C₁, mk3 q.2.1.1 q.2.2.1.1 q.2.2.2.1 i = q.1.1.val :=
              (hmk3_sum1 _ _ _).trans q.2.2.1.2
            have h2s : ∑ i ∈ C₂, mk3 q.2.1.1 q.2.2.1.1 q.2.2.2.1 i = q.1.2.val :=
              (hmk3_sum2 _ _ _).trans q.2.2.2.2
            have htot := hsum3 (fun i => mk3 q.2.1.1 q.2.2.1.1 q.2.2.2.1 i)
            have hq1 := q.1.1.2
            have hq2 := q.1.2.2
            refine ⟨by omega, by omega, by omega⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; ext i
          simp only [mk3, equivFun_symm_apply]
          by_cases h0 : i ∈ C₀
          · simp [h0]
          · by_cases h1 : i ∈ C₁ <;> simp [h0, h1]
        right_inv := fun q => by
          apply hT_ext
          · exact Prod.ext (Fin.ext ((hmk3_sum1 _ _ _).trans q.2.2.1.2))
              (Fin.ext ((hmk3_sum2 _ _ _).trans q.2.2.2.2))
          · funext i; exact hmk3_0 _ _ _ i
          · funext i; exact hmk3_1 _ _ _ i
          · funext i; exact hmk3_2 _ _ _ i }
    have : ∀ p : Fin (t + 1) × Fin (t + 1),
        Finite {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - p.1.val - p.2.val} := fun p =>
      Finite.of_equiv ((Finset.univ : Finset C₀).finsuppAntidiag (2 * t - p.1.val - p.2.val))
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have : ∀ p : Fin (t + 1) × Fin (t + 1),
        Finite {x₁ : C₁ → ℕ // ∑ i : C₁, x₁ i = p.1.val} := fun p =>
      Finite.of_equiv ((Finset.univ : Finset C₁).finsuppAntidiag p.1.val)
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have : ∀ p : Fin (t + 1) × Fin (t + 1),
        Finite {x₂ : C₂ → ℕ // ∑ i : C₂, x₂ i = p.2.val} := fun p =>
      Finite.of_equiv ((Finset.univ : Finset C₂).finsuppAntidiag p.2.val)
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have hc := Nat.card_congr eQ
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    rw [hc, Nat.card_sigma, Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun s₁ =>
      ∑ s₂ : Fin (t + 1), Nat.card (
        {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - s₁ - s₂.val} ×
        {x₁ : C₁ → ℕ // ∑ i : C₁, x₁ i = s₁} ×
        {x₂ : C₂ → ℕ // ∑ i : C₂, x₂ i = s₂.val}))]
    apply Finset.sum_congr rfl
    intro s₁ _
    rw [Fin.sum_univ_eq_sum_range (fun s₂ =>
      Nat.card (
        {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - s₁ - s₂} ×
        {x₁ : C₁ → ℕ // ∑ i : C₁, x₁ i = s₁} ×
        {x₂ : C₂ → ℕ // ∑ i : C₂, x₂ i = s₂}))]
    apply Finset.sum_congr rfl
    intro s₂ _
    rw [Nat.card_prod, Nat.card_prod,
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hC0_card]; omega),
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hC1_card]; omega),
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hC2_card]; omega),
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hC0_card, hC1_card, hC2_card,
      mul_assoc]
  -- Count Cut0 by grouping over u = ∑_{i ∈ C₀ᶜ} f i ∈ Fin t
  let C₀c : Finset (Fin (a + b + c)) := C₀ᶜ
  have hC0c_card : C₀c.card = b + c := by
    rw [Finset.card_compl, Fintype.card_fin, hC0_card]; omega
  have hCut0_card : Cut0.card =
      ∑ u ∈ Finset.range t,
        (2 * t - u + a - 1).choose (a - 1) * (u + b + c - 1).choose (b + c - 1) := by
    let T := Σ u : Fin t,
      {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - u.val} ×
      {x₁ : C₀c → ℕ // ∑ i : C₀c, x₁ i = u.val}
    have hT_ext : ∀ (q₁ q₂ : T), q₁.1 = q₂.1 →
        q₁.2.1.1 = q₂.2.1.1 → q₁.2.2.1 = q₂.2.2.1 → q₁ = q₂ := by
      rintro ⟨u₁, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ ⟨u₂, ⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩ hu h0 h1
      dsimp at hu h0 h1
      subst hu; subst h0; subst h1; rfl
    let mk2 (x₀ : C₀ → ℕ) (x₁ : C₀c → ℕ) : Fin (a + b + c) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i =>
        if h0 : i ∈ C₀ then x₀ ⟨i, h0⟩ else x₁ ⟨i, Finset.mem_compl.mpr h0⟩
    have hmk2_0 : ∀ x₀ x₁ (i : C₀), mk2 x₀ x₁ i.1 = x₀ i := by
      intro x₀ x₁ i; simp [mk2, i.2]
    have hmk2_c : ∀ x₀ x₁ (i : C₀c), mk2 x₀ x₁ i.1 = x₁ i := by
      intro x₀ x₁ i; simp [mk2, Finset.mem_compl.mp i.2]
    have hmk2_sum0 : ∀ x₀ x₁, ∑ i ∈ C₀, mk2 x₀ x₁ i = ∑ i : C₀, x₀ i := by
      intro x₀ x₁; rw [← Finset.sum_coe_sort C₀]; exact Finset.sum_congr rfl fun i _ => hmk2_0 x₀ x₁ i
    have hmk2_sumc : ∀ x₀ x₁, ∑ i ∈ C₀c, mk2 x₀ x₁ i = ∑ i : C₀c, x₁ i := by
      intro x₀ x₁; rw [← Finset.sum_coe_sort C₀c]; exact Finset.sum_congr rfl fun i _ => hmk2_c x₀ x₁ i
    let eC : {f : Fin (a + b + c) →₀ ℕ // f ∈ Cut0} ≃ T :=
      { toFun := fun f =>
          have h1 := Finset.mem_filter.mp f.2
          have h2 := Finset.mem_filter.mp h1.1
          have hsum := (hW_mem f.1).mp h2.1
          have hsp : (∑ i ∈ C₀, f.1 i) + (∑ i ∈ C₀c, f.1 i) = 2 * t := by
            rw [Finset.sum_add_sum_compl C₀ (fun i => f.1 i), hsum]
          ⟨⟨∑ i ∈ C₀c, f.1 i, by have := h1.2; omega⟩,
            ⟨fun i => f.1 i.1, by rw [Finset.sum_coe_sort C₀ (fun i => f.1 i)]; dsimp; omega⟩,
            ⟨fun i => f.1 i.1, by rw [Finset.sum_coe_sort C₀c (fun i => f.1 i)]⟩⟩
        invFun := fun q =>
          ⟨mk2 q.2.1.1 q.2.2.1, by
            have h0s : ∑ i ∈ C₀, mk2 q.2.1.1 q.2.2.1 i = 2 * t - q.1.val :=
              (hmk2_sum0 _ _).trans q.2.1.2
            have hcs : ∑ i ∈ C₀c, mk2 q.2.1.1 q.2.2.1 i = q.1.val :=
              (hmk2_sumc _ _).trans q.2.2.2
            have htot : ∑ i : Fin (a + b + c), mk2 q.2.1.1 q.2.2.1 i = 2 * t := by
              rw [← Finset.sum_add_sum_compl C₀, h0s, hcs]
              have := q.1.2; omega
            have h12 : (∑ i ∈ C₁, mk2 q.2.1.1 q.2.2.1 i) + (∑ i ∈ C₂, mk2 q.2.1.1 q.2.2.1 i) =
                q.1.val := by
              have := hsum3 (fun i => mk2 q.2.1.1 q.2.2.1 i)
              have := q.1.2; omega
            rw [Finset.mem_filter, Finset.mem_filter, hW_mem]
            have := q.1.2
            exact ⟨⟨htot, by omega, by omega⟩, by omega⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; ext i
          simp only [mk2, equivFun_symm_apply]
          by_cases h0 : i ∈ C₀ <;> simp [h0]
        right_inv := fun q => by
          apply hT_ext
          · exact Fin.ext ((hmk2_sumc _ _).trans q.2.2.2)
          · funext i; exact hmk2_0 _ _ i
          · funext i; exact hmk2_c _ _ i }
    have : ∀ u : Fin t, Finite {x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - u.val} := fun u =>
      Finite.of_equiv ((Finset.univ : Finset C₀).finsuppAntidiag (2 * t - u.val))
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have : ∀ u : Fin t, Finite {x₁ : C₀c → ℕ // ∑ i : C₀c, x₁ i = u.val} := fun u =>
      Finite.of_equiv ((Finset.univ : Finset C₀c).finsuppAntidiag u.val)
        (Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (by simp)).symm
    have hc := Nat.card_congr eC
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    rw [hc, Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun u =>
      Nat.card ({x₀ : C₀ → ℕ // ∑ i : C₀, x₀ i = 2 * t - u} ×
        {x₁ : C₀c → ℕ // ∑ i : C₀c, x₁ i = u}))]
    apply Finset.sum_congr rfl
    intro u _
    rw [Nat.card_prod,
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hC0_card]; omega),
      card_nat_fun_sum_eq (by rw [Fintype.card_coe, hC0c_card]; omega),
      Fintype.card_coe, Fintype.card_coe, hC0_card, hC0c_card, add_assoc]
  have hQ_Q : (Qfin.card : ℚ) = (Pfin.card : ℚ) + (Cut0.card : ℚ) := by exact_mod_cast hQ_part
  rw [hP_card]
  have h1 : (Qfin.card : ℚ) =
      ∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1),
        (((2 * t - s₁ - s₂ + a - 1).choose (a - 1) *
          (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ) := by
    exact_mod_cast hQ_card
  have h2 : (Cut0.card : ℚ) =
      ∑ u ∈ Finset.range t,
        (((2 * t - u + a - 1).choose (a - 1) *
          (u + b + c - 1).choose (b + c - 1) : ℕ) : ℚ) := by
    exact_mod_cast hCut0_card
  linarith

private lemma rank2_Q4_hstar (b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) (t : ℕ) :
    (∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1),
      (((2 * t - s₁ - s₂ + 3).choose 3 *
        (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ)) =
    ∑ k ∈ Finset.range (b + 4),
      ((((b + 3).choose k * c.choose k : ℕ) : ℚ) +
        if 1 ≤ k then
          ((((b + 1).choose k * (c + 2).choose (k - 1) +
            (b + 2).choose k * (c + 1).choose (k - 1) +
            (b + 3).choose k * c.choose (k - 1) : ℕ) : ℚ))
        else 0) * (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
  -- Step 1 - Vandermonde split of (v₁ + v₂ + 3).choose 3
  have hvan3 : ∀ v₁ v₂ : ℕ,
      (((v₁ + v₂ + 3).choose 3 : ℕ) : ℚ) =
        (∑ i ∈ Finset.range 4, (((v₁ + i).choose i * (v₂ + (3 - i)).choose (3 - i) : ℕ) : ℚ)) -
        (∑ i ∈ Finset.range 3, (((v₁ + i).choose i * (v₂ + (2 - i)).choose (2 - i) : ℕ) : ℚ)) := by
    intro v₁ v₂
    have h4 : (v₁ + v₂ + 4).choose 3 =
        ∑ i ∈ Finset.range 4, (v₁ + i).choose i * (v₂ + (3 - i)).choose (3 - i) := by
      have hQ : (((v₁ + v₂ + 4).choose 3 : ℕ) : ℚ) =
          (((v₁ + 0).choose 0 * (v₂ + 3).choose 3 +
            (v₁ + 1).choose 1 * (v₂ + 2).choose 2 +
            (v₁ + 2).choose 2 * (v₂ + 1).choose 1 +
            (v₁ + 3).choose 3 * (v₂ + 0).choose 0 : ℕ) : ℚ) := by
        simp only [add_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_add,
          Nat.cast_mul, Nat.cast_one, one_mul, mul_one]
        rw [choose_three_rat, choose_three_rat, choose_three_rat, choose_two_rat, choose_two_rat]
        push_cast; ring
      have hN : (v₁ + v₂ + 4).choose 3 =
          (v₁ + 0).choose 0 * (v₂ + 3).choose 3 +
          (v₁ + 1).choose 1 * (v₂ + 2).choose 2 +
          (v₁ + 2).choose 2 * (v₂ + 1).choose 1 +
          (v₁ + 3).choose 3 * (v₂ + 0).choose 0 := by exact_mod_cast hQ
      rw [hN, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    have h3 : (v₁ + v₂ + 3).choose 2 =
        ∑ i ∈ Finset.range 3, (v₁ + i).choose i * (v₂ + (2 - i)).choose (2 - i) := by
      have hQ : (((v₁ + v₂ + 3).choose 2 : ℕ) : ℚ) =
          (((v₁ + 0).choose 0 * (v₂ + 2).choose 2 +
            (v₁ + 1).choose 1 * (v₂ + 1).choose 1 +
            (v₁ + 2).choose 2 * (v₂ + 0).choose 0 : ℕ) : ℚ) := by
        simp only [add_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_add,
          Nat.cast_mul, Nat.cast_one, one_mul, mul_one]
        rw [choose_two_rat, choose_two_rat, choose_two_rat]; push_cast; ring
      have hN : (v₁ + v₂ + 3).choose 2 =
          (v₁ + 0).choose 0 * (v₂ + 2).choose 2 +
          (v₁ + 1).choose 1 * (v₂ + 1).choose 1 +
          (v₁ + 2).choose 2 * (v₂ + 0).choose 0 := by exact_mod_cast hQ
      rw [hN, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hpas : (v₁ + v₂ + 4).choose 3 = (v₁ + v₂ + 3).choose 2 + (v₁ + v₂ + 3).choose 3 :=
      Nat.choose_succ_succ (v₁ + v₂ + 3) 2
    have h4Q : (((v₁ + v₂ + 4).choose 3 : ℕ) : ℚ) =
        ∑ i ∈ Finset.range 4, (((v₁ + i).choose i * (v₂ + (3 - i)).choose (3 - i) : ℕ) : ℚ) := by
      exact_mod_cast h4
    have h3Q : (((v₁ + v₂ + 3).choose 2 : ℕ) : ℚ) =
        ∑ i ∈ Finset.range 3, (((v₁ + i).choose i * (v₂ + (2 - i)).choose (2 - i) : ℕ) : ℚ) := by
      exact_mod_cast h3
    have hpasQ : (((v₁ + v₂ + 4).choose 3 : ℕ) : ℚ) =
        (((v₁ + v₂ + 3).choose 2 : ℕ) : ℚ) + (((v₁ + v₂ + 3).choose 3 : ℕ) : ℚ) := by
      exact_mod_cast hpas
    linarith
  -- Step 2 - Apply Chu-Vandermonde to both double sums
  have hconv_s : ∀ (i d : ℕ), 1 ≤ d →
      ∑ s ∈ Finset.range (t + 1),
        (((t - s + i).choose i * (s + d - 1).choose (d - 1) : ℕ) : ℚ) =
      (((t + d + i).choose (d + i) : ℕ) : ℚ) := by
    intro i d hd
    have hnat := chu_vandermonde_conv i (d - 1) i (d - 1) (t + 1) (le_refl i) (le_refl (d - 1))
    rw [show t + 1 + i + (d - 1) = t + d + i by omega,
      show i + (d - 1) + 1 = d + i by omega] at hnat
    have hcongr : ∑ s ∈ Finset.range (t + 1), (t - s + i).choose i * (s + d - 1).choose (d - 1) =
        ∑ s ∈ Finset.range (t + 1), (t + 1 - 1 - s + i).choose i * (s + (d - 1)).choose (d - 1) := by
      apply Finset.sum_congr rfl; intro s _
      rw [show t + 1 - 1 - s + i = t - s + i by omega, show s + (d - 1) = s + d - 1 by omega]
    rw [← hcongr] at hnat
    exact_mod_cast hnat
  have hQ_split :
      (∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1),
        (((2 * t - s₁ - s₂ + 3).choose 3 *
          (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ)) =
      (∑ i ∈ Finset.range 4,
        (((t + b + i).choose (b + i) * (t + c + (3 - i)).choose (c + (3 - i)) : ℕ) : ℚ)) -
      (∑ i ∈ Finset.range 3,
        (((t + b + i).choose (b + i) * (t + c + (2 - i)).choose (c + (2 - i)) : ℕ) : ℚ)) := by
    have hrew : ∀ s₁ ∈ Finset.range (t + 1), ∀ s₂ ∈ Finset.range (t + 1),
        (((2 * t - s₁ - s₂ + 3).choose 3 *
          (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ) =
        (∑ i ∈ Finset.range 4,
          ((((t - s₁ + i).choose i * (s₁ + b - 1).choose (b - 1) : ℕ) : ℚ) *
           (((t - s₂ + (3 - i)).choose (3 - i) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ))) -
        (∑ i ∈ Finset.range 3,
          ((((t - s₁ + i).choose i * (s₁ + b - 1).choose (b - 1) : ℕ) : ℚ) *
           (((t - s₂ + (2 - i)).choose (2 - i) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ))) := by
      intro s₁ hs₁ s₂ hs₂
      rw [Finset.mem_range] at hs₁ hs₂
      have heq : 2 * t - s₁ - s₂ + 3 = (t - s₁) + (t - s₂) + 3 := by omega
      have hv := hvan3 (t - s₁) (t - s₂)
      rw [heq, Nat.cast_mul, Nat.cast_mul, hv, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; push_cast; ring)
    have houter : ∀ s₁ ∈ Finset.range (t + 1),
        ∑ s₂ ∈ Finset.range (t + 1),
          (((2 * t - s₁ - s₂ + 3).choose 3 *
            (s₁ + b - 1).choose (b - 1) * (s₂ + c - 1).choose (c - 1) : ℕ) : ℚ) =
        (∑ i ∈ Finset.range 4,
          (((t - s₁ + i).choose i * (s₁ + b - 1).choose (b - 1) : ℕ) : ℚ) *
            (((t + c + (3 - i)).choose (c + (3 - i)) : ℕ) : ℚ)) -
        (∑ i ∈ Finset.range 3,
          (((t - s₁ + i).choose i * (s₁ + b - 1).choose (b - 1) : ℕ) : ℚ) *
            (((t + c + (2 - i)).choose (c + (2 - i)) : ℕ) : ℚ)) := by
      intro s₁ hs₁
      rw [Finset.sum_congr rfl (hrew s₁ hs₁), Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_comm (s := Finset.range (t + 1))]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum, hconv_s (3 - i) c hc]
      · apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum, hconv_s (2 - i) c hc]
    rw [Finset.sum_congr rfl houter, Finset.sum_sub_distrib, Finset.sum_comm,
      Finset.sum_comm (s := Finset.range (t + 1))]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_mul, hconv_s i b hb, Nat.cast_mul]
    · apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_mul, hconv_s i b hb, Nat.cast_mul]
  rw [hQ_split]
  -- Step 3 - Pair i = 0, 1, 2 terms using choose_mul_choose_hstar + Pascal, plus i = 3 term
  have hpair : ∀ i : ℕ, i ≤ 2 →
      (((t + b + i).choose (b + i) * (t + c + (3 - i)).choose (c + (3 - i)) : ℕ) : ℚ) -
      (((t + b + i).choose (b + i) * (t + c + (2 - i)).choose (c + (2 - i)) : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (b + 4),
        (if 1 ≤ k then (((b + i + 1).choose k * (c + (2 - i)).choose (k - 1) : ℕ) : ℚ) else 0) *
          (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
    intro i hi
    have h1 := choose_mul_choose_hstar (b + i) (c + (3 - i)) t
    have h2 := choose_mul_choose_hstar (b + i) (c + (2 - i)) t
    rw [show t + (b + i) = t + b + i by omega, show t + (c + (3 - i)) = t + c + (3 - i) by omega,
      show t + b + i + (c + (3 - i)) = t + (b + c + 3) by omega,
      show b + i + (c + (3 - i)) = b + c + 3 by omega] at h1
    rw [show t + (b + i) = t + b + i by omega, show t + (c + (2 - i)) = t + c + (2 - i) by omega,
      show t + b + i + (c + (2 - i)) = t + (b + c + 2) by omega,
      show b + i + (c + (2 - i)) = b + c + 2 by omega] at h2
    have h1Q : (((t + b + i).choose (b + i) * (t + c + (3 - i)).choose (c + (3 - i)) : ℕ) : ℚ) =
        ∑ k ∈ Finset.range (b + 4),
          (((b + i).choose k * (c + (3 - i)).choose k : ℕ) : ℚ) *
            (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
      have h1' : (((t + b + i).choose (b + i) * (t + c + (3 - i)).choose (c + (3 - i)) : ℕ) : ℚ) =
          ∑ k ∈ Finset.range (b + i + 1),
            (((b + i).choose k * (c + (3 - i)).choose k : ℕ) : ℚ) *
              (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
        simpa [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ℚ)) h1
      rw [h1']
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1 hk2
      rw [Nat.choose_eq_zero_of_lt (by omega : b + i < k), zero_mul, Nat.cast_zero, zero_mul]
    have h2Q : (((t + b + i).choose (b + i) * (t + c + (2 - i)).choose (c + (2 - i)) : ℕ) : ℚ) =
        (∑ k ∈ Finset.range (b + 4),
          (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
            (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ)) -
        (∑ k ∈ Finset.range (b + 4),
          (if 1 ≤ k then (((b + i).choose (k - 1) * (c + (2 - i)).choose (k - 1) : ℕ) : ℚ) else 0) *
            (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ)) := by
      have h2' : (((t + b + i).choose (b + i) * (t + c + (2 - i)).choose (c + (2 - i)) : ℕ) : ℚ) =
          ∑ k ∈ Finset.range (b + i + 1),
            (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
              (((t + (b + c + 2) - k).choose (b + c + 2) : ℕ) : ℚ) := by
        simpa [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ℚ)) h2
      have hpas : ∀ k ∈ Finset.range (b + i + 1),
          (((t + (b + c + 2) - k).choose (b + c + 2) : ℕ) : ℚ) =
            (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) -
            (((t + (b + c + 2) - k).choose (b + c + 3) : ℕ) : ℚ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hp := Nat.choose_succ_succ (t + (b + c + 2) - k) (b + c + 2)
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
          show t + (b + c + 2) - k + 1 = t + (b + c + 3) - k by omega] at hp
        have hpQ : (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) =
            (((t + (b + c + 2) - k).choose (b + c + 2) : ℕ) : ℚ) +
            (((t + (b + c + 2) - k).choose (b + c + 3) : ℕ) : ℚ) := by exact_mod_cast hp
        linarith
      rw [h2']
      have hsub2 :
          ∑ k ∈ Finset.range (b + i + 1),
            (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
              (((t + (b + c + 2) - k).choose (b + c + 2) : ℕ) : ℚ) =
          (∑ k ∈ Finset.range (b + i + 1),
            (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
              (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ)) -
          (∑ k ∈ Finset.range (b + i + 1),
            (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
              (((t + (b + c + 2) - k).choose (b + c + 3) : ℕ) : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hpas k hk, mul_sub]
      rw [hsub2]
      congr 1
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk1 hk2; rw [Finset.mem_range] at hk1 hk2
        rw [Nat.choose_eq_zero_of_lt (by omega : b + i < k), zero_mul, Nat.cast_zero, zero_mul]
      · have hshift :
            ∑ k ∈ Finset.range (b + i + 1),
              (((b + i).choose k * (c + (2 - i)).choose k : ℕ) : ℚ) *
                (((t + (b + c + 2) - k).choose (b + c + 3) : ℕ) : ℚ) =
            ∑ k ∈ Finset.Ico 1 (b + i + 2),
              (if 1 ≤ k then (((b + i).choose (k - 1) * (c + (2 - i)).choose (k - 1) : ℕ) : ℚ) else 0) *
                (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
          apply Finset.sum_nbij (· + 1)
          · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr (by omega)
          · intro k₁ _ k₂ _ h; dsimp at h; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_Ico] at hk
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro k hk
            rw [Finset.mem_range] at hk
            simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
              show t + (b + c + 3) - (k + 1) = t + (b + c + 2) - k by omega]
        rw [hshift]
        apply Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hgt : b + i < k - 1 := by omega
          simp only [show 1 ≤ k by omega, ↓reduceIte, Nat.choose_eq_zero_of_lt hgt, zero_mul,
            Nat.cast_zero, zero_mul]
    rw [h1Q, h2Q, sub_sub_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases k with
    | zero => simp
    | succ k' =>
      simp only [show 1 ≤ k' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have hp1 : (c + (3 - i)).choose (k' + 1) =
          (c + (2 - i)).choose k' + (c + (2 - i)).choose (k' + 1) := by
        rw [show c + (3 - i) = (c + (2 - i)) + 1 by omega]
        exact Nat.choose_succ_succ (c + (2 - i)) k'
      have hp2 : (b + i + 1).choose (k' + 1) = (b + i).choose k' + (b + i).choose (k' + 1) :=
        Nat.choose_succ_succ (b + i) k'
      have hp1Q : (((c + (3 - i)).choose (k' + 1) : ℕ) : ℚ) =
          (((c + (2 - i)).choose k' : ℕ) : ℚ) + (((c + (2 - i)).choose (k' + 1) : ℕ) : ℚ) := by
        exact_mod_cast hp1
      have hp2Q : (((b + i + 1).choose (k' + 1) : ℕ) : ℚ) =
          (((b + i).choose k' : ℕ) : ℚ) + (((b + i).choose (k' + 1) : ℕ) : ℚ) := by
        exact_mod_cast hp2
      push_cast
      rw [hp1Q, hp2Q]
      ring
  have h3_term :
      (((t + b + 3).choose (b + 3) * (t + c + (3 - 3)).choose (c + (3 - 3)) : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (b + 4),
        (((b + 3).choose k * c.choose k : ℕ) : ℚ) *
          (((t + (b + c + 3) - k).choose (b + c + 3) : ℕ) : ℚ) := by
    have h := choose_mul_choose_hstar (b + 3) c t
    rw [show t + (b + 3) = t + b + 3 by omega, show t + b + 3 + c = t + (b + c + 3) by omega,
      show b + 3 + c = b + c + 3 by omega] at h
    simpa [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ℚ)) h
  rw [Finset.sum_range_succ (n := 3), add_sub_right_comm, ← Finset.sum_sub_distrib, h3_term]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hpair 0 (by omega), hpair 1 (by omega), hpair 2 (by omega)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · push_cast; ring
  · ring

private noncomputable def fuHStarPoly : Polynomial ℚ :=
  ∑ k ∈ Finset.range 565,
    Polynomial.C ((((564 : ℕ).choose k * (600 : ℕ).choose k : ℕ) : ℚ) +
      (if 1 ≤ k then
        (((562 : ℕ).choose k * (602 : ℕ).choose (k - 1) +
          (563 : ℕ).choose k * (601 : ℕ).choose (k - 1) +
          (564 : ℕ).choose k * (600 : ℕ).choose (k - 1) : ℕ) : ℚ)
      else 0) -
      (if k = 1 then (10 : ℚ)
       else if k = 2 then (11605 : ℚ)
       else if k = 3 then (3362260 : ℚ)
       else if k = 4 then (259476920 : ℚ)
       else 0)) * Polynomial.X ^ k

private lemma fuHStarPoly_coeff (k : ℕ) :
    fuHStarPoly.coeff k =
      if k < 565 then
        (((564 : ℕ).choose k * (600 : ℕ).choose k : ℕ) : ℚ) +
          (if 1 ≤ k then
            (((562 : ℕ).choose k * (602 : ℕ).choose (k - 1) +
              (563 : ℕ).choose k * (601 : ℕ).choose (k - 1) +
              (564 : ℕ).choose k * (600 : ℕ).choose (k - 1) : ℕ) : ℚ)
          else 0) -
          (if k = 1 then (10 : ℚ)
           else if k = 2 then (11605 : ℚ)
           else if k = 3 then (3362260 : ℚ)
           else if k = 4 then (259476920 : ℚ)
           else 0)
      else 0 := by
  unfold fuHStarPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range 565) k]
  simp only [Finset.mem_range]

private lemma fuHStarPoly_natDegree_le : fuHStarPoly.natDegree ≤ 1164 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [fuHStarPoly_coeff, if_neg (by omega)]

private lemma fuHStarPoly_ehrhart (t : ℕ) :
    (ehrhartCount (rank2Bases 4 561 600) t : ℚ) =
      ∑ k ∈ Finset.range 1165,
        fuHStarPoly.coeff k * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) := by
  rw [rank2Bases_ehrhart_eq 4 561 600 (by omega) (by omega) (by omega) t]
  have hsub4 : ∀ x : ℕ, (x + 4 - 1).choose (4 - 1) = (x + 3).choose 3 := fun x => by
    rw [show x + 4 - 1 = x + 3 by omega, show (4 : ℕ) - 1 = 3 by rfl]
  have hsum_bc : ∀ u : ℕ, u + 561 + 600 = u + 1161 := fun u => by omega
  simp only [hsub4, hsum_bc, show (561 + 600 : ℕ) = 1161 by rfl]
  rw [rank2_Q4_hstar 561 600 (by omega) (by omega) t, cut4_hstar_identity 1161 (by omega) t]
  have hc2 : (1160 : ℕ).choose 2 = 672220 := by
    have hQ : (((1160 : ℕ).choose 2 : ℕ) : ℚ) = 672220 := by rw [choose_two_rat]; norm_num
    exact_mod_cast hQ
  have hc3 : (1160 : ℕ).choose 3 = 259476920 := by
    have hQ : (((1160 : ℕ).choose 3 : ℕ) : ℚ) = 259476920 := by rw [choose_three_rat]; norm_num
    exact_mod_cast hQ
  have hcut_sum :
      10 * (((t + 1161 + 2).choose (1161 + 3) : ℕ) : ℚ) +
        ((5 + 10 * (1161 - 1) : ℕ) : ℚ) * (((t + 1161 + 1).choose (1161 + 3) : ℕ) : ℚ) +
        (((1161 - 1) + 5 * (1161 - 1).choose 2 : ℕ) : ℚ) * (((t + 1161).choose (1161 + 3) : ℕ) : ℚ) +
        (((1161 - 1).choose 3 : ℕ) : ℚ) * (((t + 1161 - 1).choose (1161 + 3) : ℕ) : ℚ) =
      ∑ k ∈ Finset.range 565,
        (if k = 1 then (10 : ℚ)
         else if k = 2 then (11605 : ℚ)
         else if k = 3 then (3362260 : ℚ)
         else if k = 4 then (259476920 : ℚ)
         else 0) * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) := by
    have hsub :
        ∑ k ∈ Finset.range 565,
          (if k = 1 then (10 : ℚ)
           else if k = 2 then (11605 : ℚ)
           else if k = 3 then (3362260 : ℚ)
           else if k = 4 then (259476920 : ℚ)
           else 0) * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) =
        ∑ k ∈ Finset.range 5,
          (if k = 1 then (10 : ℚ)
           else if k = 2 then (11605 : ℚ)
           else if k = 3 then (3362260 : ℚ)
           else if k = 4 then (259476920 : ℚ)
           else 0) * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : 5 ≤ 565))
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1 hk2
      simp only [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, ↓reduceIte, zero_mul]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [show (1161 : ℕ) - 1 = 1160 by rfl, show (1161 : ℕ) + 3 = 1164 by rfl, hc2, hc3,
      show t + 1161 + 2 = t + 1164 - 1 by omega,
      show t + 1161 + 1 = t + 1164 - 2 by omega,
      show t + 1161 - 1 = t + 1164 - 4 by omega,
      show t + 1161 = t + 1164 - 3 by omega]
    simp only [Nat.reduceMul, Nat.reduceAdd,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
      ↓reduceIte, zero_mul, zero_add]
    push_cast
    ring
  rw [hcut_sum, show 561 + 4 = 565 by rfl, show 561 + 600 + 3 = 1164 by rfl,
    ← Finset.sum_sub_distrib]
  have htrunc :
      ∑ k ∈ Finset.range 1165, fuHStarPoly.coeff k * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range 565, fuHStarPoly.coeff k * (((t + 1164 - k).choose 1164 : ℕ) : ℚ) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : 565 ≤ 1165))
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1 hk2
    rw [fuHStarPoly_coeff, if_neg (by omega), zero_mul]
  rw [htrunc]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [fuHStarPoly_coeff, if_pos hk, sub_mul]

private def stepBinomSum (p q : ℕ) (x : ℤ) :
    ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → (ℕ × ℕ × ℕ × ℤ × ℤ × ℤ × ℤ)
  | 0, k, cp, cq, px, h, d1, d2 => (k, cp, cq, px, h, d1, d2)
  | n + 1, k, cp, cq, px, h, d1, d2 =>
    let term : ℤ := (cp : ℤ) * (cq : ℤ) * px
    let h' := h + term
    let d1' := d1 + (k : ℤ) * term
    let d2' := d2 + (k : ℤ) * ((k : ℤ) - 1) * term
    let cp' := cp * (p - k) / (k + 1)
    let cq' := cq * (q - k) / (k + 1)
    let px' := px * x
    stepBinomSum p q x n (k + 1) cp' cq' px' h' d1' d2'

private def stepBinomSumShift (p q : ℕ) (x : ℤ) :
    ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → (ℕ × ℕ × ℕ × ℤ × ℤ × ℤ × ℤ)
  | 0, k, cp, cq, px, h, d1, d2 => (k, cp, cq, px, h, d1, d2)
  | n + 1, k, cp, cq, px, h, d1, d2 =>
    let term : ℤ := (cp : ℤ) * (cq : ℤ) * px
    let h' := h + term
    let d1' := d1 + (k : ℤ) * term
    let d2' := d2 + (k : ℤ) * ((k : ℤ) - 1) * term
    let cp' := cp * (p - k) / (k + 1)
    let cq' := cq * (q - (k - 1)) / k
    let px' := px * x
    stepBinomSumShift p q x n (k + 1) cp' cq' px' h' d1' d2'

private lemma choose_succ_div (p k : ℕ) :
    p.choose k * (p - k) / (k + 1) = p.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq p k
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private lemma stepBinomSum_spec (p q : ℕ) (x : ℤ) :
    ∀ (n k : ℕ) (h d1 d2 : ℤ),
      let res := stepBinomSum p q x n k (p.choose k) (q.choose k) (x ^ k) h d1 d2
      res.2.2.2.2.1 = h + ∑ j ∈ Finset.Ico k (k + n), (p.choose j : ℤ) * (q.choose j : ℤ) * x ^ j ∧
      res.2.2.2.2.2.1 =
        d1 + ∑ j ∈ Finset.Ico k (k + n), (j : ℤ) * ((p.choose j : ℤ) * (q.choose j : ℤ) * x ^ j) ∧
      res.2.2.2.2.2.2 =
        d2 + ∑ j ∈ Finset.Ico k (k + n),
          (j : ℤ) * ((j : ℤ) - 1) * ((p.choose j : ℤ) * (q.choose j : ℤ) * x ^ j)
  | 0, k, h, d1, d2 => by simp [stepBinomSum]
  | n + 1, k, h, d1, d2 => by
    have ih := stepBinomSum_spec p q x n (k + 1)
      (h + (p.choose k : ℤ) * (q.choose k : ℤ) * x ^ k)
      (d1 + (k : ℤ) * ((p.choose k : ℤ) * (q.choose k : ℤ) * x ^ k))
      (d2 + (k : ℤ) * ((k : ℤ) - 1) * ((p.choose k : ℤ) * (q.choose k : ℤ) * x ^ k))
    have hico : Finset.Ico k (k + (n + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico (k + 1) (k + 1 + n) := by simp
    dsimp only [stepBinomSum]
    rw [choose_succ_div p k, choose_succ_div q k, ← pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, hico, Finset.sum_insert hnot]; ring
    · rw [ih.2.1, hico, Finset.sum_insert hnot]; ring
    · rw [ih.2.2, hico, Finset.sum_insert hnot]; ring

private lemma stepBinomSumShift_spec (p q : ℕ) (x : ℤ) :
    ∀ (n k : ℕ), 1 ≤ k → ∀ (h d1 d2 : ℤ),
      let res := stepBinomSumShift p q x n k (p.choose k) (q.choose (k - 1)) (x ^ k) h d1 d2
      res.2.2.2.2.1 =
        h + ∑ j ∈ Finset.Ico k (k + n), (p.choose j : ℤ) * (q.choose (j - 1) : ℤ) * x ^ j ∧
      res.2.2.2.2.2.1 =
        d1 + ∑ j ∈ Finset.Ico k (k + n),
          (j : ℤ) * ((p.choose j : ℤ) * (q.choose (j - 1) : ℤ) * x ^ j) ∧
      res.2.2.2.2.2.2 =
        d2 + ∑ j ∈ Finset.Ico k (k + n),
          (j : ℤ) * ((j : ℤ) - 1) * ((p.choose j : ℤ) * (q.choose (j - 1) : ℤ) * x ^ j)
  | 0, k, _, h, d1, d2 => by simp [stepBinomSumShift]
  | n + 1, k, hk, h, d1, d2 => by
    have ih := stepBinomSumShift_spec p q x n (k + 1) (by omega)
      (h + (p.choose k : ℤ) * (q.choose (k - 1) : ℤ) * x ^ k)
      (d1 + (k : ℤ) * ((p.choose k : ℤ) * (q.choose (k - 1) : ℤ) * x ^ k))
      (d2 + (k : ℤ) * ((k : ℤ) - 1) * ((p.choose k : ℤ) * (q.choose (k - 1) : ℤ) * x ^ k))
    have hico : Finset.Ico k (k + (n + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico (k + 1) (k + 1 + n) := by simp
    have hcq : q.choose (k - 1) * (q - (k - 1)) / k = q.choose k := by
      have h := choose_succ_div q (k - 1)
      rwa [show k - 1 + 1 = k by omega] at h
    dsimp only [stepBinomSumShift]
    rw [choose_succ_div p k, hcq, ← pow_succ]
    simp only [Nat.add_sub_cancel] at ih
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, hico, Finset.sum_insert hnot]; ring
    · rw [ih.2.1, hico, Finset.sum_insert hnot]; ring
    · rw [ih.2.2, hico, Finset.sum_insert hnot]; ring

private def evalFuTriple : ℤ × ℤ × ℤ :=
  let x : ℤ := -660
  let r0 := stepBinomSum 564 600 x 565 0 1 1 1 0 0 0
  let r1 := stepBinomSumShift 562 602 x 562 1 562 1 x 0 0 0
  let r2 := stepBinomSumShift 563 601 x 563 1 563 1 x 0 0 0
  let r3 := stepBinomSumShift 564 600 x 564 1 564 1 x 0 0 0
  let hc : ℤ := 10 * x + 11605 * x ^ 2 + 3362260 * x ^ 3 + 259476920 * x ^ 4
  let d1c : ℤ := 10 * x + 2 * 11605 * x ^ 2 + 3 * 3362260 * x ^ 3 + 4 * 259476920 * x ^ 4
  let d2c : ℤ := 2 * 11605 * x ^ 2 + 6 * 3362260 * x ^ 3 + 12 * 259476920 * x ^ 4
  (r0.2.2.2.2.1 + r1.2.2.2.2.1 + r2.2.2.2.2.1 + r3.2.2.2.2.1 - hc,
   r0.2.2.2.2.2.1 + r1.2.2.2.2.2.1 + r2.2.2.2.2.2.1 + r3.2.2.2.2.2.1 - d1c,
   r0.2.2.2.2.2.2 + r1.2.2.2.2.2.2 + r2.2.2.2.2.2.2 + r3.2.2.2.2.2.2 - d2c)

set_option maxRecDepth 10000 in
private lemma evalFuTriple_neg :
    decide (evalFuTriple.2.1 * evalFuTriple.2.1 < evalFuTriple.1 * evalFuTriple.2.2) = true := rfl

private lemma fuHStarPoly_not_realRooted : ¬ IsRealRooted fuHStarPoly := by
  intro hrr
  have hlag := laguerre_of_isRealRooted hrr (-660 : ℝ)
  let P : Polynomial ℝ := fuHStarPoly.map (algebraMap ℚ ℝ)
  have hP_eval : P.eval (-660 : ℝ) = (evalFuTriple.1 : ℝ) ∧
      (-660 : ℝ) * P.derivative.eval (-660 : ℝ) = (evalFuTriple.2.1 : ℝ) ∧
      (-660 : ℝ) ^ 2 * P.derivative.derivative.eval (-660 : ℝ) = (evalFuTriple.2.2 : ℝ) := by
    have hP_sum : P = ∑ k ∈ Finset.range 565, Polynomial.C ((fuHStarPoly.coeff k : ℝ)) * Polynomial.X ^ k := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      simp only [P, Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range 565) k]
      simp only [Finset.mem_range]
      by_cases hk : k < 565
      · simp [hk]
      · simp [hk, fuHStarPoly_coeff]
    have hP1_sum : P.derivative =
        ∑ k ∈ Finset.range 565,
          Polynomial.C ((fuHStarPoly.coeff k : ℝ) * (k : ℝ)) * Polynomial.X ^ (k - 1) := by
      rw [hP_sum, Polynomial.derivative_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.derivative_C_mul_X_pow]
    have hP2_sum : P.derivative.derivative =
        ∑ k ∈ Finset.range 565,
          Polynomial.C ((fuHStarPoly.coeff k : ℝ) * (k : ℝ) * ((k : ℝ) - 1)) *
            Polynomial.X ^ (k - 2) := by
      rw [hP1_sum, Polynomial.derivative_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.derivative_C_mul_X_pow]
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
          show k + 1 - 1 = k by omega]
        simp only [Polynomial.C_mul, Nat.cast_add, Nat.cast_one]
        ring
    have hev0 : P.eval (-660 : ℝ) =
        ∑ k ∈ Finset.range 565, (fuHStarPoly.coeff k : ℝ) * (-660 : ℝ) ^ k := by
      rw [hP_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro k _; simp
    have hev1 : (-660 : ℝ) * P.derivative.eval (-660 : ℝ) =
        ∑ k ∈ Finset.range 565, (k : ℝ) * ((fuHStarPoly.coeff k : ℝ) * (-660 : ℝ) ^ k) := by
      rw [hP1_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hev2 : (-660 : ℝ) ^ 2 * P.derivative.derivative.eval (-660 : ℝ) =
        ∑ k ∈ Finset.range 565,
          (k : ℝ) * ((k : ℝ) - 1) * ((fuHStarPoly.coeff k : ℝ) * (-660 : ℝ) ^ k) := by
      rw [hP2_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rcases k with _ | _ | k'
      · simp
      · simp
      · rw [show k' + 1 + 1 - 2 = k' by omega]
        simp only [pow_succ]
        ring
    have hs0 := stepBinomSum_spec 564 600 (-660) 565 0 0 0 0
    have hs1 := stepBinomSumShift_spec 562 602 (-660) 562 1 (by omega) 0 0 0
    have hs2 := stepBinomSumShift_spec 563 601 (-660) 563 1 (by omega) 0 0 0
    have hs3 := stepBinomSumShift_spec 564 600 (-660) 564 1 (by omega) 0 0 0
    simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, zero_add,
      Nat.sub_self, show 1 + 562 = 563 by rfl, show 1 + 563 = 564 by rfl,
      show 1 + 564 = 565 by rfl] at hs0 hs1 hs2 hs3
    have hico_range : Finset.Ico 0 565 = Finset.range 565 := by ext k; simp
    rw [hico_range] at hs0
    have hpad : ∀ (p q n : ℕ) (w : ℕ → ℝ), p ≤ 564 → n = p + 1 →
        (∑ k ∈ Finset.Ico 1 n, w k * (((p.choose k * q.choose (k - 1) : ℕ) : ℝ) * (-660 : ℝ) ^ k)) =
        (∑ k ∈ Finset.range 565,
          if 1 ≤ k then w k * (((p.choose k * q.choose (k - 1) : ℕ) : ℝ) * (-660 : ℝ) ^ k) else 0) := by
      intro p q n w hp hn
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.1⟩
      · intro k hk1 hk2
        rw [Finset.mem_filter, Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        have hgt : p < k := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, zero_mul, Nat.cast_zero, zero_mul, mul_zero]
    have hcut_w : ∀ (w : ℕ → ℝ),
        (∑ k ∈ Finset.range 565,
          w k * ((if k = 1 then (10 : ℝ)
            else if k = 2 then (11605 : ℝ)
            else if k = 3 then (3362260 : ℝ)
            else if k = 4 then (259476920 : ℝ)
            else 0) * (-660 : ℝ) ^ k)) =
        w 1 * (10 * (-660 : ℝ)) + w 2 * (11605 * (-660 : ℝ) ^ 2) +
        w 3 * (3362260 * (-660 : ℝ) ^ 3) + w 4 * (259476920 * (-660 : ℝ) ^ 4) := by
      intro w
      have hsub :
          ∑ k ∈ Finset.range 565,
            w k * ((if k = 1 then (10 : ℝ)
              else if k = 2 then (11605 : ℝ)
              else if k = 3 then (3362260 : ℝ)
              else if k = 4 then (259476920 : ℝ)
              else 0) * (-660 : ℝ) ^ k) =
          ∑ k ∈ Finset.range 5,
            w k * ((if k = 1 then (10 : ℝ)
              else if k = 2 then (11605 : ℝ)
              else if k = 3 then (3362260 : ℝ)
              else if k = 4 then (259476920 : ℝ)
              else 0) * (-660 : ℝ) ^ k) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : 5 ≤ 565))
        intro k hk1 hk2; rw [Finset.mem_range] at hk1 hk2
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hsplit_w : ∀ (w : ℕ → ℝ),
        (∑ k ∈ Finset.range 565, w k * ((fuHStarPoly.coeff k : ℝ) * (-660 : ℝ) ^ k)) =
        (∑ k ∈ Finset.range 565, w k * ((((564 : ℕ).choose k * (600 : ℕ).choose k : ℕ) : ℝ) * (-660 : ℝ) ^ k)) +
        (∑ k ∈ Finset.Ico 1 563, w k * ((((562 : ℕ).choose k * (602 : ℕ).choose (k - 1) : ℕ) : ℝ) * (-660 : ℝ) ^ k)) +
        (∑ k ∈ Finset.Ico 1 564, w k * ((((563 : ℕ).choose k * (601 : ℕ).choose (k - 1) : ℕ) : ℝ) * (-660 : ℝ) ^ k)) +
        (∑ k ∈ Finset.Ico 1 565, w k * ((((564 : ℕ).choose k * (600 : ℕ).choose (k - 1) : ℕ) : ℝ) * (-660 : ℝ) ^ k)) -
        (w 1 * (10 * (-660 : ℝ)) + w 2 * (11605 * (-660 : ℝ) ^ 2) +
          w 3 * (3362260 * (-660 : ℝ) ^ 3) + w 4 * (259476920 * (-660 : ℝ) ^ 4)) := by
      intro w
      rw [hpad 562 602 563 w (by omega) rfl, hpad 563 601 564 w (by omega) rfl,
        hpad 564 600 565 w (by omega) rfl, ← hcut_w w]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [fuHStarPoly_coeff, if_pos hk]
      split_ifs <;> push_cast <;> ring
    refine ⟨?_, ?_, ?_⟩
    · have h := hsplit_w (fun _ => 1)
      simp only [one_mul] at h
      rw [hev0, h]
      dsimp only [evalFuTriple]
      rw [hs0.1, hs1.1, hs2.1, hs3.1]
      push_cast; ring
    · have h := hsplit_w (fun k => (k : ℝ))
      rw [hev1, h]
      dsimp only [evalFuTriple]
      rw [hs0.2.1, hs1.2.1, hs2.2.1, hs3.2.1]
      push_cast; ring
    · have h := hsplit_w (fun k => (k : ℝ) * ((k : ℝ) - 1))
      rw [hev2, h]
      dsimp only [evalFuTriple]
      rw [hs0.2.2, hs1.2.2, hs2.2.2, hs3.2.2]
      push_cast; ring
  have hnegZ : evalFuTriple.2.1 * evalFuTriple.2.1 < evalFuTriple.1 * evalFuTriple.2.2 :=
    of_decide_eq_true evalFuTriple_neg
  have hnegR : (evalFuTriple.2.1 : ℝ) ^ 2 < (evalFuTriple.1 : ℝ) * (evalFuTriple.2.2 : ℝ) := by
    have : ((evalFuTriple.2.1 * evalFuTriple.2.1 : ℤ) : ℝ) <
        ((evalFuTriple.1 * evalFuTriple.2.2 : ℤ) : ℝ) := by exact_mod_cast hnegZ
    push_cast at this; linarith
  have hnonneg : 0 ≤ (evalFuTriple.2.1 : ℝ) ^ 2 - (evalFuTriple.1 : ℝ) * (evalFuTriple.2.2 : ℝ) := by
    have hmul : (evalFuTriple.2.1 : ℝ) ^ 2 - (evalFuTriple.1 : ℝ) * (evalFuTriple.2.2 : ℝ) =
        (-660 : ℝ) ^ 2 * ((P.derivative.eval (-660 : ℝ)) ^ 2 -
          P.eval (-660 : ℝ) * P.derivative.derivative.eval (-660 : ℝ)) := by
      rw [← hP_eval.1, ← hP_eval.2.1, ← hP_eval.2.2]; ring
    rw [hmul]
    exact mul_nonneg (sq_nonneg _) hlag
  linarith

private lemma fu_counterexample :
    ∃ (n : ℕ) (B : Finset (Finset (Fin n))) (H : Polynomial ℚ),
      1 ≤ n ∧
      IsMatroidBases B ∧
      IsConnectedMatroid B ∧
      matroidRank B Finset.univ = 2 ∧
      H.natDegree ≤ n - 1 ∧
      (∀ t : ℕ, (ehrhartCount B t : ℚ) =
        ∑ k ∈ Finset.range n, H.coeff k * (((t + (n - 1) - k).choose (n - 1) : ℕ) : ℚ)) ∧
      ¬ IsRealRooted H :=
  ⟨1165, rank2Bases 4 561 600, fuHStarPoly, by omega,
    rank2Bases_isMatroid 4 561 600 (by omega) (by omega) (by omega),
    rank2Bases_isConnected 4 561 600 (by omega) (by omega) (by omega),
    rank2Bases_rank_univ 4 561 600 (by omega) (by omega) (by omega),
    fuHStarPoly_natDegree_le, fuHStarPoly_ehrhart, fuHStarPoly_not_realRooted⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_02679_c2.main :=
  ⟨prop61, minimal_matroid_thm, ferroni_counterexample, fu_counterexample⟩
