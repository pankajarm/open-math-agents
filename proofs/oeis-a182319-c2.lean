import OMAStatements.S_oeis_a182319_c2
import Mathlib

/-!
First conjunct: the merged proof proofs/oeis-a182319.lean, copied (it opens the -c2 statement; its
final `OMA.solution` is renamed `parent_main`; same bytes as the fork copy of @CydeWeys).

New: by the parent, sum_k T(n+1,k) t^k is the coefficient of x^(n+1) in
sum_(j <= n) x t prod_(i=1..j) f_i with f_i = (1+x)^i (1+xt) - 1. Each f_i has t-degree at most 1
and no constant term. For j < n-1 the t-degree is too small; for j = n-1 the top t-coefficient is
prod x (1+x)^i, giving n(n-1)/2; for j = n the lowest x-coefficient is prod (t + i), giving
n(n+1)/2. The sum is n^2.
-/

namespace OMA.P_oeis_a182319_c2

open OMA.S_oeis_a182319_c2

private def rowWeight {m : ℕ} (r : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun b : Fin m => r b = true)).card

private def totOnes {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card

private def diagOnes {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => M i i = true)).card

private def ValidMat (m : ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun M =>
    (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true))

private noncomputable def matGF (m : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ M ∈ ValidMat m, PowerSeries.X ^ totOnes M * t ^ diagOnes M

private lemma diagOnes_le_totOnes {m : ℕ} (M : Fin m → Fin m → Bool) :
    diagOnes M ≤ totOnes M := by
  unfold diagOnes totOnes
  refine Finset.card_le_card_of_injOn (fun i => (i, i)) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact (Prod.mk.inj hij).1

private lemma coeff_zero_factor (i : ℕ) :
    PowerSeries.coeff 0 ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) = 0 := by
  simp

private lemma coeff_prod_lt_zero {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (Polynomial ℚ))
    (hf : ∀ i ∈ s, PowerSeries.coeff 0 (f i) = 0) :
    ∀ k < s.card, PowerSeries.coeff k (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    simp at hk
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
    · rw [h0, hf a (Finset.mem_insert_self a s), zero_mul]
    · have hp2 : p.2 < s.card := by omega
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2 hp2, mul_zero]

private lemma coeff_term_eq_zero_of_le {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    PowerSeries.coeff n (PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
  have h1 : PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      PowerSeries.X * (t * ((-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)))) := by
    ring
  rw [h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [PowerSeries.coeff_succ_X_mul]
  have hf : ∀ i ∈ Finset.Icc 1 j,
      PowerSeries.coeff 0 (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) = 0 := by
    intro i _
    simp
  have h0 : PowerSeries.coeff m (∏ i ∈ Finset.Icc 1 j,
      (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
    apply coeff_prod_lt_zero _ _ hf
    simp only [Nat.card_Icc]
    omega
  have ht : t * ((-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) =
      PowerSeries.C (Polynomial.X * (-1 : Polynomial ℚ) ^ j) *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) := by
    simp only [t, map_mul, map_pow, map_neg, map_one]
    ring
  rw [ht, PowerSeries.coeff_C_mul, h0, mul_zero]

private lemma term_neg_pull (j : ℕ) :
    (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      ∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) := by
  have hc : (-1 : PowerSeries (Polynomial ℚ)) ^ j =
      ∏ _i ∈ Finset.Icc 1 j, (-1 : PowerSeries (Polynomial ℚ)) := by
    rw [Finset.prod_const, Nat.card_Icc]
    simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  ring

private lemma rowWeight_succ {m : ℕ} (r : Fin (m + 1) → Bool) :
    rowWeight r = (if r 0 = true then 1 else 0) + rowWeight (fun i : Fin m => r i.succ) := by
  unfold rowWeight
  have hdisj :
      (0 : Fin (m + 1)) ∉ (Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ := by
    simp [Fin.succ_ne_zero]
  have hB : ((Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ).card =
      (Finset.univ.filter (fun i : Fin m => r i.succ = true)).card :=
    Finset.card_image_of_injective _ (Fin.succ_injective _)
  by_cases hr0 : r 0 = true
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => r b = true) =
        insert 0 ((Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ) := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hr0, Fin.succ_ne_zero]
      | succ i => simp [Fin.succ_ne_zero]
    rw [hA, Finset.card_insert_of_notMem hdisj, hB, if_pos hr0]
    dsimp only
    omega
  · have hA : Finset.univ.filter (fun b : Fin (m + 1) => r b = true) =
        (Finset.univ.filter (fun i : Fin m => r i.succ = true)).image Fin.succ := by
      ext b
      cases b using Fin.cases with
      | zero => simp [hr0, Fin.succ_ne_zero]
      | succ i => simp
    rw [hA, hB, if_neg hr0, zero_add]

private lemma prod_one_add_X_eq (m : ℕ) :
    (∑ s : Fin m → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight s) =
      (1 + PowerSeries.X) ^ m := by
  induction m with
  | zero =>
    simp [rowWeight, Finset.univ_unique]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun s => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    calc (∑ s : Fin (m + 1) → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight s)
        = ∑ p : Bool × (Fin m → Bool),
            (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^
              ((if p.1 = true then 1 else 0) + rowWeight p.2) := by
          refine Fintype.sum_equiv e _ _ (fun s => ?_)
          simp only [e, Equiv.coe_fn_mk, rowWeight_succ s]
      _ = ∑ b : Bool, ∑ r : Fin m → Bool,
            (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (if b = true then 1 else 0) *
              (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight r := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add]
      _ = (∑ b : Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (if b = true then 1 else 0)) *
            (∑ r : Fin m → Bool, (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ rowWeight r) := by
          rw [Finset.sum_mul_sum]
      _ = (1 + (PowerSeries.X : PowerSeries (Polynomial ℚ))) * (1 + PowerSeries.X) ^ m := by
          rw [ih, Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
          simp only [pow_one, pow_zero]
          ring
      _ = (1 + (PowerSeries.X : PowerSeries (Polynomial ℚ))) ^ (m + 1) :=
          (pow_succ' _ m).symm

private lemma rowVec_gf (j : ℕ) :
    (∑ r ∈ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true),
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) - 1 := by
  let e : (Fin (j + 2) → Bool) ≃ Bool × (Fin (j + 1) → Bool) :=
    { toFun := fun r => (r 0, fun i => r i.succ)
      invFun := fun p => Fin.cases p.1 p.2
      left_inv := fun r => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hall : (∑ r : Fin (j + 2) → Bool,
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) := by
    calc (∑ r : Fin (j + 2) → Bool,
          PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0))
        = ∑ p : Bool × (Fin (j + 1) → Bool),
            (PowerSeries.X ^ (if p.1 = true then 1 else 0) * t ^ (if p.1 = true then 1 else 0)) *
              PowerSeries.X ^ rowWeight p.2 := by
          refine Fintype.sum_equiv e _ _ (fun r => ?_)
          simp only [e, Equiv.coe_fn_mk, rowWeight_succ r, pow_add]
          ring
      _ = (∑ b : Bool, PowerSeries.X ^ (if b = true then 1 else 0) * t ^ (if b = true then 1 else 0)) *
            (∑ s : Fin (j + 1) → Bool, PowerSeries.X ^ rowWeight s) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = (1 + PowerSeries.X * t) * (1 + PowerSeries.X) ^ (j + 1) := by
          rw [prod_one_add_X_eq (j + 1), Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
          simp only [pow_one, pow_zero]
          ring
      _ = (1 + PowerSeries.X) ^ (j + 1) * (1 + PowerSeries.X * t) := mul_comm _ _
  let r0 : Fin (j + 2) → Bool := fun _ => false
  have hzero_val : PowerSeries.X ^ rowWeight r0 * t ^ (if r0 0 = true then 1 else 0) = 1 := by
    have hrw0 : rowWeight r0 = 0 := by simp [rowWeight, r0]
    simp [r0, hrw0]
  have hpart : Finset.univ = insert r0
      ((Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hex : ∃ b, r b = true
    · exact Or.inr hex
    · left
      ext b
      have hb := not_exists.mp hex b
      cases hrb : r b <;> simp_all [r0]
  have hnotmem : r0 ∉ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true) := by
    simp [r0]
  have hsum_split : (∑ r : Fin (j + 2) → Bool,
      PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) =
      1 + ∑ r ∈ (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true),
        PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0) := by
    calc (∑ r : Fin (j + 2) → Bool,
          PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0))
        = ∑ r ∈ insert r0
            ((Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)),
            PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0) := by
          rw [← hpart]
      _ = 1 + _ := by
          rw [Finset.sum_insert hnotmem, hzero_val]
  rw [hall] at hsum_split
  exact eq_sub_of_add_eq' hsum_split.symm

private lemma matGF_eq (j : ℕ) :
    matGF (j + 1) = PowerSeries.X * t *
      ∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) := by
  induction j with
  | zero =>
    let M₁ : Fin 1 → Fin 1 → Bool := fun _ _ => true
    have hV : ValidMat 1 = {M₁} := by
      ext M
      simp only [ValidMat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hrow⟩
        obtain ⟨b, hb⟩ := hrow 0
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        have hb0 : b = 0 := Subsingleton.elim b 0
        subst hi hj hb0
        exact hb
      · rintro rfl
        exact ⟨fun i j _ => by rw [Subsingleton.elim i j], fun i => ⟨i, rfl⟩⟩
    have ht1 : totOnes M₁ = 1 := by
      simp [totOnes, M₁]
    have hd1 : diagOnes M₁ = 1 := by
      simp [diagOnes, M₁]
    simp [matGF, hV, ht1, hd1]
  | succ j ih =>
    let RowVec := (Finset.univ : Finset (Fin (j + 2) → Bool)).filter (fun r => ∃ b, r b = true)
    let combine (r : Fin (j + 2) → Bool) (M' : Fin (j + 1) → Fin (j + 1) → Bool) :
        Fin (j + 2) → Fin (j + 2) → Bool :=
      Fin.cases r (fun a' => Fin.cases false (fun b' => M' a' b'))
    have hcomb_inj : ∀ p₁ ∈ RowVec ×ˢ ValidMat (j + 1), ∀ p₂ ∈ RowVec ×ˢ ValidMat (j + 1),
        combine p₁.1 p₁.2 = combine p₂.1 p₂.2 → p₁ = p₂ := by
      intro ⟨r₁, M₁⟩ _ ⟨r₂, M₂⟩ _ heq
      have hr : r₁ = r₂ := by
        ext b
        have := congrFun (congrFun heq 0) b
        simpa [combine] using this
      have hM : M₁ = M₂ := by
        ext a b
        have := congrFun (congrFun heq a.succ) b.succ
        simpa [combine] using this
      rw [hr, hM]
    have hbij : ValidMat (j + 2) = (RowVec ×ˢ ValidMat (j + 1)).image (fun p => combine p.1 p.2) := by
      ext M
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, ValidMat, Finset.mem_filter,
        Finset.mem_univ, true_and, RowVec]
      constructor
      · rintro ⟨hup, hrow⟩
        let r : Fin (j + 2) → Bool := M 0
        let M' : Fin (j + 1) → Fin (j + 1) → Bool := fun a b => M a.succ b.succ
        refine ⟨r, M', ⟨hrow 0, ?_, ?_⟩, ?_⟩
        · intro a b hab
          exact Fin.succ_le_succ_iff.mp (hup a.succ b.succ hab)
        · intro a
          obtain ⟨b, hb⟩ := hrow a.succ
          cases b using Fin.cases with
          | zero =>
            have := hup a.succ 0 hb
            exact absurd this (by simp)
          | succ b' => exact ⟨b', hb⟩
        · ext a b
          cases a using Fin.cases with
          | zero => rfl
          | succ a' =>
            cases b using Fin.cases with
            | zero =>
              simp only [combine, Fin.cases_succ, Fin.cases_zero]
              cases h0 : M a'.succ 0
              · rfl
              · exact absurd (hup a'.succ 0 h0) (by simp)
            | succ b' => rfl
      · rintro ⟨r, M', ⟨hr, hup', hrow'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro a b hab
          cases a using Fin.cases with
          | zero => exact Fin.zero_le b
          | succ a' =>
            cases b using Fin.cases with
            | zero => simp [combine] at hab
            | succ b' => exact Fin.succ_le_succ_iff.mpr (hup' a' b' (by simpa [combine] using hab))
        · intro a
          cases a using Fin.cases with
          | zero => exact hr
          | succ a' =>
            obtain ⟨b', hb'⟩ := hrow' a'
            exact ⟨b'.succ, by simpa [combine] using hb'⟩
    have htot : ∀ r M', totOnes (combine r M') = rowWeight r + totOnes M' := by
      intro r M'
      unfold totOnes rowWeight
      let S_all := Finset.univ.filter (fun p : Fin (j + 2) × Fin (j + 2) => combine r M' p.1 p.2 = true)
      let S_top := (Finset.univ.filter (fun b : Fin (j + 2) => r b = true)).image
        (fun b => ((0 : Fin (j + 2)), b))
      let S_sub := (Finset.univ.filter (fun p : Fin (j + 1) × Fin (j + 1) => M' p.1 p.2 = true)).image
        (fun p => (p.1.succ, p.2.succ))
      have hdisj : Disjoint S_top S_sub := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S_top, S_sub, Finset.mem_image] at hx1 hx2
        obtain ⟨b, _, rfl⟩ := hx1
        obtain ⟨p, _, hp⟩ := hx2
        exact Fin.succ_ne_zero p.1 (congrArg Prod.fst hp)
      have hunion : S_all = S_top ∪ S_sub := by
        ext ⟨a, b⟩
        simp only [S_all, S_top, S_sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Prod.exists]
        cases a using Fin.cases with
        | zero =>
          constructor
          · intro h
            exact Or.inl ⟨b, by simpa [combine] using h, rfl⟩
          · rintro (⟨b', hb', hmk⟩ | ⟨a', b', _, hmk⟩)
            · have hb : b' = b := (Prod.mk.inj hmk).2
              subst hb
              simpa [combine] using hb'
            · exact absurd (congrArg Prod.fst hmk) (Fin.succ_ne_zero a')
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            constructor
            · intro h; simp [combine] at h
            · rintro (⟨_, _, hmk⟩ | ⟨a'', b'', _, hmk⟩)
              · exact absurd (congrArg Prod.fst hmk).symm (Fin.succ_ne_zero a')
              · exact absurd (congrArg Prod.snd hmk) (Fin.succ_ne_zero b'')
          | succ b' =>
            constructor
            · intro h
              exact Or.inr ⟨a', b', by simpa [combine] using h, rfl⟩
            · rintro (⟨_, _, hmk⟩ | ⟨a'', b'', hp, hmk⟩)
              · exact absurd (congrArg Prod.fst hmk).symm (Fin.succ_ne_zero a')
              · have ha : a'' = a' := Fin.succ_injective _ (Prod.mk.inj hmk).1
                have hb : b'' = b' := Fin.succ_injective _ (Prod.mk.inj hmk).2
                subst ha hb
                simpa [combine] using hp
      change S_all.card = (Finset.univ.filter (fun b : Fin (j + 2) => r b = true)).card +
        (Finset.univ.filter (fun p : Fin (j + 1) × Fin (j + 1) => M' p.1 p.2 = true)).card
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rw [Finset.card_image_of_injective _ (fun p q h =>
        Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1)
          (Fin.succ_injective _ (Prod.mk.inj h).2))]
    have hdiag : ∀ r M', diagOnes (combine r M') = (if r 0 = true then 1 else 0) + diagOnes M' := by
      intro r M'
      unfold diagOnes
      let D_all := Finset.univ.filter (fun i : Fin (j + 2) => combine r M' i i = true)
      let D_sub := (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).image Fin.succ
      have hdisj : (0 : Fin (j + 2)) ∉ D_sub := by simp [D_sub, Fin.succ_ne_zero]
      have hcard_sub : D_sub.card = (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card :=
        Finset.card_image_of_injective _ (Fin.succ_injective _)
      by_cases hr0 : r 0 = true
      · have hD : D_all = insert 0 D_sub := by
          ext i
          cases i using Fin.cases with
          | zero => simp [D_all, D_sub, combine, hr0]
          | succ i' => simp [D_all, D_sub, combine]
        change D_all.card = (if r 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card
        rw [hD, Finset.card_insert_of_notMem hdisj, hcard_sub, if_pos hr0]
        omega
      · have hD : D_all = D_sub := by
          ext i
          cases i using Fin.cases with
          | zero => simp [D_all, D_sub, combine, hr0]
          | succ i' => simp [D_all, D_sub, combine]
        change D_all.card = (if r 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin (j + 1) => M' i i = true)).card
        rw [hD, hcard_sub, if_neg hr0, zero_add]
    have hgf_step : matGF (j + 2) =
        (∑ r ∈ RowVec, PowerSeries.X ^ rowWeight r * t ^ (if r 0 = true then 1 else 0)) *
          matGF (j + 1) := by
      unfold matGF
      rw [hbij, Finset.sum_image hcomb_inj, Finset.sum_product]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun M' _ => ?_
      rw [htot r M', hdiag r M', pow_add, pow_add]
      ring
    rw [hgf_step, rowVec_gf j, ih]
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
    rw [hIcc, Finset.prod_insert hnot]
    ring

private lemma coeff_matGF (n m : ℕ) :
    PowerSeries.coeff n (matGF m) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k)).card : ℚ) *
          Polynomial.X ^ k := by
  unfold matGF
  rw [map_sum]
  have hterm : ∀ M : Fin m → Fin m → Bool,
      PowerSeries.coeff n (PowerSeries.X ^ totOnes M * t ^ diagOnes M) =
        if totOnes M = n then Polynomial.X ^ diagOnes M else 0 := by
    intro M
    have ht : t ^ diagOnes M = PowerSeries.C (Polynomial.X ^ diagOnes M) := by
      simp [t]
    rw [ht, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : totOnes M = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, ← Finset.sum_filter]
  have hpartition : (ValidMat m).filter (fun M => totOnes M = n) =
      ((Finset.range (n + 1)).biUnion fun k =>
        (ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hM, htot⟩
      refine ⟨diagOnes M, ?_, hM, htot, rfl⟩
      have := diagOnes_le_totOnes M
      omega
    · rintro ⟨k, _, hM, htot, _⟩
      exact ⟨hM, htot⟩
  rw [hpartition, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ M ∈ (ValidMat m).filter (fun M => totOnes M = n ∧ diagOnes M = k),
        Polynomial.X ^ diagOnes M = (Polynomial.X ^ k : Polynomial ℚ) := by
      intro M hM
      rw [(Finset.mem_filter.mp hM).2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ)]
  · intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    have hk₁ := (Finset.mem_filter.mp hM₁).2.2
    have hk₂ := (Finset.mem_filter.mp hM₂).2.2
    exact hne (hk₁.symm.trans hk₂)

end OMA.P_oeis_a182319_c2

open OMA.S_oeis_a182319_c2 OMA.P_oeis_a182319_c2 in
private theorem parent_main :
    ∀ n : ℕ, 1 ≤ n → ∀ J : ℕ, n ≤ J →
      PowerSeries.coeff n (G J) =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℚ) * Polynomial.X ^ k := by
  intro n hn J hJ
  have hG_split : G J =
      (∑ j ∈ Finset.range n, PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) +
      (∑ j ∈ Finset.Ico n J, PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) := by
    unfold G
    rw [Finset.mul_sum]
    have hr : Finset.range J = Finset.range n ∪ Finset.Ico n J := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_union]
    · simp_rw [mul_assoc]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
  rw [hG_split, map_add, map_sum, map_sum]
  have htail : ∑ j ∈ Finset.Ico n J,
      PowerSeries.coeff n (PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact coeff_term_eq_zero_of_le hn (Finset.mem_Ico.mp hj).1
  rw [htail, add_zero]
  have hhead : ∀ j : ℕ,
      PowerSeries.X * t * (-1 : PowerSeries (Polynomial ℚ)) ^ j *
        ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t)) =
      matGF (j + 1) := by
    intro j
    rw [mul_assoc, term_neg_pull j, ← matGF_eq j]
  simp_rw [hhead, coeff_matGF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrange : Finset.range (n + 1) = insert 0 ((Finset.range n).image (· + 1)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hm
      cases m with
      | zero => exact Or.inl rfl
      | succ m' => exact Or.inr ⟨m', by omega, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
  have h0not : 0 ∉ (Finset.range n).image (· + 1) := by simp
  have hT_eq : T n k = ∑ j ∈ Finset.range n,
      ((ValidMat (j + 1)).filter (fun M => totOnes M = n ∧ diagOnes M = k)).card := by
    unfold T
    rw [hrange, Finset.sum_insert h0not, Finset.sum_image (fun a _ b _ h => by omega)]
    have hm0 : ((Finset.univ : Finset (Fin 0 → Fin 0 → Bool)).filter (fun M =>
        (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true) ∧
        (Finset.univ.filter (fun p : Fin 0 × Fin 0 => M p.1 p.2 = true)).card = n ∧
        (Finset.univ.filter (fun i => M i i = true)).card = k)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro M _ ⟨_, _, htot, _⟩
      simp at htot
      omega
    rw [hm0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ValidMat, Finset.filter_filter]
    simp only [totOnes, diagOnes, and_assoc]
  rw [hT_eq, Nat.cast_sum, map_sum, Finset.sum_mul]

namespace Extra182

open OMA.S_oeis_a182319_c2

/-- every x-coefficient has t-degree at most a -/
def TB (f : PowerSeries (Polynomial ℚ)) (a : ℕ) : Prop := ∀ p, (PowerSeries.coeff p f).natDegree ≤ a

noncomputable def Ld (d : ℕ) (f : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun p => (PowerSeries.coeff p f).coeff d

lemma TB_mono {f : PowerSeries (Polynomial ℚ)} {a b : ℕ} (h : TB f a) (hab : a ≤ b) : TB f b :=
  fun p => (h p).trans hab

lemma TB_mul {f g : PowerSeries (Polynomial ℚ)} {a b : ℕ} (hf : TB f a) (hg : TB g b) :
    TB (f * g) (a + b) ∧ Ld (a + b) (f * g) = Ld a f * Ld b g := by
  constructor
  · intro p
    rw [PowerSeries.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun x _ => ?_)
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hf _) (hg _))
  · ext p
    simp only [Ld, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le (hf _) (hg _)

lemma TB_add {f g : PowerSeries (Polynomial ℚ)} {a : ℕ} (hf : TB f a) (hg : TB g a) : TB (f + g) a := by
  intro p
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf p) (hg p))

lemma TB_sub {f g : PowerSeries (Polynomial ℚ)} {a : ℕ} (hf : TB f a) (hg : TB g a) : TB (f - g) a := by
  intro p
  rw [map_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hf p) (hg p))

lemma TB_one : TB (1 : PowerSeries (Polynomial ℚ)) 0 := by
  intro p
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

lemma TB_X : TB (PowerSeries.X : PowerSeries (Polynomial ℚ)) 0 := by
  intro p
  rw [PowerSeries.coeff_X]
  split_ifs <;> simp

lemma TB_t : TB t 1 := by
  intro p
  simp only [t, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma Ld_add (d : ℕ) (f g : PowerSeries (Polynomial ℚ)) : Ld d (f + g) = Ld d f + Ld d g := by
  ext p; simp [Ld]

lemma Ld_sub (d : ℕ) (f g : PowerSeries (Polynomial ℚ)) : Ld d (f - g) = Ld d f - Ld d g := by
  ext p; simp [Ld]

lemma Ld0_one : Ld 0 (1 : PowerSeries (Polynomial ℚ)) = 1 := by
  ext p; simp only [Ld, PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs <;> simp

lemma Ld1_one : Ld 1 (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  ext p; simp only [Ld, PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs <;> simp [Polynomial.coeff_one]

lemma Ld0_X : Ld 0 (PowerSeries.X : PowerSeries (Polynomial ℚ)) = PowerSeries.X := by
  ext p; simp only [Ld, PowerSeries.coeff_mk, PowerSeries.coeff_X]; split_ifs <;> simp

lemma Ld1_t : Ld 1 t = 1 := by
  ext p; simp only [Ld, t, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma pow_TB (i : ℕ) : TB ((1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ i) 0 ∧
    Ld 0 ((1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ i) = (1 + PowerSeries.X) ^ i := by
  induction i with
  | zero => exact ⟨TB_one, by simpa using Ld0_one⟩
  | succ i ih =>
    have h1 : TB (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) 0 := TB_add TB_one TB_X
    have := TB_mul ih.1 h1
    rw [pow_succ, pow_succ]
    refine ⟨this.1, ?_⟩
    rw [this.2, ih.2, Ld_add, Ld0_one, Ld0_X]

lemma fac_TB (i : ℕ) :
    TB ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 : PowerSeries (Polynomial ℚ)) 1 ∧
    Ld 1 ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 : PowerSeries (Polynomial ℚ)) =
      PowerSeries.X * (1 + PowerSeries.X) ^ i := by
  have hXt := TB_mul TB_X TB_t
  rw [zero_add] at hXt
  have h2 : TB (1 + PowerSeries.X * t : PowerSeries (Polynomial ℚ)) 1 := TB_add (TB_mono TB_one (by norm_num)) hXt.1
  have hm := TB_mul (pow_TB i).1 h2
  rw [zero_add] at hm
  refine ⟨TB_sub hm.1 (TB_mono TB_one (by norm_num)), ?_⟩
  rw [Ld_sub, hm.2, (pow_TB i).2, Ld_add, Ld1_one, hXt.2, Ld0_X, Ld1_t]
  ring

lemma prod_TB (j : ℕ) :
    TB (∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) : PowerSeries (Polynomial ℚ)) j ∧
    Ld j (∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) : PowerSeries (Polynomial ℚ)) =
      ∏ i ∈ Finset.Icc 1 j, (PowerSeries.X * (1 + PowerSeries.X) ^ i) := by
  induction j with
  | zero => simpa using ⟨TB_one, Ld0_one⟩
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have := TB_mul ih.1 (fac_TB (j + 1)).1
    exact ⟨this.1, by rw [this.2, ih.2, (fac_TB (j + 1)).2]⟩


lemma sum_Icc_two (n : ℕ) : 2 * (∑ i ∈ Finset.Icc 1 n, (i : ℚ)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast; ring

lemma polyQ (n : ℕ) (hn : 1 ≤ n) :
    2 * (∏ i ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (i : ℚ))).coeff (n - 1) =
      (n : ℚ) * (n + 1) := by
  rw [Finset.prod_X_add_C_coeff _ _ (by simp)]
  have hc : (Finset.Icc 1 n).card - (n - 1) = 1 := by simp; omega
  rw [hc, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  exact sum_Icc_two n

lemma coeff01_pow (i : ℕ) : PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ i) = 1 ∧
    PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ i) = (i : Polynomial ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (i + 1) =
        (1 + PowerSeries.X) ^ i + PowerSeries.X * (1 + PowerSeries.X) ^ i := by ring
    rw [h, map_add, map_add, PowerSeries.coeff_succ_X_mul, ih.2, ih.1]
    simp

lemma coeff1_fac (i : ℕ) :
    PowerSeries.coeff 1 ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 : PowerSeries (Polynomial ℚ)) =
      Polynomial.X + Polynomial.C (i : ℚ) := by
  have h : ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 : PowerSeries (Polynomial ℚ)) =
      (1 + PowerSeries.X) ^ i + PowerSeries.X * (PowerSeries.C Polynomial.X *
        (1 + PowerSeries.X) ^ i) - 1 := by simp only [t]; ring
  rw [h, map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
    (coeff01_pow i).1, (coeff01_pow i).2]
  simp [add_comm]

lemma coeff0_fac (i : ℕ) :
    PowerSeries.coeff 0 ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 : PowerSeries (Polynomial ℚ)) = 0 := by
  simp

lemma coeff_n_prod (n : ℕ) :
    PowerSeries.coeff n
      (∏ i ∈ Finset.Icc 1 n, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) : PowerSeries (Polynomial ℚ)) =
      ∏ i ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (i : ℚ)) := by
  set f : ℕ → PowerSeries (Polynomial ℚ) := fun i => (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1 with hf
  have hsplit : ∀ i, f i = PowerSeries.X * PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) (f i)) := by
    intro i
    ext p
    cases p with
    | zero => simp [hf]
    | succ p => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  rw [Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hf]
  exact coeff1_fac i

lemma coeff1_pow_q (s : ℕ) : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℚ) ^ s) = s ∧
    PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries ℚ) ^ s) = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : (1 + PowerSeries.X : PowerSeries ℚ) ^ (s + 1) =
        (1 + PowerSeries.X) ^ s + PowerSeries.X * (1 + PowerSeries.X) ^ s := by ring
    rw [h, map_add, map_add, PowerSeries.coeff_succ_X_mul, ih.2, ih.1]
    simp

lemma coeff_Ld_prod (j : ℕ) :
    2 * PowerSeries.coeff (j + 1)
      (∏ i ∈ Finset.Icc 1 j, (PowerSeries.X * (1 + PowerSeries.X) ^ i) : PowerSeries ℚ) =
      j * (j + 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    show j + 1 - j = 1 by omega, (coeff1_pow_q _).1]
  have := sum_Icc_two j
  push_cast at this ⊢
  exact this

private lemma extra (m : ℕ) : T (m + 2) (m + 1) = (m + 1) ^ 2 := by
  have hm := parent_main (m + 2) (by omega) (m + 2) le_rfl
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff (m + 1)) hm
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_ite_eq (Finset.range (m + 2 + 1)) (m + 1) (fun k => (T (m + 2) k : ℚ)),
    if_pos (by simp)] at hc
  have hG : G (m + 2) = ∑ j ∈ Finset.range (m + 2), PowerSeries.X * (PowerSeries.C Polynomial.X *
      ∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1)) := by
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc, OMA.P_oeis_a182319_c2.term_neg_pull j, t]
  rw [hG, map_sum, Polynomial.finsetSum_coeff] at hc
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul] at hc
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hc
  have hlow : ∑ j ∈ Finset.range m, (PowerSeries.coeff (m + 1)
      (∏ i ∈ Finset.Icc 1 j, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) :
        PowerSeries (Polynomial ℚ))).coeff m = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((prod_TB j).1 _) hj')
  have hmid : 2 * (PowerSeries.coeff (m + 1)
      (∏ i ∈ Finset.Icc 1 m, ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) :
        PowerSeries (Polynomial ℚ))).coeff m = (m : ℚ) * (m + 1) := by
    have h := coeff_Ld_prod m
    rw [← (prod_TB m).2] at h
    simpa [Ld, PowerSeries.coeff_mk] using h
  have htop : 2 * (PowerSeries.coeff (m + 1)
      (∏ i ∈ Finset.Icc 1 (m + 1), ((1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t) - 1) :
        PowerSeries (Polynomial ℚ))).coeff m = ((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) + 1) := by
    rw [coeff_n_prod (m + 1)]
    exact polyQ (m + 1) (by omega)
  rw [hlow, zero_add] at hc
  have hq : (T (m + 2) (m + 1) : ℚ) = ((m + 1) ^ 2 : ℕ) := by
    rw [← hc]
    push_cast at htop ⊢
    linarith
  exact_mod_cast hq

theorem T_succ_diag (n : ℕ) (hn : 1 ≤ n) : T (n + 1) n = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact extra m

end Extra182

theorem OMA.solution : type_of% @OMA.S_oeis_a182319_c2.main :=
  ⟨parent_main, Extra182.T_succ_diag⟩
