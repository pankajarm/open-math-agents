import OMAStatements.S_oeis_a056243_c2
import Mathlib

namespace OMA.A056243C2
open OMA.S_oeis_a056243_c2 Finset Polynomial
open Classical

def QC {n k : ℕ} (f : Fin n → Fin k) : Prop :=
  ∀ a b c : Fin n, a ≤ b → b ≤ c → f b ≤ f a ∨ f b ≤ f c

theorem isOC_iff {n k : ℕ} (f : Fin n → Fin k) :
    IsOrderConsecutive f ↔ Function.Surjective f ∧ QC f := by
  refine and_congr Iff.rfl ⟨fun h a b c hab hbc => ?_, fun h j a b c hab hbc ha hc => ?_⟩
  · have := h (max (f a) (f c)) a b c hab hbc (le_max_left _ _) (le_max_right _ _)
    exact le_max_iff.mp this
  · rcases h a b c hab hbc with h1 | h1
    · exact h1.trans ha
    · exact h1.trans hc

noncomputable def OC (n k : ℕ) : Finset (Fin n → Fin k) :=
  univ.filter fun f => Function.Surjective f ∧ QC f

theorem mem_OC {n k : ℕ} (f : Fin n → Fin k) :
    f ∈ OC n k ↔ Function.Surjective f ∧ QC f := by
  simp [OC]

theorem count_eq (n k : ℕ) : orderConsecutiveCount n k = (OC n k).card := by
  classical
  rw [orderConsecutiveCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext f
  simp [mem_OC, isOC_iff]

theorem qc_cons_top {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    QC (Fin.cons (Fin.last k) f : Fin (n + 1) → Fin (k + 1)) ↔ QC f := by
  constructor
  · intro h a b c hab hbc
    have := h a.succ b.succ c.succ (Fin.succ_le_succ_iff.mpr hab) (Fin.succ_le_succ_iff.mpr hbc)
    simpa using this
  · intro h a b c hab hbc
    induction a using Fin.cases with
    | zero => left; exact Fin.le_last _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b =>
        induction c using Fin.cases with
        | zero => exact absurd hbc (by simp)
        | succ c =>
          simpa using h a b c (Fin.succ_le_succ_iff.mp hab) (Fin.succ_le_succ_iff.mp hbc)

theorem surj_cons_top {n k : ℕ} (f : Fin n → Fin (k + 1)) (h : ∃ i, f i = Fin.last k) :
    Function.Surjective (Fin.cons (Fin.last k) f : Fin (n + 1) → Fin (k + 1)) ↔
      Function.Surjective f := by
  constructor
  · intro hs y
    by_cases hy : y = Fin.last k
    · subst hy; exact h
    · obtain ⟨j, hj⟩ := hs y
      induction j using Fin.cases with
      | zero => exact absurd hj.symm (by simpa using hy)
      | succ i => exact ⟨i, by simpa using hj⟩
  · intro hs y
    obtain ⟨i, hi⟩ := hs y
    exact ⟨i.succ, by simpa using hi⟩

theorem surj_cons_castSucc {n k : ℕ} (g : Fin n → Fin (k + 1)) :
    Function.Surjective
        (Fin.cons (Fin.last (k + 1)) (Fin.castSucc ∘ g) : Fin (n + 1) → Fin (k + 2)) ↔
      Function.Surjective g := by
  constructor
  · intro hs y
    obtain ⟨j, hj⟩ := hs (Fin.castSucc y)
    induction j using Fin.cases with
    | zero => exact absurd hj (by simpa using (Fin.castSucc_lt_last y).ne')
    | succ i => exact ⟨i, by simpa using hj⟩
  · intro hs y
    induction y using Fin.lastCases with
    | last => exact ⟨0, by simp⟩
    | cast y =>
      obtain ⟨i, hi⟩ := hs y
      exact ⟨i.succ, by simp [hi]⟩

theorem qc_castSucc {n k : ℕ} (g : Fin n → Fin (k + 1)) :
    QC (Fin.castSucc ∘ g) ↔ QC g := by
  simp [QC]

theorem qc_rev {n k : ℕ} (f : Fin n → Fin k) : QC (f ∘ Fin.rev) ↔ QC f := by
  constructor
  · intro h a b c hab hbc
    have := h c.rev b.rev a.rev (Fin.rev_le_rev.mpr hbc) (Fin.rev_le_rev.mpr hab)
    simp only [Function.comp, Fin.rev_rev] at this
    exact this.symm
  · intro h a b c hab hbc
    exact (h c.rev b.rev a.rev (Fin.rev_le_rev.mpr hbc) (Fin.rev_le_rev.mpr hab)).symm


theorem top_of {n k : ℕ} (f : Fin (n + 1) → Fin (k + 1)) (hf : f ∈ OC (n + 1) (k + 1))
    (h : f (Fin.last n) ≠ Fin.last k) : f 0 = Fin.last k := by
  rw [mem_OC] at hf
  by_contra h0
  obtain ⟨i, hi⟩ := hf.1 (Fin.last k)
  rcases hf.2 0 i (Fin.last n) (Fin.zero_le _) (Fin.le_last _) with h1 | h1
  · rw [hi] at h1; exact h0 (le_antisymm (Fin.le_last _) h1)
  · rw [hi] at h1; exact h (le_antisymm (Fin.le_last _) h1)

theorem card_head {n k : ℕ} (R : (Fin (n + 1) → Fin (k + 1)) → Prop) :
    ((OC (n + 1) (k + 1)).filter (fun f => f 0 = Fin.last k ∧ R f)).card =
      (univ.filter (fun f' : Fin n → Fin (k + 1) => QC f' ∧
        Function.Surjective (Fin.cons (Fin.last k) f' : Fin (n + 1) → Fin (k + 1)) ∧
        R (Fin.cons (Fin.last k) f'))).card := by
  apply Finset.card_nbij' (fun f => Fin.tail f) (fun f' => Fin.cons (Fin.last k) f')
  · intro f hf
    simp only [coe_filter, mem_OC, Set.mem_ofPred_eq] at hf
    have e : (Fin.cons (Fin.last k) (Fin.tail f) : Fin (n + 1) → Fin (k + 1)) = f := by
      rw [← hf.2.1]; exact Fin.cons_self_tail f
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, e]
    refine ⟨?_, hf.1.1, hf.2.2⟩
    rw [← qc_cons_top, e]; exact hf.1.2
  · intro f' hf'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf'
    simp only [coe_filter, mem_OC, Set.mem_ofPred_eq, Fin.cons_zero]
    exact ⟨⟨hf'.2.1, (qc_cons_top f').mpr hf'.1⟩, trivial, hf'.2.2⟩
  · intro f hf
    simp only [coe_filter, mem_OC, Set.mem_ofPred_eq] at hf
    simp only
    rw [← hf.2.1]; exact Fin.cons_self_tail f
  · intro f' _
    simp

theorem card_split {n k : ℕ} (R : (Fin n → Fin (k + 2)) → Prop) :
    (univ.filter (fun f' : Fin n → Fin (k + 2) => QC f' ∧
        Function.Surjective (Fin.cons (Fin.last (k + 1)) f' : Fin (n + 1) → Fin (k + 2)) ∧
        R f')).card =
      ((OC n (k + 2)).filter R).card +
        ((OC n (k + 1)).filter (fun g => R (Fin.castSucc ∘ g))).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun f' => ∃ i, f' i = Fin.last (k + 1))]
  congr 1
  · congr 1
    ext f'
    simp only [mem_filter, mem_univ, true_and, mem_OC]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨(surj_cons_top f' h4).mp h2, h1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, (surj_cons_top f' (h1 _)).mpr h1, h3⟩, h1 _⟩
  · symm
    apply Finset.card_bij (fun g _ => Fin.castSucc ∘ g)
    · intro g hg
      simp only [mem_filter, mem_OC] at hg
      simp only [mem_filter, mem_univ, true_and, not_exists, Function.comp]
      refine ⟨⟨(qc_castSucc g).mpr hg.1.2, (surj_cons_castSucc g).mpr hg.1.1, hg.2⟩, ?_⟩
      intro i; exact (Fin.castSucc_lt_last _).ne
    · intro g₁ _ g₂ _ h
      funext i
      exact Fin.castSucc_injective _ (congrFun h i)
    · intro f' hf'
      simp only [mem_filter, mem_univ, true_and, not_exists] at hf'
      refine ⟨fun i => (f' i).castPred (hf'.2 i), ?_, ?_⟩
      · have e : (Fin.castSucc ∘ fun i => (f' i).castPred (hf'.2 i)) = f' := by
          funext i; simp
        simp only [mem_filter, mem_OC]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← surj_cons_castSucc, e]; exact hf'.1.2.1
        · rw [← qc_castSucc, e]; exact hf'.1.1
        · rw [e]; exact hf'.1.2.2
      · funext i; simp

theorem card_rev {n k : ℕ} (x : Fin k) :
    ((OC (n + 1) k).filter (fun f => f 0 ≠ x)).card =
      ((OC (n + 1) k).filter (fun f => f (Fin.last n) ≠ x)).card := by
  apply Finset.card_nbij' (fun f => f ∘ Fin.rev) (fun f => f ∘ Fin.rev)
  · intro f hf
    simp only [coe_filter, mem_OC, Set.mem_ofPred_eq] at hf ⊢
    refine ⟨⟨hf.1.1.comp Fin.rev_surjective, (qc_rev f).mpr hf.1.2⟩, ?_⟩
    simpa using hf.2
  · intro f hf
    simp only [coe_filter, mem_OC, Set.mem_ofPred_eq] at hf ⊢
    refine ⟨⟨hf.1.1.comp Fin.rev_surjective, (qc_rev f).mpr hf.1.2⟩, ?_⟩
    simpa using hf.2
  · intro f _; funext i; simp
  · intro f _; funext i; simp


noncomputable def Cl (n k : ℕ) : ℕ :=
  ((OC (n + 1) (k + 1)).filter (fun f => f (Fin.last n) ≠ Fin.last k)).card

theorem rec1 (n k : ℕ) :
    (OC (n + 1) (k + 2)).card = (OC n (k + 2)).card + (OC n (k + 1)).card + Cl n (k + 1) := by
  rw [← Finset.card_filter_add_card_filter_not (s := OC (n + 1) (k + 2))
    (fun f => f 0 = Fin.last (k + 1)), card_rev, Cl]
  congr 1
  have h1 := card_head (n := n) (k := k + 1) (fun _ => True)
  have h2 := card_split (n := n) (k := k) (fun _ => True)
  simp only [and_true] at h1 h2
  rw [h1, h2]
  simp

theorem rec2 (n k : ℕ) : Cl (n + 1) (k + 1) = Cl n (k + 1) + (OC (n + 1) (k + 1)).card := by
  have e : (OC (n + 2) (k + 2)).filter (fun f => f (Fin.last (n + 1)) ≠ Fin.last (k + 1)) =
      (OC (n + 2) (k + 2)).filter
        (fun f => f 0 = Fin.last (k + 1) ∧ f (Fin.last (n + 1)) ≠ Fin.last (k + 1)) := by
    apply Finset.filter_congr
    intro f hf
    exact ⟨fun h => ⟨top_of f hf h, h⟩, fun h => h.2⟩
  have h1 := card_head (n := n + 1) (k := k + 1)
    (fun f => f (Fin.last (n + 1)) ≠ Fin.last (k + 1))
  have h2 := card_split (n := n + 1) (k := k) (fun f' => f' (Fin.last n) ≠ Fin.last (k + 1))
  have e2 : ∀ f' : Fin (n + 1) → Fin (k + 2),
      (Fin.cons (Fin.last (k + 1)) f' : Fin (n + 2) → Fin (k + 2)) (Fin.last (n + 1)) =
        f' (Fin.last n) := by
    intro f'
    have := Fin.cons_succ (α := fun _ => Fin (k + 2)) (Fin.last (k + 1)) f' (Fin.last n)
    rwa [Fin.succ_last] at this
  simp only [e2] at h1
  have h3 : ((OC (n + 1) (k + 1)).filter
      (fun g => (Fin.castSucc ∘ g) (Fin.last n) ≠ Fin.last (k + 1))).card =
        (OC (n + 1) (k + 1)).card := by
    congr 1
    apply Finset.filter_true_of_mem
    intro g _
    exact (Fin.castSucc_lt_last _).ne
  calc Cl (n + 1) (k + 1)
      = ((OC (n + 2) (k + 2)).filter
        (fun f => f 0 = Fin.last (k + 1) ∧ f (Fin.last (n + 1)) ≠ Fin.last (k + 1))).card := by
        rw [Cl, e]
    _ = (univ.filter (fun f' : Fin (n + 1) → Fin (k + 2) => QC f' ∧
          Function.Surjective (Fin.cons (Fin.last (k + 1)) f' : Fin (n + 2) → Fin (k + 2)) ∧
          f' (Fin.last n) ≠ Fin.last (k + 1))).card := by
        convert h1 using 2; ext; simp
    _ = Cl n (k + 1) + (OC (n + 1) (k + 1)).card := by
        rw [Cl, ← h3]; convert h2 using 3 <;> (ext; simp)

theorem base1 (n : ℕ) : (OC (n + 1) 1).card = 1 := by
  have : OC (n + 1) 1 = univ := by
    apply Finset.eq_univ_of_forall
    intro f
    rw [mem_OC]
    refine ⟨fun y => ⟨0, Subsingleton.elim _ _⟩, fun a b c _ _ => Or.inl (le_of_eq (Subsingleton.elim _ _))⟩
  rw [this, Finset.card_univ]
  simp

theorem base0 {n k : ℕ} (h : n < k) : (OC n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_OC] at hf
  have := Fintype.card_le_of_surjective f hf.1
  simp at this
  omega

theorem cl0 {n k : ℕ} (h : n < k) : Cl n k = 0 := by
  have : Cl n k ≤ (OC (n + 1) (k + 1)).card := Finset.card_filter_le _ _
  rw [base0 (by omega)] at this
  omega

theorem diag0 (n : ℕ) : (OC (n + 1) (n + 1)).card = 2 ^ n := by
  induction n with
  | zero => exact base1 0
  | succ n ih =>
    rw [rec1 (n + 1) n, base0 (by omega), rec2 n n, cl0 (by omega), ih]
    ring

theorem diag1 (m : ℕ) : 2 * (OC (m + 2) (m + 1)).card = (3 * m + 2) * 2 ^ m := by
  induction m with
  | zero => rw [base1 1]; norm_num
  | succ m ih =>
    rw [rec1 (m + 2) m, rec2 (m + 1) m, rec2 m m, cl0 (by omega), diag0, diag0 m]
    rw [pow_succ]
    nlinarith

theorem diag2 (m : ℕ) : 8 * (OC (m + 3) (m + 1)).card = 2 ^ m * (9 * m ^ 2 + 19 * m + 8) := by
  induction m with
  | zero => rw [base1 2]; norm_num
  | succ m ih =>
    rw [rec1 (m + 3) m, rec2 (m + 2) m, rec2 (m + 1) m, rec2 m m, cl0 (by omega), diag0]
    have h1 := diag1 (m + 1)
    have h2 := diag1 m
    have h0 := diag0 (m + 1)
    rw [pow_succ] at h1 ⊢
    nlinarith


theorem K (m : ℕ) : 8 * a (m + 3) = 2 ^ m * (9 * m ^ 2 + 19 * m + 8) := by
  have : a (m + 3) = ((X + 1) ^ (m + 2) * (X + C 2 : ℤ[X]) ^ m).coeff 2 := by
    rw [← coeff_mul_X_pow _ m, mul_assoc, ← mul_pow, show (X + C 2) * X = (X + 1 : ℤ[X]) ^ 2 + C (-1) by simp; ring, add_pow (_ ^ 2)]
    simp only [a, T, mul_sum, finset_sum_coeff, ← pow_mul, ← C_pow, ← C_eq_natCast, ← mul_assoc, coeff_mul_C, ← pow_add, coeff_X_add_one_pow]
    apply sum_congr rfl
    grind [Nat.choose_symm_of_eq_add]
  simp only [this, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X_add_one_pow, coeff_X_add_C_pow]
  rcases m with _ | _ | k <;> qify <;> simp [Nat.cast_choose_two] <;> ring

theorem parent : (∀ n : ℕ, 3 ≤ n →
      (a n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 6) * (32 - 35 * (n : ℚ) + 9 * (n : ℚ) ^ 2)) ∧
    PowerSeries.mk a * (1 - 2 * PowerSeries.X) ^ 3 =
      PowerSeries.X ^ 3 * (1 + 3 * PowerSeries.X - PowerSeries.X ^ 2) := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := K m
    qify at this
    simp [zpow_sub₀, zpow_add₀]
    linarith
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, PowerSeries.coeff_X, -eq_intCast, ← map_ofNat PowerSeries.C] <;> grind [K, a]

theorem diag_eq (n : ℕ) : ocDiagonal n = a n := by
  by_cases h : n < 3
  · simp [ocDiagonal, a, h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [ocDiagonal, if_neg h, count_eq, show m + 3 - 2 = m + 1 by omega]
  have h1 := diag2 m
  have h2 := K m
  have h1' : (8 : ℤ) * ((OC (m + 3) (m + 1)).card : ℤ) = 2 ^ m * (9 * m ^ 2 + 19 * m + 8) := by
    exact_mod_cast h1
  linarith

end OMA.A056243C2

theorem OMA.solution : type_of% @OMA.S_oeis_a056243_c2.main := by
  have e : OMA.S_oeis_a056243_c2.ocDiagonal = OMA.S_oeis_a056243_c2.a :=
    funext OMA.A056243C2.diag_eq
  refine ⟨OMA.A056243C2.parent, OMA.A056243C2.diag_eq, ?_⟩
  rw [e]
  exact OMA.A056243C2.parent
