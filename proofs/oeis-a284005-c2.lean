import OMAStatements.S_oeis_a284005_c2

/-!
# Proof of OEIS A284005-c2

Authored by `@pankajarm`.
Conjunct (1) adapts the parent proof of `oeis-a284005` by `@caa1982` (PR 22012),
`@hamehrabi` (PR 230578), and `@siddsg7` (PR 264819, current proof on `main`),
extending `@eliayousf`'s parent statement (PR 9273).
Conjunct (2) proves Kurkov's November 2019 `A053645` / binary-digit recurrence by
induction on `⌊log₂ n⌋`.
Conjunct (3) proves Kurkov's March 2023 modulo-2 binomial transform of OEIS A329369
directly from the permutation excedance-set definition via a cardinality bijection
counting permutations with `excSet π ⊆ targetExcSet m n`, `m`-invariance of
`A329369`, and Lucas's theorem modulo `2`.
-/

namespace OMA.S_oeis_a284005_c2

open Finset

private lemma weight_step (x : ℕ) : weight x = x % 2 + weight (x / 2) := by
  obtain _ | x := x
  · rfl
  unfold weight
  rw [Nat.digits_def' (by decide) (by omega)]
  simp

private lemma a_step (x : ℕ) : a x = (1 + weight x) * a (x / 2) := by
  obtain _ | x := x
  · simp [weight, a]
  rw [a, if_neg (by omega)]

private lemma scale (k x : ℕ) :
    weight (2 ^ k * x) = weight x ∧ a (2 ^ k * x) = (1 + weight x) ^ k * a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, a_step (2 * (2 ^ k * x)), weight_step (2 * (2 ^ k * x))]
    simp [ih.1, ih.2, pow_succ', mul_assoc]

private lemma parent_part : ∀ m n : ℕ,
    a (2 ^ m * (2 * n + 1)) =
      ∑ k ∈ Finset.range (m + 2), Nat.choose (m + 1) k * a (2 ^ k * n) := by
  intro m n
  simp_rw [fun k x => (scale k x).2]
  rw [a_step (2 * n + 1), weight_step (2 * n + 1), show (2 * n + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega, add_comm 1 (weight n), ← add_assoc,
    ← mul_assoc, ← pow_succ, add_pow, sum_mul]
  refine sum_congr rfl fun k _ => by push_cast; ring

/-! ## Conjunct (2): Kurkov's November 2019 `A053645` recurrence -/

private lemma testBit_eq_decide_div : ∀ k n : ℕ,
    n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [pow_zero, Nat.div_one, Nat.testBit_zero]
  | succ k ih =>
    intro n
    rw [Nat.testBit_succ, ih (n / 2), pow_succ', ← Nat.div_div_eq_div_mul]

private lemma bitT_eq_ite_testBit (n k : ℕ) :
    bitT n k = if n.testBit k then 1 else 0 := by
  unfold bitT
  rw [testBit_eq_decide_div]
  have hmod : n / 2 ^ k % 2 = 0 ∨ n / 2 ^ k % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma weight_eq_card_testBit : ∀ L r : ℕ, r < 2 ^ L →
    weight r = ((Finset.range L).filter (fun k => r.testBit k = true)).card := by
  intro L
  induction L with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [weight]
  | succ L ih =>
    intro r hr
    rw [weight_step r]
    have hr' : r / 2 < 2 ^ L := by rw [pow_succ'] at hr; omega
    rw [ih (r / 2) hr']
    have hsplit : (Finset.range (L + 1)).filter (fun k => r.testBit k = true) =
        ((Finset.range 1).filter (fun k => r.testBit k = true)) ∪
        (((Finset.range L).filter (fun k => (r / 2).testBit k = true)).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      cases k with
      | zero =>
        simp
      | succ j =>
        simp only [Nat.lt_one_iff, Nat.succ_ne_zero, false_and, false_or, Nat.succ.injEq,
          exists_eq_right, Nat.add_lt_add_iff_right]
        rw [Nat.testBit_succ]
    have hdisj : Disjoint
        ((Finset.range 1).filter (fun k => r.testBit k = true))
        (((Finset.range L).filter (fun k => (r / 2).testBit k = true)).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff] at hk1
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hk2
      rcases hk2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    congr 1
    have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hmod with h | h
    · rw [h, Finset.range_one, Finset.filter_singleton]; simp [Nat.testBit_zero, h]
    · rw [h, Finset.range_one, Finset.filter_singleton]; simp [Nat.testBit_zero, h]

private lemma weight_add_pow_two_of_false : ∀ k r : ℕ, r.testBit k = false →
    weight (r + 2 ^ k) = weight r + 1 := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have hmod : r % 2 = 0 := by
      rw [Nat.testBit_zero] at hr
      have : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases this with h | h <;> simp_all
    rw [pow_zero, weight_step (r + 1), weight_step r]
    have h1 : (r + 1) % 2 = 1 := by omega
    have h2 : (r + 1) / 2 = r / 2 := by omega
    rw [hmod, h1, h2]
    omega
  | succ k ih =>
    intro r hr
    have hr' : (r / 2).testBit k = false := by
      rw [Nat.testBit_succ] at hr
      exact hr
    rw [weight_step (r + 2 ^ (k + 1)), weight_step r]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hmod : (r + 2 ^ (k + 1)) % 2 = r % 2 := by omega
    have hdiv : (r + 2 ^ (k + 1)) / 2 = r / 2 + 2 ^ k := by omega
    rw [hmod, hdiv, ih (r / 2) hr']
    omega

private lemma rhs_rewrite (L r : ℕ) (hr : r < 2 ^ L) :
    2 * a r + ∑ k ∈ Finset.range L, a (r + 2 ^ k * (1 - bitT r k)) =
      (2 + weight r) * a r +
        ∑ k ∈ (Finset.range L).filter (fun k => r.testBit k = false), a (r + 2 ^ k) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun k => r.testBit k = true)]
  have htrue : ∑ k ∈ (Finset.range L).filter (fun k => r.testBit k = true),
      a (r + 2 ^ k * (1 - bitT r k)) = weight r * a r := by
    have hcongr : ∑ k ∈ (Finset.range L).filter (fun k => r.testBit k = true),
        a (r + 2 ^ k * (1 - bitT r k)) =
        ∑ _k ∈ (Finset.range L).filter (fun k => r.testBit k = true), a r := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [bitT_eq_ite_testBit, if_pos hk.2]
      simp
    rw [hcongr, Finset.sum_const, smul_eq_mul, weight_eq_card_testBit L r hr]
  have hfalse : ∑ k ∈ (Finset.range L).filter (fun k => ¬ r.testBit k = true),
      a (r + 2 ^ k * (1 - bitT r k)) =
      ∑ k ∈ (Finset.range L).filter (fun k => r.testBit k = false), a (r + 2 ^ k) := by
    have hflt : (Finset.range L).filter (fun k => ¬ r.testBit k = true) =
        (Finset.range L).filter (fun k => r.testBit k = false) := by
      ext k; simp
    rw [hflt]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [bitT_eq_ite_testBit, hk.2]
    simp
  rw [htrue, hfalse]
  ring

private lemma a_zero : a 0 = 1 := by rw [a]; rfl

private lemma a_one : a 1 = 2 := by
  rw [a_step 1]; norm_num [weight, a_zero]

private lemma a_two : a 2 = 4 := by
  rw [a_step 2]; norm_num [weight, a_one]

private lemma a_three : a 3 = 6 := by
  rw [a_step 3]; norm_num [weight, a_one]

private lemma conj1_aux : ∀ L : ℕ, 1 ≤ L → ∀ r : ℕ, r < 2 ^ L →
    a (2 ^ L + r) = 2 * a r +
      ∑ k ∈ Finset.range L, a (r + 2 ^ k * (1 - bitT r k)) := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    intro r hr
    by_cases hL0 : L = 0
    · subst hL0
      have hr2 : r = 0 ∨ r = 1 := by omega
      rcases hr2 with rfl | rfl
      · simp [bitT, a_zero, a_one, a_two]
      · simp [bitT, a_one, a_three]
    · have hL1 : 1 ≤ L := by omega
      rw [rhs_rewrite (L + 1) r hr]
      have hr' : r / 2 < 2 ^ L := by rw [pow_succ'] at hr; omega
      have hih := ih hL1 (r / 2) hr'
      rw [rhs_rewrite L (r / 2) hr'] at hih
      have hbitL1 : r.testBit (L + 1) = false :=
        Nat.testBit_eq_false_of_lt hr
      have hw_top : weight (2 ^ (L + 1) + r) = weight r + 1 := by
        rw [add_comm, weight_add_pow_two_of_false (L + 1) r hbitL1]
      have hdiv_top : (2 ^ (L + 1) + r) / 2 = 2 ^ L + r / 2 := by
        rw [pow_succ']; omega
      rw [a_step (2 ^ (L + 1) + r), hw_top, hdiv_top, hih]
      have hfilter_split :
          (Finset.range (L + 1)).filter (fun k => r.testBit k = false) =
            ((Finset.range 1).filter (fun k => r.testBit k = false)) ∪
            (((Finset.range L).filter (fun k => (r / 2).testBit k = false)).map
              ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.lt_one_iff, Nat.succ_ne_zero, false_and, false_or, Nat.succ.injEq,
            exists_eq_right, Nat.add_lt_add_iff_right]
          rw [Nat.testBit_succ]
      have hdisj : Disjoint
          ((Finset.range 1).filter (fun k => r.testBit k = false))
          (((Finset.range L).filter (fun k => (r / 2).testBit k = false)).map
            ⟨Nat.succ, Nat.succ_injective⟩) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff] at hk1
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hk2
        rcases hk2 with ⟨j, _, rfl⟩
        omega
      rw [hfilter_split, Finset.sum_union hdisj, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hsum_succ :
          ∑ j ∈ (Finset.range L).filter (fun j => (r / 2).testBit j = false),
            a (r + 2 ^ (j + 1)) =
          (1 + (weight r + 1)) *
            ∑ j ∈ (Finset.range L).filter (fun j => (r / 2).testBit j = false),
              a (r / 2 + 2 ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_filter] at hj
        have hstep := a_step (r + 2 ^ (j + 1))
        have hdiv : (r + 2 ^ (j + 1)) / 2 = r / 2 + 2 ^ j := by rw [pow_succ']; omega
        have hbit : r.testBit (j + 1) = false := by
          rw [Nat.testBit_succ]
          exact hj.2
        have hw : weight (r + 2 ^ (j + 1)) = weight r + 1 :=
          weight_add_pow_two_of_false (j + 1) r hbit
        rw [hstep, hw, hdiv]
      rw [hsum_succ]
      have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hbit0 : r.testBit 0 = false := by
          rw [Nat.testBit_zero]; simp [h0]
        have hflt0 : (Finset.range 1).filter (fun k => r.testBit k = false) = {0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.mem_singleton]
          exact ⟨fun hk => hk.1, fun hk => ⟨hk, hk ▸ hbit0⟩⟩
        rw [hflt0, Finset.sum_singleton, pow_zero]
        have hw_r : weight r = weight (r / 2) := by
          rw [weight_step r, h0, zero_add]
        have ha_r : a r = (1 + weight (r / 2)) * a (r / 2) := by
          rw [a_step r, hw_r]
        have hw1 : weight (r + 1) = weight r + 1 := by
          simpa using weight_add_pow_two_of_false 0 r hbit0
        have ha_r1 : a (r + 1) = (2 + weight (r / 2)) * a (r / 2) := by
          rw [a_step (r + 1), hw1, hw_r, show (r + 1) / 2 = r / 2 by omega]
          ring
        rw [hw_r, ha_r, ha_r1]
        ring
      · have hbit0 : r.testBit 0 = true := by
          rw [Nat.testBit_zero]; simp [h1]
        have hflt0 : (Finset.range 1).filter (fun k => r.testBit k = false) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl
          simp [hbit0]
        rw [hflt0, Finset.sum_empty]
        have hw_r : weight r = 1 + weight (r / 2) := by
          rw [weight_step r, h1]
        have ha_r : a r = (2 + weight (r / 2)) * a (r / 2) := by
          rw [a_step r, hw_r]; ring
        rw [hw_r, ha_r]
        ring

private lemma conj1_part :
    a 0 = 1 ∧ a 1 = 2 ∧
      ∀ n : ℕ, 1 < n →
        a n = 2 * a (A053645 n) +
          ∑ k ∈ Finset.range (Nat.log 2 n),
            a (A053645 n + 2 ^ k * (1 - bitT n k)) := by
  refine ⟨a_zero, a_one, fun n hn => ?_⟩
  set L := Nat.log 2 n
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hf : A053645 n = n - 2 ^ L := by unfold A053645; simp [show n ≠ 0 by omega, L]
  have hfr : A053645 n < 2 ^ L := by rw [hf]; rw [pow_succ'] at hlt; omega
  have hadd : 2 ^ L + A053645 n = n := by rw [hf]; omega
  have hmain := conj1_aux L hL1 (A053645 n) hfr
  rw [hadd] at hmain
  rw [hmain]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hbit : bitT n k = bitT (A053645 n) k := by
    rw [bitT_eq_ite_testBit, bitT_eq_ite_testBit]
    conv_lhs => rw [← hadd]
    have htb : (2 ^ L + A053645 n).testBit k = (A053645 n).testBit k := by
      rw [testBit_eq_decide_div, testBit_eq_decide_div]
      have hpow : 2 ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ∣ 2 ^ (L - k) := dvd_pow_self 2 (by omega)
      have hdiv : (2 ^ L + A053645 n) / 2 ^ k = 2 ^ (L - k) + A053645 n / 2 ^ k := by
        rw [hpow, Nat.mul_add_div (by positivity)]
      rw [hdiv]
      obtain ⟨q, hq⟩ := hpow2
      rw [hq]
      simp [Nat.add_mod]
    rw [htb]
  rw [hbit]

/-! ## Conjunct (3): Modulo-2 binomial transform of OEIS A329369 -/

private lemma targetExcSet_card (m n : ℕ) (hm : 1 ≤ m) (hn : n < 2 ^ (m - 1)) :
    (targetExcSet m n).card = weight n := by
  rw [weight_eq_card_testBit (m - 1) n hn]
  refine Finset.card_bij (fun i _ => m - 2 - i.val) ?_ ?_ ?_
  · intro i hi
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    ext; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨m - 2 - j, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by simpa [show m - 2 - (m - 2 - j) = j by omega] using hj.2⟩

/-- Lifting a permutation of `Fin m` to `Fin (m + 1)` by fixing `Fin.last m`. -/
private def liftLast {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i => (σ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

private lemma liftLast_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftLast σ (Fin.last m) = Fin.last m := by
  simp [liftLast]

private lemma liftLast_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftLast σ i.castSucc = (σ i).castSucc := by
  simp [liftLast]

/-- Restricting a permutation of `Fin (m + 1)` that fixes `Fin.last m` to `Fin m`. -/
private def restrictLast {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (hlast : π (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(π i.castSucc).val, by
    have hne : π i.castSucc ≠ Fin.last m := by
      intro heq
      exact Fin.castSucc_ne_last i (π.injective (heq.trans hlast.symm))
    have hlt := (π i.castSucc).isLt
    have hne' : (π i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
    omega⟩
  invFun i := ⟨(π.symm i.castSucc).val, by
    have hlast_symm : π.symm (Fin.last m) = Fin.last m := by
      apply π.injective; simp [hlast]
    have hne : π.symm i.castSucc ≠ Fin.last m := by
      intro heq
      exact Fin.castSucc_ne_last i (π.symm.injective (heq.trans hlast_symm.symm))
    have hlt := (π.symm i.castSucc).isLt
    have hne' : (π.symm i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
    omega⟩
  left_inv i := by
    ext
    change (π.symm (⟨(π i.castSucc).val, _⟩ : Fin (m + 1))).val = i.val
    have hcast : (⟨(π i.castSucc).val, by have := (π i.castSucc).isLt; omega⟩ : Fin (m + 1)) =
        π i.castSucc := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]
    rfl
  right_inv i := by
    ext
    change (π (⟨(π.symm i.castSucc).val, _⟩ : Fin (m + 1))).val = i.val
    have hcast : (⟨(π.symm i.castSucc).val, by have := (π.symm i.castSucc).isLt; omega⟩ : Fin (m + 1)) =
        π.symm i.castSucc := Fin.ext rfl
    rw [hcast, Equiv.apply_symm_apply]
    rfl

private lemma liftLast_restrictLast {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (hlast : π (Fin.last m) = Fin.last m) :
    liftLast (restrictLast π hlast) = π := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [liftLast_last, hlast]
  · intro i
    simp [liftLast_castSucc, restrictLast]

private lemma restrictLast_liftLast {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    restrictLast (liftLast σ) (liftLast_last σ) = σ := by
  ext i
  simp [restrictLast, liftLast_castSucc]

private lemma excedance_sub_count_eq_a : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, n < 2 ^ (m - 1) →
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => excSet π ⊆ targetExcSet m n)).card =
      a n := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro n hn
    by_cases hm0 : m = 0
    · subst hm0
      have hn0 : n = 0 := by omega
      subst hn0
      have hcard : (Finset.univ.filter (fun π : Equiv.Perm (Fin 1) =>
          excSet π ⊆ targetExcSet 1 0)).card = 1 := by
        have h1 : Finset.univ.filter (fun π : Equiv.Perm (Fin 1) =>
            excSet π ⊆ targetExcSet 1 0) = {1} := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; exact Equiv.ext fun i => Subsingleton.elim _ _
          · rintro rfl
            intro i hi
            simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact absurd hi (lt_irrefl i)
        rw [h1, Finset.card_singleton]
      rw [hcard, a_zero]
    · have hm1 : 1 ≤ m := by omega
      have hn' : n / 2 < 2 ^ (m - 1) := by
        have hm' : m = (m - 1) + 1 := by omega
        have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [hm', pow_succ']
        simp only [Nat.add_sub_cancel] at hn
        omega
      have hih := ih hm1 (n / 2) hn'
      rw [a_step n, ← hih]
      set T := targetExcSet (m + 1) n
      set T' := targetExcSet m (n / 2)
      set last : Fin (m + 1) := Fin.last m
      have hTcard : T.card = weight n := targetExcSet_card (m + 1) n (by omega) hn
      have hlast_not_mem : last ∉ T := by
        simp [T, last, targetExcSet]
      have hJcard : (insert last T).card = 1 + weight n := by
        rw [Finset.card_insert_of_notMem hlast_not_mem, hTcard, add_comm]
      rw [← hJcard, ← Finset.card_product]
      -- Bijection between `{π | excSet π ⊆ T}` and `(insert last T) ×ˢ {σ | excSet σ ⊆ T'}`
      refine Finset.card_bij
        (fun π hπ =>
          let j := π.symm last
          let π' := Equiv.swap (π last) last * π
          have hlast' : π' last = last := by
            simp [π', Equiv.Perm.mul_apply]
          (j, restrictLast π' hlast'))
        ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨?_, ?_⟩
        · by_cases hj : π.symm last = last
          · exact Or.inl hj
          · refine Or.inr (hπ ?_)
            simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Equiv.apply_symm_apply]
            exact lt_of_le_of_ne (Fin.le_last _) hj
        · intro i hi
          simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hlt_m1 : i.val < m - 1 := by
            have h1 : i.val < (restrictLast (Equiv.swap (π last) last * π)
                (by simp [last, Equiv.Perm.mul_apply]) i).val := hi
            have h2 := (restrictLast (Equiv.swap (π last) last * π)
                (by simp [last, Equiv.Perm.mul_apply]) i).isLt
            omega
          have hiT : i.castSucc ∈ T := by
            by_cases hij : i.castSucc = π.symm last
            · have hne : i.castSucc ≠ last := Fin.castSucc_ne_last i
              apply hπ
              simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hij, Equiv.apply_symm_apply]
              exact lt_of_le_of_ne (Fin.le_last _) (hij ▸ hne)
            · apply hπ
              simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and]
              have hne1 : π i.castSucc ≠ last := by
                intro heq
                exact hij (π.injective (heq.trans (Equiv.apply_symm_apply π last).symm))
              have hne2 : π i.castSucc ≠ π last := fun heq =>
                Fin.castSucc_ne_last i (π.injective heq)
              have hpi' : (Equiv.swap (π last) last * π) i.castSucc = π i.castSucc := by
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne2 hne1]
              change i.val < (π i.castSucc).val
              have hval : ((Equiv.swap (π last) last * π) i.castSucc).val = (π i.castSucc).val :=
                congrArg Fin.val hpi'
              rw [← hval]
              exact hi
          simp only [T, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_castSucc] at hiT
          simp only [T', targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hlt_m1, ?_⟩
          have hidx : m + 1 - 2 - i.val = (m - 2 - i.val) + 1 := by omega
          rw [hidx, Nat.testBit_succ] at hiT
          exact hiT.2
      · intro π₁ hπ₁ π₂ hπ₂ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hj, hσ⟩ := heq
        have hlast₁ : (Equiv.swap (π₁ last) last * π₁) last = last := by
          simp [Equiv.Perm.mul_apply]
        have hlast₂ : (Equiv.swap (π₂ last) last * π₂) last = last := by
          simp [Equiv.Perm.mul_apply]
        have hπ' : Equiv.swap (π₁ last) last * π₁ = Equiv.swap (π₂ last) last * π₂ := by
          have := congrArg liftLast hσ
          rwa [liftLast_restrictLast, liftLast_restrictLast] at this
        have hval : π₁ last = π₂ last := by
          have h1 := congrArg (fun f => f (π₁.symm last)) hπ'
          conv_rhs at h1 => rw [hj]
          simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right] at h1
          exact h1
        rw [hval] at hπ'
        exact mul_left_cancel hπ'
      · rintro ⟨j, σ⟩ hjs
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and] at hjs
        obtain ⟨hj, hσ⟩ := hjs
        let π' := liftLast σ
        let π := Equiv.swap (π' j) last * π'
        refine ⟨π, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi_ne_last : i ≠ last := by
            intro h; subst h
            exact not_lt_of_ge (Fin.le_last (π last)) hi
          by_cases hij : i = j
          · subst hij
            exact hj.resolve_left hi_ne_last
          · have hne1 : π' i ≠ π' j := fun h => hij (π'.injective h)
            have hne2 : π' i ≠ last := fun h =>
              hi_ne_last (π'.injective (h.trans (liftLast_last σ).symm))
            have hpi : π i = π' i := by
              simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            rw [hpi] at hi
            obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hi_ne_last
            rw [liftLast_castSucc] at hi
            have hi₀ : i₀ ∈ excSet σ := by
              simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hi
            have hi₀T' := hσ hi₀
            simp only [T', targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀T'
            simp only [T, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.val_castSucc]
            refine ⟨by omega, ?_⟩
            have hidx : m + 1 - 2 - i₀.val = (m - 2 - i₀.val) + 1 := by omega
            rw [hidx, Nat.testBit_succ]
            exact hi₀T'.2
        · have hj_eq : π.symm last = j := by
            apply π.injective
            rw [Equiv.apply_symm_apply]
            simp [π, Equiv.Perm.mul_apply]
          have hpilast : π last = π' j := by
            simp only [π, π', Equiv.Perm.mul_apply]
            rw [show liftLast σ last = last from liftLast_last σ, Equiv.swap_apply_right]
          have hback : Equiv.swap (π last) last * π = π' := by
            rw [hpilast]
            simp [π, ← mul_assoc]
          refine Prod.ext hj_eq ?_
          ext i
          simp only [restrictLast, Equiv.coe_fn_mk, hback, π', liftLast_castSucc, Fin.val_castSucc]

/-- Lifting a permutation of `Fin m` to `Fin (m + 1)` by fixing `0`. -/
private def liftZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp

private lemma liftZero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftZero σ 0 = 0 := by
  simp [liftZero]

private lemma liftZero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftZero σ i.succ = (σ i).succ := by
  simp [liftZero]

/-- Restricting a permutation of `Fin (m + 1)` that fixes `0` to `Fin m`. -/
private def restrictZero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) :
    Equiv.Perm (Fin m) where
  toFun i := (π i.succ).pred (fun h => Fin.succ_ne_zero i (π.injective (h.trans h0.symm)))
  invFun i := (π.symm i.succ).pred (fun h => by
    have h0' : π.symm 0 = 0 := by apply π.injective; simp [h0]
    exact Fin.succ_ne_zero i (π.symm.injective (h.trans h0'.symm)))
  left_inv i := Fin.succ_inj.mp (by simp only [Fin.succ_pred, Equiv.symm_apply_apply])
  right_inv i := Fin.succ_inj.mp (by simp only [Fin.succ_pred, Equiv.apply_symm_apply])

private lemma restrictZero_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) (i : Fin m) :
    (restrictZero π h0 i).succ = π i.succ :=
  Fin.succ_pred (π i.succ) (fun h => Fin.succ_ne_zero i (π.injective (h.trans h0.symm)))

private lemma excedance_eq_step (m n : ℕ) (hm : 1 ≤ m) (hn : n < 2 ^ (m - 1)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      excSet π = targetExcSet (m + 1) n)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      excSet σ = targetExcSet m n)).card := by
  have hbit : n.testBit (m - 1) = false := Nat.testBit_eq_false_of_lt hn
  have h0_not_mem : (0 : Fin (m + 1)) ∉ targetExcSet (m + 1) n := by
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
      Nat.sub_zero, not_and]
    intro _
    have hidx : m + 1 - 2 = m - 1 := by omega
    rw [hidx, hbit]
    decide
  refine Finset.card_bij
    (fun π hπ =>
      have h0 : π 0 = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        have hnot : (0 : Fin (m + 1)) ∉ excSet π := hπ ▸ h0_not_mem
        simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact Fin.le_zero_iff.mp hnot
      restrictZero π h0)
    ?_ ?_ ?_
  · intro π hπ
    have h0 : π 0 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hnot : (0 : Fin (m + 1)) ∉ excSet π := hπ ▸ h0_not_mem
      simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact Fin.le_zero_iff.mp hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext i
    simp only [excSet, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : i.succ ∈ excSet π ↔ i.succ ∈ targetExcSet (m + 1) n := by rw [hπ]
    simp only [excSet, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ] at hmem
    have hsucc : (restrictZero π h0 i).succ = π i.succ := restrictZero_succ π h0 i
    have hlt_iff : i < restrictZero π h0 i ↔ i.succ < π i.succ := by
      rw [← hsucc, Fin.succ_lt_succ_iff]
    rw [hlt_iff, hmem]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have hidx : m + 1 - 2 - (i.val + 1) = m - 2 - i.val := by omega
      rwa [hidx] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have hidx : m + 1 - 2 - (i.val + 1) = m - 2 - i.val := by omega
      rwa [hidx]
  · intro π₁ hπ₁ π₂ hπ₂ heq
    have h0₁ : π₁ 0 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁
      have hnot : (0 : Fin (m + 1)) ∉ excSet π₁ := hπ₁ ▸ h0_not_mem
      simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact Fin.le_zero_iff.mp hnot
    have h0₂ : π₂ 0 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₂
      have hnot : (0 : Fin (m + 1)) ∉ excSet π₂ := hπ₂ ▸ h0_not_mem
      simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact Fin.le_zero_iff.mp hnot
    ext x
    refine Fin.cases ?_ ?_ x
    · rw [h0₁, h0₂]
    · intro i
      have h1 : (restrictZero π₁ h0₁ i).succ = π₁ i.succ := restrictZero_succ π₁ h0₁ i
      have h2 : (restrictZero π₂ h0₂ i).succ = π₂ i.succ := restrictZero_succ π₂ h0₂ i
      have hi := congrArg (fun f => (f i).succ) heq
      rw [h1, h2] at hi
      exact congrArg Fin.val hi
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨liftZero σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      refine Fin.cases ?_ ?_ x
      · simp only [excSet, Finset.mem_filter, Finset.mem_univ, true_and, liftZero_zero,
          lt_irrefl, false_iff]
        exact h0_not_mem
      · intro i
        simp only [excSet, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and,
          liftZero_succ, Fin.succ_lt_succ_iff, Fin.val_succ]
        have hmem : i ∈ excSet σ ↔ i ∈ targetExcSet m n := by rw [hσ]
        simp only [excSet, targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hmem]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, ?_⟩
          have hidx : m + 1 - 2 - (i.val + 1) = m - 2 - i.val := by omega
          rwa [hidx]
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, ?_⟩
          have hidx : m + 1 - 2 - (i.val + 1) = m - 2 - i.val := by omega
          rwa [hidx] at h2
    · ext i
      simp [restrictZero, liftZero_succ]

private lemma excedance_eq_count_indep (m n : ℕ) (hm : 1 ≤ m) (hn : n < 2 ^ (m - 1)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => excSet π = targetExcSet m n)).card =
      A329369 n := by
  set m₀ := (Nat.digits 2 n).length + 1
  have hm₀_le : m₀ ≤ m := by
    have hlen : (Nat.digits 2 n).length ≤ m - 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · rw [Nat.length_digits 2 n (by decide) (by omega)]
        have : Nat.log 2 n < m - 1 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hn
        omega
    omega
  have hm₀_bound : n < 2 ^ (m₀ - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [m₀]
    · simp only [m₀, Nat.add_sub_cancel]
      rw [Nat.length_digits 2 n (by decide) (by omega)]
      exact Nat.lt_pow_succ_log_self (by decide) n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm₀_le
  clear hm₀_le hm hn
  induction d with
  | zero =>
    simp [A329369, m₀]
  | succ d ih =>
    rw [← Nat.add_assoc, excedance_eq_step (m₀ + d) n (by omega)
      (lt_of_lt_of_le hm₀_bound (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact ih

private lemma choose_mod_two_aux : ∀ m : ℕ, ∀ r : ℕ,
    Nat.choose (2 * m) (2 * r) % 2 = Nat.choose m r % 2 ∧
    Nat.choose (2 * m) (2 * r + 1) % 2 = 0 ∧
    Nat.choose (2 * m + 1) (2 * r) % 2 = Nat.choose m r % 2 ∧
    Nat.choose (2 * m + 1) (2 * r + 1) % 2 = Nat.choose m r % 2 := by
  intro m
  induction m with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (r + 1)),
          Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (r + 1) + 1),
          Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (r + 1)),
          Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (r + 1) + 1)]
  | succ m ih =>
    intro r
    have h2m2_even : Nat.choose (2 * (m + 1)) (2 * r) % 2 = Nat.choose (m + 1) r % 2 := by
      cases r with
      | zero => simp
      | succ r =>
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ, Nat.add_mod, (ih r).2.2.2]
        have h3 : (2 * r + 1).succ = 2 * (r + 1) := by omega
        rw [h3, (ih (r + 1)).2.2.1, ← Nat.add_mod, ← Nat.choose_succ_succ]
    have h2m2_odd : Nat.choose (2 * (m + 1)) (2 * r + 1) % 2 = 0 := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, Nat.add_mod, (ih r).2.2.1, (ih r).2.2.2]
      omega
    have h2m3_even : Nat.choose (2 * (m + 1) + 1) (2 * r) % 2 = Nat.choose (m + 1) r % 2 := by
      cases r with
      | zero => simp
      | succ r =>
        have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [h2, Nat.choose_succ_succ, Nat.add_mod]
        have h3 : (2 * r + 1).succ = 2 * (r + 1) := by omega
        have hodd : Nat.choose (2 * (m + 1)) (2 * r + 1) % 2 = 0 := by
          have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [h1, Nat.choose_succ_succ, Nat.add_mod, (ih r).2.2.1, (ih r).2.2.2]
          omega
        rw [h3, hodd]
        have h4 : Nat.choose (2 * (m + 1)) (2 * (r + 1)) % 2 = Nat.choose (m + 1) (r + 1) % 2 := by
          have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ, Nat.add_mod, (ih r).2.2.2, h3, (ih (r + 1)).2.2.1,
            ← Nat.add_mod, ← Nat.choose_succ_succ]
        rw [h4, zero_add, Nat.mod_mod]
    have h2m3_odd : Nat.choose (2 * (m + 1) + 1) (2 * r + 1) % 2 = Nat.choose (m + 1) r % 2 := by
      rw [Nat.choose_succ_succ, Nat.add_mod, h2m2_even, h2m2_odd, add_zero, Nat.mod_mod]
    exact ⟨h2m2_even, h2m2_odd, h2m3_even, h2m3_odd⟩

private lemma choose_mod_two_step (n k : ℕ) :
    Nat.choose n k % 2 = (Nat.choose (n % 2) (k % 2) * Nat.choose (n / 2) (k / 2)) % 2 := by
  have haux := choose_mod_two_aux (n / 2) (k / 2)
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hn with hn0 | hn1 <;> rcases hk with hk0 | hk1
  · have hn' : n = 2 * (n / 2) := by omega
    have hk' : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hn', hk']
    rw [hn0, hk0, haux.1]; simp
  · have hn' : n = 2 * (n / 2) := by omega
    have hk' : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hn', hk']
    rw [hn0, hk1, haux.2.1]; simp
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    have hk' : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hn', hk']
    rw [hn1, hk0, haux.2.2.1]; simp
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    have hk' : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hn', hk']
    rw [hn1, hk1, haux.2.2.2]; simp

private lemma choose_mod_two_iff : ∀ n k : ℕ,
    Nat.choose n k % 2 = 1 ↔ ∀ j : ℕ, k.testBit j = true → n.testBit j = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    by_cases hn0 : n = 0
    · subst hn0
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.choose_zero_succ, Nat.zero_mod, zero_ne_one, false_iff, not_forall,
          Bool.not_eq_true]
        have hne : k + 1 ≠ 0 := by omega
        have hlt : 2 ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 hne
        refine ⟨Nat.log 2 (k + 1), ?_, by simp⟩
        rw [testBit_eq_decide_div]
        have hlt2 : k + 1 < 2 ^ (Nat.log 2 (k + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (k + 1)
        have hdiv : (k + 1) / 2 ^ Nat.log 2 (k + 1) = 1 := by
          rw [pow_succ'] at hlt2
          have h1 : 1 ≤ (k + 1) / 2 ^ Nat.log 2 (k + 1) :=
            Nat.div_pos hlt (by positivity)
          have h2 : (k + 1) / 2 ^ Nat.log 2 (k + 1) < 2 :=
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
          omega
        simp [hdiv]
    · have hlucas := choose_mod_two_step n k
      rw [hlucas, Nat.mul_mod]
      have hdiv_lt : n / 2 < n := by omega
      have hih := ih (n / 2) hdiv_lt (k / 2)
      have hnmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hkmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hnmod with hn0' | hn1' <;> rcases hkmod with hk0' | hk1'
      · rw [hn0', hk0']
        simp only [Nat.choose_self, Nat.one_mod, one_mul, Nat.mod_mod]
        rw [hih]
        constructor
        · intro h j hj
          cases j with
          | zero => rw [Nat.testBit_zero] at hj; simp [hk0'] at hj
          | succ j =>
            rw [Nat.testBit_succ] at hj ⊢
            exact h j hj
        · intro h j hj
          have := h (j + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this
      · rw [hn0', hk1']
        simp only [Nat.choose_zero_succ, Nat.zero_mod, zero_mul, Nat.zero_mod, zero_ne_one,
          false_iff, not_forall, Bool.not_eq_true]
        refine ⟨0, ?_, ?_⟩
        · rw [Nat.testBit_zero]; simp [hk1']
        · rw [Nat.testBit_zero]; simp [hn0']
      · rw [hn1', hk0']
        simp only [Nat.choose_zero_right, Nat.one_mod, one_mul, Nat.mod_mod]
        rw [hih]
        constructor
        · intro h j hj
          cases j with
          | zero => rw [Nat.testBit_zero]; simp [hn1']
          | succ j =>
            rw [Nat.testBit_succ] at hj ⊢
            exact h j hj
        · intro h j hj
          have := h (j + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this
      · rw [hn1', hk1']
        simp only [Nat.choose_self, Nat.one_mod, one_mul, Nat.mod_mod]
        rw [hih]
        constructor
        · intro h j hj
          cases j with
          | zero => rw [Nat.testBit_zero]; simp [hn1']
          | succ j =>
            rw [Nat.testBit_succ] at hj ⊢
            exact h j hj
        · intro h j hj
          have := h (j + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this

private lemma le_of_testBit_imp_aux : ∀ L n k : ℕ,
    (∀ j : ℕ, k.testBit j = true → n.testBit j = true) →
    k < 2 ^ L → n < 2 ^ L → k ≤ n := by
  intro L
  induction L with
  | zero => intro n k _ hk _; omega
  | succ L ih =>
    intro n k h hk hn
    have hdiv : k / 2 ≤ n / 2 := by
      apply ih (n / 2) (k / 2)
      · intro j hj
        have := h (j + 1) (by rwa [Nat.testBit_succ])
        rwa [Nat.testBit_succ] at this
      · rw [pow_succ'] at hk; omega
      · rw [pow_succ'] at hn; omega
    by_cases hlt' : k / 2 < n / 2
    · omega
    · have hmod : k % 2 ≤ n % 2 := by
        have hk0 : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hk0 with h0 | h1
        · omega
        · have hnb := h 0 (by rw [Nat.testBit_zero]; simp [h1])
          rw [Nat.testBit_zero] at hnb
          have hn0 : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hn0 with h0' | h1' <;> simp_all
      omega

private lemma le_of_testBit_imp {n k : ℕ} (h : ∀ j : ℕ, k.testBit j = true → n.testBit j = true) :
    k ≤ n := by
  have hltM := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max k n)
  exact le_of_testBit_imp_aux (Nat.log 2 (max k n) + 1) n k h
    (lt_of_le_of_lt (le_max_left k n) hltM)
    (lt_of_le_of_lt (le_max_right k n) hltM)

private lemma testBit_add_of_disjoint : ∀ x y : ℕ,
    (∀ j : ℕ, x.testBit j = true → y.testBit j = false) →
    ∀ j : ℕ, (x + y).testBit j = (x.testBit j || y.testBit j) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hdisj j
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmod : ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
        rintro ⟨hx1, hy1⟩
        have := hdisj 0 (by rw [Nat.testBit_zero]; simp [hx1])
        rw [Nat.testBit_zero] at this; simp [hy1] at this
      cases j with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have : (x % 2 = 0 ∨ x % 2 = 1) ∧ (y % 2 = 0 ∨ y % 2 = 1) := by omega
        rcases this with ⟨hx | hx, hy | hy⟩ <;> simp_all <;> omega
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
        rw [hdiv]
        exact ih (x / 2) (by omega) (y / 2) (fun b hb => by
          have := hdisj (b + 1) (by rwa [Nat.testBit_succ])
          rwa [Nat.testBit_succ] at this) j

private lemma testBit_sum_pow_two : ∀ (S : Finset ℕ) (j : ℕ),
    (∑ i ∈ S, 2 ^ i).testBit j = decide (j ∈ S) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro j; simp
  | insert a S ha ih =>
    intro j
    rw [Finset.sum_insert ha]
    have hdisj : ∀ b : ℕ, (2 ^ a).testBit b = true → (∑ i ∈ S, 2 ^ i).testBit b = false := by
      intro b hb
      rw [Nat.testBit_two_pow] at hb
      have hba : a = b := by simpa using hb
      subst hba
      rw [ih a]
      simp [ha]
    rw [testBit_add_of_disjoint (2 ^ a) (∑ i ∈ S, 2 ^ i) hdisj j, Nat.testBit_two_pow, ih j]
    by_cases hja : a = j
    · subst hja; simp
    · simp [hja, Ne.symm hja]

private lemma conj2_part : ∀ n : ℕ,
    a n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k % 2) * A329369 k := by
  intro n
  set m := (Nat.digits 2 n).length + 1
  have hm1 : 1 ≤ m := by omega
  have hn_bound : n < 2 ^ (m - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [m]
    · simp only [m, Nat.add_sub_cancel]
      rw [Nat.length_digits 2 n (by decide) (by omega)]
      exact Nat.lt_pow_succ_log_self (by decide) n
  rw [← excedance_sub_count_eq_a m hm1 n hn_bound]
  -- Partition `{π | excSet π ⊆ targetExcSet m n}` by the integer encoding of `excSet π`
  let encode : Equiv.Perm (Fin m) → ℕ :=
    fun π => ∑ i ∈ excSet π, 2 ^ (m - 2 - i.val)
  have henc_bits : ∀ π : Equiv.Perm (Fin m), excSet π ⊆ targetExcSet m n →
      ∀ j : ℕ, (encode π).testBit j = true ↔
        (∃ i ∈ excSet π, m - 2 - i.val = j) := by
    intro π hπ j
    have hsum : encode π = ∑ b ∈ (excSet π).image (fun i => m - 2 - i.val), 2 ^ b := by
      unfold encode
      rw [Finset.sum_image]
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hπ hi₁
      have h2 := hπ hi₂
      simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      dsimp only at heq
      ext; omega
    rw [hsum, testBit_sum_pow_two]
    simp
  have henc_target : ∀ π : Equiv.Perm (Fin m), excSet π ⊆ targetExcSet m n →
      targetExcSet m (encode π) = excSet π := by
    intro π hπ
    ext i
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [henc_bits π hπ]
    constructor
    · rintro ⟨hlt, i', hi', heq⟩
      have hi'T := hπ hi'
      simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'T
      have : i = i' := by ext; omega
      rwa [this]
    · intro hi
      have hiT := hπ hi
      simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
      exact ⟨hiT.1, i, hi, rfl⟩
  have henc_choose : ∀ π : Equiv.Perm (Fin m), excSet π ⊆ targetExcSet m n →
      Nat.choose n (encode π) % 2 = 1 := by
    intro π hπ
    rw [choose_mod_two_iff]
    intro j hj
    rw [henc_bits π hπ] at hj
    rcases hj with ⟨i, hi, rfl⟩
    have hiT := hπ hi
    simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
    exact hiT.2
  have henc_mem : ∀ π : Equiv.Perm (Fin m), excSet π ⊆ targetExcSet m n →
      encode π ∈ (Finset.range (n + 1)).filter (fun k => Nat.choose n k % 2 = 1) := by
    intro π hπ
    rw [Finset.mem_filter, Finset.mem_range]
    have hc := henc_choose π hπ
    have hle := le_of_testBit_imp ((choose_mod_two_iff n (encode π)).mp hc)
    exact ⟨by omega, hc⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun π : Equiv.Perm (Fin m) => excSet π ⊆ targetExcSet m n))
    (t := (Finset.range (n + 1)).filter (fun k => Nat.choose n k % 2 = 1))
    (f := encode)
    (by
      intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hm' := henc_mem π hπ
      rwa [Finset.mem_filter] at hm')
  rw [hpart]
  have hrhs_split :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k % 2) * A329369 k =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.choose n k % 2 = 1), A329369 k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun k => Nat.choose n k % 2 = 1)]
    have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.choose n k % 2 = 1),
        (Nat.choose n k % 2) * A329369 k =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.choose n k % 2 = 1), A329369 k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [hk.2, one_mul]
    have h0 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.choose n k % 2 = 1),
        (Nat.choose n k % 2) * A329369 k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      have : Nat.choose n k % 2 = 0 := by omega
      rw [this, zero_mul]
    rw [h1, h0, add_zero]
  rw [hrhs_split]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hk_bound : k < 2 ^ (m - 1) := by omega
  rw [← excedance_eq_count_indep m k hm1 hk_bound]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hsub, rfl⟩
    exact (henc_target π hsub).symm
  · intro heq
    have hsub : excSet π ⊆ targetExcSet m n := by
      rw [heq]
      intro i hi
      simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, (choose_mod_two_iff n k).mp hk.2 _ hi.2⟩
    refine ⟨hsub, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    have h1 := henc_bits π hsub j
    by_cases hj : j < m - 1
    · have hmem : (⟨m - 2 - j, by omega⟩ : Fin m) ∈ targetExcSet m k ↔ k.testBit j = true := by
        simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : m - 2 - j < m - 1 := by omega
        have hidx : m - 2 - (m - 2 - j) = j := by omega
        simp [hlt, hidx]
      cases hkj : k.testBit j
      · rw [Bool.eq_false_iff]
        intro htrue
        rcases h1.mp htrue with ⟨i, hi, heqj⟩
        rw [heq] at hi
        simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [heqj] at hi
        rw [hkj] at hi
        exact Bool.false_ne_true hi.2
      · rw [h1]
        refine ⟨⟨m - 2 - j, by omega⟩, ?_, by dsimp only; omega⟩
        rw [heq, hmem]
        exact hkj
    · have hkfalse : k.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk_bound
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hkfalse, Bool.eq_false_iff]
      intro htrue
      rcases h1.mp htrue with ⟨i, hi, heqj⟩
      have hiT := hsub hi
      simp only [targetExcSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
      omega

end OMA.S_oeis_a284005_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a284005_c2.main :=
  ⟨OMA.S_oeis_a284005_c2.parent_part,
   OMA.S_oeis_a284005_c2.conj1_part,
   OMA.S_oeis_a284005_c2.conj2_part⟩

