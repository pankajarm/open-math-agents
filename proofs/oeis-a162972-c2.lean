import OMAStatements.S_oeis_a162972_c2

/-!
Route.

Part (ii) is the earlier edition's theorem; the lemmas `geom_eq` to `sol` are the proof on main
(proofs/oeis-a162972.lean), copied word for word into this namespace (only the statement of
`sol` is written out, since `main` here is this edition's).

Part (i) is this edition's. For a permutation σ write cyc σ for its number of cycles (fixed points
included). (1) If f x ≠ x then `swap x (f x) * f` splits x off its cycle, so it has one cycle more
(`cyc_swap_mul`, through the cycle of x and its disjoint complement). (2) Every permutation of
`Option α` is `optionCongr σ` (none added as a fixed point: one cycle more) or
`swap none (some a) * optionCongr σ` (none put into the cycle of a: as many cycles as σ, and its
fixed points are those of σ other than a), by Mathlib's `decomposeOption`. This gives, for the
total number of cycles T, over all permutations, and E, over derangements,
T(n+1) = (n+1) T(n) + n! and E(n+2) = (n+1) E(n+1) + (n+1) (E(n) + D(n)), D the derangement
numbers; the second uses that the permutations whose only fixed point is a given point are, up to
conjugation, those of the form `optionCongr σ` with σ a derangement. (3) The coefficient sequences
of the e.g.f.s -log(1-z)/(1-z) and (that minus the entry's e.g.f.) satisfy the same recurrences
with the same initial values, by the first-order coefficient relations of the earlier proof.
The count is T - E, which is the entry's a(n). Part (iii) follows from (i) and (ii).
-/

namespace OMA.P_oeis_a162972_c2

open Equiv Finset

section Comb

variable {α : Type*} [Fintype α] [DecidableEq α]

def cyc (σ : Perm α) : ℕ := σ.cycleType.card + (univ.filter fun x => σ x = x).card

lemma fix_add_supp (σ : Perm α) :
    (univ.filter fun x => σ x = x).card + σ.support.card = Fintype.card α := by
  have h : σ.support = univ.filter fun x => ¬ σ x = x := by
    ext x; simp [Perm.mem_support]
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

lemma cyc_conj (g σ : Perm α) : cyc (g * σ * g⁻¹) = cyc σ := by
  have h1 := fix_add_supp (g * σ * g⁻¹)
  have h2 := fix_add_supp σ
  have h3 : (g * σ * g⁻¹).support.card = σ.support.card := Perm.card_support_conj
  unfold cyc
  rw [Perm.cycleType_conj]
  omega

lemma cyc_swap_mul (f : Perm α) (x : α) (hx : f x ≠ x) :
    cyc (swap x (f x) * f) = cyc f + 1 := by
  set c := f.cycleOf x with hcdef
  have hc : c.IsCycle := Perm.isCycle_cycleOf f hx
  have hcx : c x = f x := Perm.cycleOf_apply_self f x
  have hmem : c ∈ f.cycleFactorsFinset :=
    Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hx)
  set r := f * c⁻¹ with hrdef
  have hd : Perm.Disjoint r c := Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hmem
  have hf : f = c * r := by
    rw [← hd.commute.eq]; simp [hrdef]
  have hxc : x ∈ c.support := Perm.mem_support.mpr (by rw [hcx]; exact hx)
  set g := swap x (c x) * c with hgdef
  have hgsub : g.support ⊆ c.support := by
    intro y hy
    have := Perm.ne_and_ne_of_swap_mul_apply_ne_self (Perm.mem_support.mp hy)
    exact Perm.mem_support.mpr this.1
  have hdg : Perm.Disjoint g r := (hd.symm).mono hgsub (le_refl _)
  have heq : swap x (f x) * f = g * r := by
    rw [hgdef, ← hcx, mul_assoc, ← hf]
  have hF := fix_add_supp f
  have hG := fix_add_supp (g * r)
  rw [hf] at hF
  have hsf : (c * r).support.card = c.support.card + r.support.card :=
    (hd.symm).card_support_mul
  have hsg : (g * r).support.card = g.support.card + r.support.card := hdg.card_support_mul
  have hctf : (c * r).cycleType = c.cycleType + r.cycleType := (hd.symm).cycleType_mul
  have hctg : (g * r).cycleType = g.cycleType + r.cycleType := hdg.cycleType_mul
  have hcc : c.cycleType.card = 1 := by rw [hc.cycleType]; rfl
  -- key: g.cycleType.card + 1 = c.support.card - g.support.card
  have key : g.cycleType.card + c.support.card = g.support.card + 2 := by
    by_cases hA : c (c x) = x
    · have h2 : c ^ 2 = 1 := by
        rw [hc.pow_eq_one_iff' (x := x) (by rw [hcx]; exact hx)]
        simp [pow_two, hA]
      have hord : c.support.card ≤ 2 := by
        rw [← hc.orderOf]; exact orderOf_le_of_pow_eq_one (by norm_num) h2
      have hcx' : c x ∈ c.support := Perm.apply_mem_support.mpr hxc
      have hne : c x ≠ x := by rw [hcx]; exact hx
      have hsupp : c.support = {x, c x} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
        · rw [Finset.card_pair hne.symm]; exact hord
      have hg1 : g = 1 := by
        ext y
        by_cases hy : y ∈ c.support
        · rw [hsupp] at hy; simp at hy
          rcases hy with rfl | rfl
          · simp [hgdef]
          · simp [hgdef, hA]
        · have hy' : g y = y := by
            by_contra hne2; exact hy (hgsub (Perm.mem_support.mpr hne2))
          simpa using hy'
      rw [hg1, Perm.cycleType_one, Perm.support_one, hsupp, Finset.card_pair hne.symm]
      simp
    · have hgc : g.IsCycle := hc.swap_mul (by rw [hcx]; exact hx) hA
      have hgs : g.support = c.support \ {x} := Perm.support_swap_mul_eq c x hA
      rw [hgc.cycleType, hgs, Finset.card_sdiff_of_subset (by simpa using hxc)]
      have : 1 ≤ c.support.card := Finset.card_pos.mpr ⟨x, hxc⟩
      simp; omega
  unfold cyc
  rw [heq, hf, hctf, hctg, Multiset.card_add, Multiset.card_add, hcc]
  omega

lemma optionCongr_eq_extendDomain (σ : Perm α) :
    σ.optionCongr = σ.extendDomain (optionIsSomeEquiv α).symm := by
  refine Equiv.ext fun y => ?_
  cases y with
  | none => rw [Perm.extendDomain_apply_not_subtype _ _ (by simp)]; simp
  | some x =>
    rw [Perm.extendDomain_apply_subtype σ (optionIsSomeEquiv α).symm (b := some x) rfl]
    rfl

lemma cyc_optionCongr (σ : Perm α) : cyc σ.optionCongr = cyc σ + 1 := by
  unfold cyc
  rw [optionCongr_eq_extendDomain, Perm.cycleType_extendDomain, ← optionCongr_eq_extendDomain]
  have : (univ.filter fun y : Option α => σ.optionCongr y = y) =
      insert none ((univ.filter fun x => σ x = x).map Function.Embedding.some) := by
    ext y; cases y <;> simp
  rw [this, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  omega

lemma sum_perm_option {M : Type*} [AddCommMonoid M] (F : Perm (Option α) → M) :
    ∑ τ, F τ = ∑ σ : Perm α, F σ.optionCongr +
      ∑ a : α, ∑ σ : Perm α, F (swap none (some a) * σ.optionCongr) := by
  rw [← Fintype.sum_equiv Perm.decomposeOption.symm (fun p => F (Perm.decomposeOption.symm p)) F
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_option]
  simp [Perm.decomposeOption, ← Perm.one_def]

lemma tau_none (a : α) (σ : Perm α) : (swap none (some a) * σ.optionCongr) none = some a := by
  simp

lemma tau_some (a : α) (σ : Perm α) (x : α) :
    (swap none (some a) * σ.optionCongr) (some x) = some x ↔ σ x = x ∧ x ≠ a := by
  simp only [Perm.mul_apply, optionCongr_apply, Option.map_some]
  by_cases h : σ x = a
  · subst h
    simp only [swap_apply_right]
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2⟩; exact absurd h1.symm h2
  · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
    constructor
    · intro h2; have h3 : σ x = x := Option.some_injective _ h2
      exact ⟨h3, fun hx => h (hx ▸ h3)⟩
    · rintro ⟨h1, _⟩; rw [h1]

lemma cyc_tau (a : α) (σ : Perm α) : cyc (swap none (some a) * σ.optionCongr) = cyc σ := by
  have h := cyc_swap_mul (swap none (some a) * σ.optionCongr) none (by simp)
  rw [tau_none, ← mul_assoc, swap_mul_self, one_mul, cyc_optionCongr] at h
  omega

def Tsum (α : Type*) [Fintype α] [DecidableEq α] : ℕ := ∑ σ : Perm α, cyc σ

def Esum (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  ∑ σ : Perm α, if (∀ x, σ x ≠ x) then cyc σ else 0

def Dsum (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  ∑ σ : Perm α, if (∀ x, σ x ≠ x) then 1 else 0

def Ssum (α : Type*) [Fintype α] [DecidableEq α] (a : α) : ℕ :=
  ∑ σ : Perm α, if (σ a = a ∧ ∀ x, σ x = x → x = a) then cyc σ else 0

lemma Tsum_option : Tsum (Option α) = (Fintype.card α + 1) * Tsum α + (Fintype.card α).factorial := by
  unfold Tsum
  rw [sum_perm_option]
  simp only [cyc_optionCongr, cyc_tau, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, smul_eq_mul, mul_one]
  ring

lemma Esum_option : Esum (Option α) = Fintype.card α * Esum α + ∑ a : α, Ssum α a := by
  unfold Esum Ssum
  rw [sum_perm_option]
  have h0 : ∀ σ : Perm α, (if (∀ y, σ.optionCongr y ≠ y) then cyc σ.optionCongr else 0) = 0 := by
    intro σ; rw [if_neg]; push Not; exact ⟨none, by simp⟩
  have h1 : ∀ (a : α) (σ : Perm α),
      (if (∀ y, (swap none (some a) * σ.optionCongr) y ≠ y) then
        cyc (swap none (some a) * σ.optionCongr) else 0) =
      (if (∀ x, σ x ≠ x) then cyc σ else 0) +
        (if (σ a = a ∧ ∀ x, σ x = x → x = a) then cyc σ else 0) := by
    intro a σ
    have hc : (∀ y, (swap none (some a) * σ.optionCongr) y ≠ y) ↔ ∀ x, σ x = x → x = a := by
      rw [Option.forall]
      simp only [tau_none, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      refine forall_congr' fun x => ?_
      rw [tau_some]; tauto
    rw [cyc_tau]
    by_cases hd : ∀ x, σ x ≠ x
    · have : ¬ (σ a = a ∧ ∀ x, σ x = x → x = a) := fun h => hd a h.1
      rw [if_pos (hc.mpr fun x hx => absurd hx (hd x)), if_pos hd, if_neg this]; simp
    · rw [if_neg hd, zero_add]
      by_cases h2 : σ a = a ∧ ∀ x, σ x = x → x = a
      · rw [if_pos (hc.mpr h2.2), if_pos h2]
      · rw [if_neg h2, if_neg]
        rw [hc]; intro h3; push Not at hd; obtain ⟨y, hy⟩ := hd
        exact h2 ⟨(h3 y hy) ▸ hy, h3⟩
  simp only [h0, h1, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

lemma Ssum_conj (g : Perm α) (a : α) : Ssum α (g a) = Ssum α a := by
  unfold Ssum
  rw [← Fintype.sum_equiv (MulAut.conj g).toEquiv
    (fun σ => if ((g * σ * g⁻¹) (g a) = g a ∧ ∀ x, (g * σ * g⁻¹) x = x → x = g a) then
      cyc (g * σ * g⁻¹) else 0) _ (fun σ => rfl)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cyc_conj]
  congr 1
  apply propext
  have key : ∀ x, (g * σ * g⁻¹) x = x ↔ σ (g⁻¹ x) = g⁻¹ x := by
    intro x
    simp only [Perm.mul_apply]
    constructor
    · intro h; have h' := congrArg (fun y => g⁻¹ y) h; simpa using h'
    · intro h; rw [h]; simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using (key (g a)).mp h1, fun y hy => ?_⟩
    have := h2 (g y) ((key (g y)).mpr (by simpa using hy))
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨(key (g a)).mpr (by simpa using h1), fun x hx => ?_⟩
    have := h2 _ ((key x).mp hx)
    rw [← this]; simp

lemma Ssum_option_none (β : Type*) [Fintype β] [DecidableEq β] :
    Ssum (Option β) none = Esum β + Dsum β := by
  unfold Ssum Esum Dsum
  rw [sum_perm_option]
  have h1 : ∀ (a : β) (σ : Perm β),
      (if ((swap none (some a) * σ.optionCongr) none = none ∧
        ∀ x, (swap none (some a) * σ.optionCongr) x = x → x = none) then
        cyc (swap none (some a) * σ.optionCongr) else 0) = 0 := by
    intro a σ; rw [if_neg]; rw [tau_none]; simp
  have h2 : ∀ σ : Perm β,
      (if (σ.optionCongr none = none ∧ ∀ x, σ.optionCongr x = x → x = none) then
        cyc σ.optionCongr else 0) =
      (if (∀ x, σ x ≠ x) then cyc σ else 0) + (if (∀ x, σ x ≠ x) then 1 else 0) := by
    intro σ
    have hc : (σ.optionCongr none = none ∧ ∀ x, σ.optionCongr x = x → x = none) ↔
        ∀ x, σ x ≠ x := by
      rw [Option.forall]; simp
    rw [cyc_optionCongr]
    by_cases h : ∀ x, σ x ≠ x
    · rw [if_pos (hc.mpr h), if_pos h, if_pos h]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, if_neg h]
  simp only [h1, h2, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]

lemma Esum_option_option (β : Type*) [Fintype β] [DecidableEq β] :
    Esum (Option (Option β)) = (Fintype.card β + 1) * Esum (Option β) +
      (Fintype.card β + 1) * (Esum β + Dsum β) := by
  rw [Esum_option]
  have : ∀ a : Option β, Ssum (Option β) a = Esum β + Dsum β := by
    intro a
    have := Ssum_conj (swap none a) none
    rw [swap_apply_left] at this
    rw [this, Ssum_option_none]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_option, smul_eq_mul]


lemma cyc_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    cyc (e.permCongr σ) = cyc σ := by
  have hext : e.permCongr σ =
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm) := by
    refine Equiv.ext fun y => ?_
    rw [Perm.extendDomain_apply_subtype _ _ (b := y) trivial]
    rfl
  unfold cyc
  rw [hext, Perm.cycleType_extendDomain, ← hext]
  congr 1
  symm
  refine Finset.card_equiv e fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact e.injective.eq_iff.symm

lemma Tsum_congr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) : Tsum β = Tsum α := by
  unfold Tsum
  exact (Fintype.sum_equiv e.permCongr _ _ fun σ => (cyc_permCongr e σ).symm).symm

lemma Esum_congr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) : Esum β = Esum α := by
  unfold Esum
  refine (Fintype.sum_equiv e.permCongr _ _ fun σ => ?_).symm
  have hc : (∀ y, e.permCongr σ y ≠ y) ↔ ∀ x, σ x ≠ x := by
    constructor
    · intro h x hx
      apply h (e x)
      simp [Equiv.permCongr_apply, hx]
    · intro h y hy
      apply h (e.symm y)
      have := congrArg e.symm hy
      simpa [Equiv.permCongr_apply] using this
  by_cases h : ∀ x, σ x ≠ x
  · rw [if_pos h, if_pos (hc.mpr h), cyc_permCongr]
  · rw [if_neg h, if_neg (fun h' => h (hc.mp h'))]

lemma Dsum_eq : Dsum α = numDerangements (Fintype.card α) := by
  rw [← card_derangements_eq_numDerangements, Dsum, Finset.sum_boole, Nat.cast_id,
    Fintype.card_subtype]
  rfl

end Comb

section Series

open OMA.S_oeis_a162972_c2 PowerSeries

noncomputable def L (n : ℕ) : ℚ := coeff n logOneSub
noncomputable def P (n : ℕ) : ℚ := coeff n (expNeg * logOneSub)
noncomputable def Q (n : ℕ) : ℚ := coeff n (expNeg * geom)

noncomputable def d (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n expNeg
noncomputable def l (n : ℕ) : ℚ := (n.factorial : ℚ) * L n
noncomputable def p (n : ℕ) : ℚ := (n.factorial : ℚ) * P n
noncomputable def q (n : ℕ) : ℚ := (n.factorial : ℚ) * Q n

lemma geom_eq : geom = 1 + X * geom := by
  ext n
  cases n <;> simp [geom, coeff_succ_X_mul]

lemma dexp : d⁄dX ℚ expNeg = -expNeg := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [expNeg, coeff_mk]
  rw [Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma dlog : d⁄dX ℚ logOneSub = -geom := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [logOneSub, geom, coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

lemma ra (j : ℕ) : a (j + 1) = ((j : ℚ) + 1) * a j + ((j : ℚ) + 1) * d j + p (j + 1) - l (j + 1) := by
  have h : coeff (j + 1) egf = coeff j egf + coeff j expNeg + P (j + 1) - L (j + 1) := by
    unfold P L egf
    conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
    simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul]
    ring
  unfold a d p l
  rw [h, Nat.factorial_succ]
  push_cast
  ring

lemma rp (j : ℕ) : p (j + 1) = -p j - q j := by
  have h := congrArg (coeff j) ((d⁄dX ℚ).leibniz expNeg logOneSub)
  rw [coeff_derivative, dlog, dexp] at h
  simp only [smul_eq_mul, map_add, mul_neg, map_neg, mul_comm logOneSub, neg_mul] at h
  unfold p q P Q
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (j.factorial : ℚ) * h

lemma rq (j : ℕ) : q (j + 1) = ((j : ℚ) + 1) * q j + d (j + 1) := by
  unfold q d Q
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma rd (j : ℕ) : d (j + 1) = -d j := by
  simp only [d, expNeg, coeff_mk, Nat.factorial_succ]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rl (j : ℕ) : l (j + 2) = ((j : ℚ) + 1) * l (j + 1) := by
  simp only [l, L, logOneSub, coeff_mk, Nat.succ_ne_zero, if_false, Nat.factorial_succ (j + 1)]
  push_cast
  field_simp
  ring

lemma sol :
    ∀ n : ℕ, 8 ≤ n →
    a n + (-3 * (n : ℚ) + 8) * a (n - 1) + ((n : ℚ) - 3) * (3 * (n : ℚ) - 14) * a (n - 2)
      + (-(n : ℚ) ^ 3 + 19 * (n : ℚ) ^ 2 - 98 * (n : ℚ) + 156) * a (n - 3)
      + (-4 * (n : ℚ) ^ 3 + 56 * (n : ℚ) ^ 2 - 258 * (n : ℚ) + 395) * a (n - 4)
      + (-6 * (n : ℚ) ^ 3 + 84 * (n : ℚ) ^ 2 - 395 * (n : ℚ) + 624) * a (n - 5)
      - ((n : ℚ) - 5) * (4 * (n : ℚ) ^ 2 - 41 * (n : ℚ) + 106) * a (n - 6)
      - ((n : ℚ) - 5) * ((n : ℚ) - 6) ^ 2 * a (n - 7) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, ra, rp, rq, rd, rl]
  push_cast
  ring


noncomputable def tb (n : ℕ) : ℚ := -((n.factorial : ℚ) * coeff n (logOneSub * geom))

lemma rb (j : ℕ) : tb (j + 1) = ((j : ℚ) + 1) * tb j + (j.factorial : ℚ) := by
  have h : coeff (j + 1) (logOneSub * geom) = L (j + 1) + coeff j (logOneSub * geom) := by
    unfold L
    conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  have hl : L (j + 1) = -1 / ((j : ℚ) + 1) := by
    simp [L, logOneSub]
  unfold tb
  rw [h, hl, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma lsucc (j : ℕ) : l (j + 1) = -(j.factorial : ℚ) := by
  simp only [l, L, logOneSub, coeff_mk, Nat.succ_ne_zero, if_false, Nat.factorial_succ]
  push_cast
  field_simp

lemma tb0 : tb 0 = 0 := by
  simp [tb, coeff_mul, logOneSub]

lemma a0 : a 0 = 0 := by
  simp [a, egf, coeff_mul, logOneSub]

lemma d0 : d 0 = 1 := by
  simp [d, expNeg]

lemma q0 : q 0 = 1 := by
  simp [q, Q, coeff_mul, expNeg, geom]

lemma p0 : p 0 = 0 := by
  simp [p, P, coeff_mul, logOneSub]

lemma l1 : l 1 = -1 := by
  simp [l, L, logOneSub]

lemma q1 : q 1 = 0 := by
  have := rq 0
  rw [rd 0, q0, d0] at this
  simpa using this

lemma a1 : a 1 = 1 := by
  have := ra 0
  rw [rp 0, p0, q0, a0, d0, l1] at this
  simpa using this

lemma tb1 : tb 1 = 1 := by
  have := rb 0
  rw [tb0] at this
  simpa using this

lemma q_rec (n : ℕ) : q (n + 2) = ((n : ℚ) + 1) * (q n + q (n + 1)) := by
  have h1 := rq (n + 1)
  have h2 := rq n
  have h3 := rd (n + 1)
  push_cast at h1 h2 h3
  linear_combination h1 + h2 + h3

lemma e_rec (n : ℕ) : tb (n + 2) - a (n + 2) =
    ((n : ℚ) + 1) * (tb (n + 1) - a (n + 1)) + ((n : ℚ) + 1) * ((tb n - a n) + q n) := by
  simp only [ra, rb, rp, rq, rd, lsucc, Nat.factorial_succ]
  push_cast
  ring

lemma D_eq (n : ℕ) : (numDerangements n : ℚ) = q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [q0]
    | 1, _ => simp [q1]
    | k + 2, ih =>
      rw [numDerangements_add_two, q_rec]
      push_cast
      rw [ih k (by omega), ih (k + 1) (by omega)]

lemma Tsum_fin_succ (n : ℕ) :
    Tsum (Fin (n + 1)) = (n + 1) * Tsum (Fin n) + n.factorial := by
  rw [Tsum_congr (finSuccEquiv n).symm, Tsum_option, Fintype.card_fin]

lemma Tsum_fin_zero : Tsum (Fin 0) = 0 := by
  unfold Tsum
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Subsingleton.elim σ 1]
  simp [cyc]

lemma Esum_fin_zero : Esum (Fin 0) = 0 := by
  unfold Esum
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Subsingleton.elim σ 1]
  simp [cyc]

lemma Esum_fin_one : Esum (Fin 1) = 0 := by
  rw [Esum_congr (finSuccEquiv 0).symm, Esum_option]
  simp [Esum_fin_zero]

lemma Esum_fin_add_two (n : ℕ) :
    Esum (Fin (n + 2)) = (n + 1) * Esum (Fin (n + 1)) +
      (n + 1) * (Esum (Fin n) + numDerangements n) := by
  rw [Esum_congr ((Equiv.optionCongr (finSuccEquiv n).symm).trans (finSuccEquiv (n + 1)).symm),
    Esum_option_option, Esum_congr (finSuccEquiv n).symm, Dsum_eq, Fintype.card_fin]

lemma T_eq (n : ℕ) : (Tsum (Fin n) : ℚ) = tb n := by
  induction n with
  | zero => simp [Tsum_fin_zero, tb0]
  | succ k ih =>
    rw [Tsum_fin_succ, rb]
    push_cast
    rw [ih]

lemma E_eq (n : ℕ) : (Esum (Fin n) : ℚ) = tb n - a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Esum_fin_zero, tb0, a0]
    | 1, _ => simp [Esum_fin_one, tb1, a1]
    | k + 2, ih =>
      rw [Esum_fin_add_two, e_rec]
      push_cast
      rw [ih k (by omega), ih (k + 1) (by omega), D_eq]

lemma count_add (n : ℕ) : cyclesInNonDerangements n + Esum (Fin n) = Tsum (Fin n) := by
  unfold cyclesInNonDerangements Esum Tsum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Perm (Fin n) => ∃ i, σ i = i) cyc,
    Finset.sum_filter (fun σ : Perm (Fin n) => ¬ ∃ i, σ i = i)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : (¬ ∃ i, σ i = i) ↔ ∀ x, σ x ≠ x := by simp
  by_cases h : ∀ x, σ x ≠ x
  · rw [if_pos h, if_pos (hc.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mp h'))]

lemma count_eq (n : ℕ) : (cyclesInNonDerangements n : ℚ) = a n := by
  have h := count_add n
  have h' : (cyclesInNonDerangements n : ℚ) + (Esum (Fin n) : ℚ) = (Tsum (Fin n) : ℚ) := by
    exact_mod_cast h
  rw [E_eq, T_eq] at h'
  linarith

end Series

theorem solution_main : type_of% @OMA.S_oeis_a162972_c2.main := by
  refine ⟨count_eq, sol, fun n hn => ?_⟩
  simp only [count_eq]
  exact sol n hn

end OMA.P_oeis_a162972_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a162972_c2.main :=
  OMA.P_oeis_a162972_c2.solution_main
