import OMAStatements.S_oeis_a096471_c2

/-!
Route.

Part (ii) is the former edition's theorem; `sol` is its proof on main (proofs/oeis-a096471.lean, by
@ivillar), copied word for word (only the statement of `sol` is written out, since `main` here is
this edition's).

Part (i) is this edition's. Write ev σ for the number of even entries of `σ.cycleType`.
(1) `card_fix`: the permutations of α fixing a finite set T pointwise, with a property of the
cycle type, are as many as the permutations of `Fin (card α - #T)` with that property
(`ofSubtype` and `permCongr` keep the cycle type). (2) `pair_sum`: the pairs (σ, c) with c a
cycle factor of σ correspond to the pairs (c, τ) with c a cycle and τ disjoint from c, by
σ = c * τ; the cycle type of σ is that of τ with the length of c added (`cT_split`). (3) `A_fin`:
σ has exactly one even cycle iff exactly one of its cycle factors c is even and σ * c⁻¹ has no
even cycle; with (1), (2) and Mathlib's count of k-cycles, (k-1)! * C(n,k), this gives
A(n) = Σ_{k even, k ≥ 2} (k-1)! C(n,k) O(n-k), O(m) the number of permutations of Fin m with no
even cycle. (4) `O_fin`: counting the pairs (σ, x) with σ in O(n) by the cycle of x gives
n O(n) = n O(n-1) + Σ_{k odd, k ≥ 3} k! C(n,k) O(n-k). (5) With q(m) = O(m)/m!, (4) gives
(m+2) q(m+2) = q(m+1) + m q(m) and q(0) = q(1) = 1, the coefficient relations of
(1-x^2) S' = S (the former proof's operator), so q(m) = [x^m] S; and [x^j] L = -2/j for even
j ≥ 2, else 0. Then n! [x^n] G = Σ_{k even} n! (1/k) q(n-k) is the sum in (3).
Part (iii): S = Σ q(m) x^m satisfies S^2 (1-x) = 1+x (the series T = S^2 (1-x) - (1+x) has
(1+x) T' = T and T(0) = 0), L is the explicit series, G = -S L / 2; so (ii) and (i) give (iii).
-/

namespace OMA.P_oeis_a096471_c2


open Finset Equiv

namespace N3

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cT_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (g : Perm α) :
    (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain (e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm) := by
    ext x
    rw [Perm.extendDomain_apply_subtype _ _ (trivial : True)]
    simp [Equiv.permCongr_apply]
  rw [h, Perm.cycleType_extendDomain]

theorem card_congr_perm {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (P : Multiset ℕ → Prop) [DecidablePred P] :
    #{g : Perm α | P g.cycleType} = #{g : Perm β | P g.cycleType} := by
  apply Finset.card_equiv e.permCongr
  intro g
  simp [cT_permCongr]

theorem card_fix (T : Finset α) (P : Multiset ℕ → Prop) [DecidablePred P] :
    #{τ : Perm α | (∀ x ∈ T, τ x = x) ∧ P τ.cycleType} =
      #{g : Perm (Fin (Fintype.card α - #T)) | P g.cycleType} := by
  have hc : Fintype.card {x // x ∉ T} = Fintype.card α - #T := by
    rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [← card_congr_perm (Fintype.equivFinOfCardEq hc) P]
  symm
  apply Finset.card_bij (fun g _ => Perm.ofSubtype g)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨fun x hx => Perm.ofSubtype_apply_of_not_mem g (by simpa using hx), ?_⟩
    rwa [Perm.cycleType_ofSubtype]
  · intro a _ b _ h
    exact Perm.ofSubtype_injective h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have h1 : ∀ x, (x ∉ T) ↔ (τ x ∉ T) := by
      intro x
      constructor
      · intro hx hτx
        apply hx
        have := hτ.1 _ hτx
        rw [τ.injective this] at hτx
        exact hτx
      · intro h hx
        exact h (by rw [hτ.1 x hx]; exact hx)
    have h1' : ∀ x, (τ x ∉ T) ↔ (x ∉ T) := fun x => (h1 x).symm
    have key := Perm.ofSubtype_subtypePerm (p := fun x => x ∉ T) h1' (fun x hx h => hx (hτ.1 x h))
    refine ⟨τ.subtypePerm h1', ?_, key⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Perm.cycleType_ofSubtype, key]
    exact hτ.2


def ev (σ : Perm α) : ℕ := (σ.cycleType.filter Even).card

theorem cT_split {σ c : Perm α} (h : c ∈ σ.cycleFactorsFinset) :
    σ.cycleType = #c.support ::ₘ (σ * c⁻¹).cycleType := by
  rw [Perm.cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub h,
    (Perm.mem_cycleFactorsFinset_iff.1 h).1.cycleType, ← Multiset.singleton_add,
    ← (Perm.mem_cycleFactorsFinset_iff.1 h).1.cycleType,
    add_tsub_cancel_of_le (Perm.cycleType_le_of_mem_cycleFactorsFinset h)]

theorem ev_split {σ c : Perm α} (h : c ∈ σ.cycleFactorsFinset) :
    ev σ = ev (σ * c⁻¹) + if Even #c.support then 1 else 0 := by
  unfold ev
  rw [cT_split h, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

theorem card_cf_even (σ : Perm α) : #{c ∈ σ.cycleFactorsFinset | Even #c.support} = ev σ := by
  unfold ev
  rw [Perm.cycleType_def, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  rfl

open scoped Classical in
theorem pair_sum (F : Perm α → Perm α → ℕ) :
    ∑ σ : Perm α, ∑ c ∈ σ.cycleFactorsFinset, F c (σ * c⁻¹) =
      ∑ c ∈ (univ : Finset (Perm α)).filter (fun c => c.IsCycle),
        ∑ τ ∈ (univ : Finset (Perm α)).filter (fun τ => c.Disjoint τ), F c τ := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 * x.2⁻¹⟩) (fun y _ => ⟨y.1 * y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h ⊢
    exact ⟨(Perm.mem_cycleFactorsFinset_iff.1 h).1,
      (Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset h).symm⟩
  · rintro ⟨c, τ⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h ⊢
    rw [h.2.cycleFactorsFinset_mul_eq_union, h.1.cycleFactorsFinset_eq_singleton]
    simp
  · rintro ⟨σ, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
    have hc := (Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset h).commute
    simp only
    rw [← hc.eq]
    simp
  · rintro ⟨c, τ⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h
    simp only
    rw [h.2.commute.eq]
    simp
  · intros
    rfl

theorem disj_iff (c τ : Perm α) : c.Disjoint τ ↔ ∀ x ∈ c.support, τ x = x := by
  constructor
  · intro h x hx
    rcases h x with h1 | h1
    · exact absurd h1 (Perm.mem_support.1 hx)
    · exact h1
  · intro h x
    by_cases hx : c x = x
    · exact Or.inl hx
    · exact Or.inr (h x (Perm.mem_support.2 hx))

open scoped Classical in
theorem A_eq :
    #{σ : Perm α | ev σ = 1} =
      ∑ c ∈ (univ : Finset (Perm α)).filter (fun c => c.IsCycle ∧ Even #c.support),
        #{τ : Perm α | (∀ x ∈ c.support, τ x = x) ∧ ev τ = 0} := by
  have h1 : ∀ σ : Perm α, (∑ c ∈ σ.cycleFactorsFinset,
      (if Even #c.support ∧ ev (σ * c⁻¹) = 0 then 1 else 0)) = if ev σ = 1 then 1 else 0 := by
    intro σ
    have : ∀ c ∈ σ.cycleFactorsFinset, (if Even #c.support ∧ ev (σ * c⁻¹) = 0 then 1 else 0) =
        (if Even #c.support ∧ ev σ = 1 then 1 else 0) := by
      intro c hc
      rw [ev_split hc]
      by_cases he : Even #c.support <;> simp [he]
    rw [Finset.sum_congr rfl this]
    by_cases h : ev σ = 1
    · simp only [h, and_true]
      rw [← Finset.card_filter, card_cf_even, h]
      simp
    · simp [h]
  rw [Finset.card_filter]
  simp_rw [← h1]
  rw [pair_sum (fun c τ => if Even #c.support ∧ ev τ = 0 then 1 else 0)]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.IsCycle <;> by_cases he : Even #c.support <;> simp only [hc, he, true_and,
    false_and, if_true, if_false]
  · rw [Finset.sum_filter, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro τ _
    have := disj_iff c τ
    by_cases hd : c.Disjoint τ
    · rw [if_pos hd]
      have h' := this.1 hd
      by_cases h0 : ev τ = 0
      · rw [if_pos h0, if_pos ⟨h', h0⟩]
      · rw [if_neg h0, if_neg (fun h => h0 h.2)]
    · rw [if_neg hd, if_neg]
      exact fun h => hd (this.2 h.1)
  all_goals simp


theorem fix_add_support (σ : Perm α) : #{x | σ x = x} + #σ.support = Fintype.card α := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := univ) (fun x => σ x = x)]
  congr 2

theorem sum_cf_support (σ : Perm α) : ∑ c ∈ σ.cycleFactorsFinset, #c.support = #σ.support := by
  rw [← Perm.sum_cycleType, Perm.cycleType_def, Finset.sum_eq_multiset_sum]
  rfl

open scoped Classical in
theorem O_eq :
    Fintype.card α * #{σ : Perm α | ev σ = 0} =
      ∑ x : α, #{σ : Perm α | (∀ y ∈ ({x} : Finset α), σ y = y) ∧ ev σ = 0} +
      ∑ c ∈ (univ : Finset (Perm α)).filter (fun c => c.IsCycle ∧ ¬ Even #c.support),
        #c.support * #{τ : Perm α | (∀ x ∈ c.support, τ x = x) ∧ ev τ = 0} := by
  have hA : Fintype.card α * #{σ : Perm α | ev σ = 0} =
      ∑ σ : Perm α, ((if ev σ = 0 then #{x | σ x = x} else 0) +
        (if ev σ = 0 then #σ.support else 0)) := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs
    · rw [← fix_add_support σ]; ring
    · simp
  rw [hA, Finset.sum_add_distrib]
  congr 1
  · have : ∀ σ : Perm α, (if ev σ = 0 then #{x | σ x = x} else 0) =
        ∑ x, if (∀ y ∈ ({x} : Finset α), σ y = y) ∧ ev σ = 0 then 1 else 0 := by
      intro σ
      split_ifs with h
      · rw [Finset.card_filter]
        simp [h]
      · simp [h]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [Finset.card_filter]
  · have h1 : ∀ σ : Perm α, (∑ c ∈ σ.cycleFactorsFinset,
        (if ¬ Even #c.support ∧ ev (σ * c⁻¹) = 0 then #c.support else 0)) =
        if ev σ = 0 then #σ.support else 0 := by
      intro σ
      have : ∀ c ∈ σ.cycleFactorsFinset,
          (if ¬ Even #c.support ∧ ev (σ * c⁻¹) = 0 then #c.support else 0) =
          (if ev σ = 0 then #c.support else 0) := by
        intro c hc
        rw [ev_split hc]
        by_cases he : Even #c.support <;> simp [he]
      rw [Finset.sum_congr rfl this]
      split_ifs
      · exact sum_cf_support σ
      · simp
    simp_rw [← h1]
    rw [pair_sum (fun c τ => if ¬ Even #c.support ∧ ev τ = 0 then #c.support else 0)]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c.IsCycle <;> by_cases he : Even #c.support <;> simp only [hc, he, true_and,
      false_and, if_true, if_false, not_true, not_false_eq_true]
    · simp
    · rw [Finset.sum_filter, Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      have := disj_iff c τ
      by_cases hd : c.Disjoint τ
      · rw [if_pos hd]
        have h' := this.1 hd
        by_cases h0 : ev τ = 0
        · rw [if_pos h0, if_pos ⟨h', h0⟩, mul_one]
        · rw [if_neg h0, if_neg (fun h => h0 h.2), mul_zero]
      · rw [if_neg hd, if_neg, mul_zero]
        exact fun h => hd (this.2 h.1)

open scoped Classical in
theorem cyc_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) :
    ∑ c ∈ (univ : Finset (Perm (Fin n))).filter (fun c => c.IsCycle ∧ P #c.support), f #c.support =
      ∑ k ∈ range (n + 1), if P k ∧ 2 ≤ k then (k - 1).factorial * n.choose k * f k else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => #c.support) (t := range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2]), Finset.sum_const,
      smul_eq_mul, Finset.filter_filter]
    split_ifs with h
    · have e : (univ : Finset (Perm (Fin n))).filter (fun c => (c.IsCycle ∧ P #c.support) ∧ #c.support = k)
          = (univ : Finset (Perm (Fin n))).filter (fun c => c.cycleType = {k}) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hc, _⟩, hk'⟩
          rw [hc.cycleType, hk']
        · intro hc
          have hcy : c.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [hc]; rfl)
          have hk' : #c.support = k := by
            have := hcy.cycleType
            rw [hc, Multiset.singleton_inj] at this
            exact this.symm
          exact ⟨⟨hcy, hk' ▸ h.1⟩, hk'⟩
      rw [e, Perm.card_of_cycleType_singleton h.2 (by simpa [Nat.lt_succ_iff] using hk)]
      simp only [Fintype.card_fin]
    · rw [Finset.card_eq_zero.2, zero_mul]
      apply Finset.filter_false_of_mem
      rintro c - ⟨⟨hc, hp⟩, hk'⟩
      exact h ⟨hk' ▸ hp, hk' ▸ hc.two_le_card_support⟩
  · intro c _
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ _).trans (by simp)

/-- all-odd count -/
def O (n : ℕ) : ℕ := #{σ : Perm (Fin n) | ev σ = 0}

theorem key (n : ℕ) (T : Finset (Fin n)) :
    #{τ : Perm (Fin n) | (∀ x ∈ T, τ x = x) ∧ ev τ = 0} = O (n - #T) := by
  have := card_fix T (fun μ => (μ.filter Even).card = 0)
  rw [Fintype.card_fin] at this
  unfold O ev
  convert this using 3

theorem A_fin (n : ℕ) :
    #{σ : Perm (Fin n) | ev σ = 1} =
      ∑ k ∈ range (n + 1), if Even k ∧ 2 ≤ k then (k - 1).factorial * n.choose k * O (n - k) else 0 := by
  classical
  rw [A_eq, ← cyc_count n Even (fun k => O (n - k))]
  apply Finset.sum_congr rfl
  intro c _
  convert key n c.support using 3

theorem O_fin (n : ℕ) :
    n * O n = n * O (n - 1) +
      ∑ k ∈ range (n + 1), if ¬ Even k ∧ 2 ≤ k then (k - 1).factorial * n.choose k * (k * O (n - k)) else 0 := by
  classical
  have h := O_eq (α := Fin n)
  rw [← cyc_count n (fun k => ¬ Even k) (fun k => k * O (n - k))]
  rw [Fintype.card_fin] at h
  have e1 : n * O n = n * #{σ : Perm (Fin n) | ev σ = 0} := rfl
  rw [e1, h]
  congr 1
  · rw [Finset.sum_congr rfl (fun x _ => by convert key n {x} using 3)]
    simp
  · apply Finset.sum_congr rfl
    intro c _
    congr 1
    convert key n c.support using 3

end N3


open Finset PowerSeries

namespace N3S

variable (O : ℕ → ℕ)
  (hO : ∀ n : ℕ, n * O n = n * O (n - 1) +
      ∑ k ∈ range (n + 1), if ¬ Even k ∧ 2 ≤ k then (k - 1).factorial * n.choose k * (k * O (n - k)) else 0)
  (h0 : O 0 = 1)

noncomputable def q (m : ℕ) : ℚ := (O m : ℚ) / (m.factorial : ℚ)

include hO in
theorem conv (m : ℕ) :
    ((m : ℚ) + 1) * q O (m + 1) = ∑ k ∈ range (m + 2), if Odd k then q O (m + 1 - k) else 0 := by
  have h := hO (m + 1)
  have h' : ((m + 1 : ℕ) : ℚ) * (O (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (O m : ℚ) +
      ∑ k ∈ range (m + 2), if ¬ Even k ∧ 2 ≤ k then
        ((k - 1).factorial : ℚ) * ((m + 1).choose k : ℚ) * ((k : ℚ) * (O (m + 1 - k) : ℚ)) else 0 := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Nat.add_sub_cancel] at this
    push_cast
    exact this
  have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hterm : ∀ k ∈ range (m + 2), (if Odd k then q O (m + 1 - k) else 0) =
      (if k = 1 then q O m else 0) + (if ¬ Even k ∧ 2 ≤ k then
        ((k - 1).factorial : ℚ) * ((m + 1).choose k : ℚ) * ((k : ℚ) * (O (m + 1 - k) : ℚ)) else 0)
          / ((m + 1).factorial : ℚ) := by
    intro k hk
    have hk' : k ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp
      · simp [q]
    · have hk1 : k ≠ 1 := by omega
      rw [if_neg hk1, zero_add]
      by_cases he : Even k
      · have : ¬ Odd k := Nat.not_odd_iff_even.2 he
        simp [he, this]
      · have ho : Odd k := Nat.not_even_iff_odd.1 he
        rw [if_pos ho, if_pos ⟨he, hk2⟩]
        have hc : ((m + 1).choose k : ℚ) * (k.factorial : ℚ) * ((m + 1 - k).factorial : ℚ) =
            ((m + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
        have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
        unfold q
        have hf2 : ((m + 1 - k).factorial : ℚ) ≠ 0 := by positivity
        rw [div_eq_div_iff hf2 hf, ← hc, hkf]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (m + 2)) 1,
    if_pos (by simp), ← Finset.sum_div]
  unfold q
  have hs := h'
  push_cast at hs
  rw [show (∑ i ∈ range (m + 2), if ¬Even i ∧ 2 ≤ i then ((i - 1).factorial : ℚ) *
      ((m + 1).choose i : ℚ) * ((i : ℚ) * (O (m + 1 - i) : ℚ)) else 0) =
      ((m : ℚ) + 1) * (O (m + 1) : ℚ) - ((m : ℚ) + 1) * (O m : ℚ) by linarith]
  rw [Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def Cv (m : ℕ) : ℚ := ∑ k ∈ range (m + 1), if Odd k then q O (m - k) else 0

include hO in
theorem mq_eq (m : ℕ) : (m : ℚ) * q O m = Cv O m := by
  cases m with
  | zero => simp [Cv]
  | succ m =>
    have := conv O hO m
    unfold Cv
    push_cast
    exact this

theorem Cv_two (m : ℕ) : Cv O (m + 2) = q O (m + 1) + Cv O m := by
  unfold Cv
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∀ j ∈ range (m + 1), (if Odd (j + 1 + 1) then q O (m + 2 - (j + 1 + 1)) else 0) =
      (if Odd j then q O (m - j) else 0) := by
    intro j _
    have e : m + 2 - (j + 1 + 1) = m - j := by omega
    have e2 : Odd (j + 1 + 1) ↔ Odd j := by
      rw [add_assoc, Nat.odd_add]; simp
    rw [e]
    by_cases h : Odd j
    · rw [if_pos (e2.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e2.1 h')), if_neg h]
  rw [Finset.sum_congr rfl this]
  simp
  ring

include hO in
theorem q_rec (m : ℕ) : ((m : ℚ) + 2) * q O (m + 2) = q O (m + 1) + m * q O m := by
  have h1 := mq_eq O hO (m + 2)
  rw [Cv_two, ← mq_eq O hO m] at h1
  push_cast at h1
  linarith

include hO h0 in
theorem q_zero_one : q O 0 = 1 ∧ q O 1 = 1 := by
  have h1 : q O 0 = 1 := by simp [q, h0]
  refine ⟨h1, ?_⟩
  have := conv O hO 0
  simp [Finset.sum_range_succ] at this
  rw [this, h1]

/-- coefficient relations of the first-order operator (1 - X^2) d/dX - 1 -/
theorem S_rel (S : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) (h0 : coeff 0 S = 1) :
    coeff 1 S = coeff 0 S ∧ ∀ k : ℕ,
      ((k : ℚ) + 2) * coeff (k + 2) S = coeff (k + 1) S + k * coeff k S := by
  have t : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    simpa [map_ofNat] using congrArg constantCoeff h
  let D (F : ℚ⟦X⟧) := (1-X^2)*d⁄dX ℚ F - F
  have s : D S = 0 := by
    have nz : S ≠ 0 := by rintro rfl; simp at h0
    apply mul_left_cancel₀ (mul_ne_zero t nz)
    have e := congrArg (derivative ℚ) hS
    simp [Derivation.leibniz,sq] at e
    unfold D
    linear_combination (1+X)*e-hS
  have d (F : ℚ⟦X⟧) (k : ℕ) : coeff (k+1) (D F) =
      ((k:ℚ)+2)*coeff (k+2) F - k*coeff k F - coeff (k+1) F := by
    cases k <;> simp [D,sub_mul,sq,mul_assoc,coeff_derivative] <;> ring
  have hd0 : ∀ F : ℚ⟦X⟧, constantCoeff (d⁄dX ℚ F) = coeff 1 F := fun F => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
  have d0 : coeff 0 (D S) = coeff 1 S - coeff 0 S := by
    simp [D, sub_mul, sq, mul_assoc, hd0]
  refine ⟨?_, fun k => ?_⟩
  · rw [s] at d0; simp at d0; rw [coeff_zero_eq_constantCoeff_apply]; linarith
  · have := d S k
    rw [s] at this
    simp at this
    linarith

include hO h0 in
theorem q_eq (S : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) (hS0 : coeff 0 S = 1) (m : ℕ) :
    q O m = coeff m S := by
  obtain ⟨r1, r2⟩ := S_rel S hS hS0
  obtain ⟨q0, q1⟩ := q_zero_one O hO h0
  have : ∀ m, q O m = coeff m S ∧ q O (m + 1) = coeff (m + 1) S := by
    intro m
    induction m with
    | zero => exact ⟨by rw [q0, hS0], by rw [q1, r1, hS0]⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have a1 := q_rec O hO m
      have a2 := r2 m
      have hm : ((m : ℚ) + 2) ≠ 0 := by positivity
      rw [ih.1, ih.2] at a1
      apply mul_left_cancel₀ hm
      linarith
  exact (this m).1

theorem L_eq (L : ℚ⟦X⟧) (hL0 : coeff 0 L = 0) (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X))
    (j : ℕ) : coeff j L = if Even j ∧ j ≠ 0 then -2 / (j : ℚ) else 0 := by
  have hd0 : ∀ F : ℚ⟦X⟧, constantCoeff (d⁄dX ℚ F) = coeff 1 F := fun F => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
  have h2X : ∀ n, coeff n (-(2 * X : ℚ⟦X⟧)) = if n = 1 then -2 else 0 := by
    intro n
    rw [show (2 * X : ℚ⟦X⟧) = C (2 : ℚ) * X by simp [map_ofNat], map_neg, coeff_C_mul, coeff_X]
    split_ifs <;> simp
  have c (k : ℕ) : ((k : ℚ) + 3) * coeff (k + 3) L - ((k : ℚ) + 1) * coeff (k + 1) L = 0 := by
    have := h2X (k + 2)
    rw [← hL] at this
    simp [sub_mul, sq, mul_assoc, coeff_derivative] at this
    linear_combination this
  have c0 : coeff 1 L = 0 := by
    have := h2X 0
    rw [← hL] at this
    simpa [sub_mul, sq, mul_assoc, hd0] using this
  have c1 : coeff 2 L = -1 := by
    have := h2X 1
    rw [← hL] at this
    simp [sub_mul, sq, mul_assoc, coeff_derivative] at this
    linarith
  have key : ∀ m, coeff (2 * m + 1) L = 0 ∧ coeff (2 * m + 2) L = -2 / ((2 * m + 2 : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using c0, ?_⟩
      rw [c1]; norm_num
    | succ m ih =>
      have e1 := c (2 * m)
      have e2 := c (2 * m + 1)
      have i1 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      have i2 : 2 * (m + 1) + 2 = 2 * m + 1 + 3 := by ring
      rw [i1, i2]
      have j1 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
      rw [j1] at e2
      constructor
      · have : ((2 * m : ℕ) : ℚ) + 3 ≠ 0 := by positivity
        apply mul_left_cancel₀ this
        rw [ih.1] at e1
        linarith
      · rw [ih.2] at e2
        push_cast at e2 ⊢
        have : (2 * (m : ℚ) + 1 + 3) ≠ 0 := by positivity
        have : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
        have : (2 * ((m : ℚ) + 1) + 2) ≠ 0 := by positivity
        field_simp at e2 ⊢
        have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have := mul_right_cancel₀ hm1 (show ((2 * (m : ℚ) + 1 + 3) * coeff (2 * m + 1 + 3) L) *
          ((m : ℚ) + 1) = (-2) * ((m : ℚ) + 1) by linarith)
        linarith
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases r with _ | r
    · subst hr; simpa using hL0
    · have : j = 2 * r + 2 := by omega
      subst this
      rw [(key r).2, if_pos ⟨⟨r + 1, by ring⟩, by omega⟩]
  · subst hr
    rw [(key r).1, if_neg]
    rintro ⟨he, -⟩
    exact (Nat.not_even_iff_odd.2 ⟨r, rfl⟩) he

include hO h0 in
theorem aG_eq (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) (hS0 : coeff 0 S = 1)
    (hL0 : coeff 0 L = 0) (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L))
    (n : ℕ) : (n.factorial : ℚ) * coeff n G =
      ((∑ k ∈ range (n + 1), if Even k ∧ 2 ≤ k then (k - 1).factorial * n.choose k * O (n - k) else 0 : ℕ) : ℚ) := by
  have hg : coeff n G = -(1 / 2) * ∑ k ∈ range (n + 1), coeff k L * coeff (n - k) S := by
    have := congrArg (coeff n) hG
    rw [show (2 * G : ℚ⟦X⟧) = C (2 : ℚ) * G by simp [map_ofNat], coeff_C_mul, map_neg, mul_comm S L,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i L * coeff j S) n] at this
    linarith
  rw [hg, Finset.mul_sum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [L_eq L hL0 hL k, ← q_eq O hO h0 S hS hS0 (n - k)]
  by_cases h : Even k ∧ 2 ≤ k
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h]
    have hc : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    unfold q
    have hf2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    have hk0 : (k : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast h.2
      linarith
    rw [← hc, hkf]
    field_simp
  · rw [if_neg h, if_neg]
    · simp
    · rintro ⟨he, hne⟩
      exact h ⟨he, by rcases he with ⟨r, hr⟩; omega⟩

end N3S


open Finset PowerSeries

namespace N3E

theorem S_exists (s : ℕ → ℚ) (s0 : s 0 = 1) (s1 : s 1 = 1)
    (hs : ∀ m : ℕ, ((m : ℚ) + 2) * s (m + 2) = s (m + 1) + m * s m) :
    (mk s) ^ 2 * (1 - X) = 1 + X := by
  set S := mk s with hSdef
  have hd0 : ∀ F : ℚ⟦X⟧, constantCoeff (d⁄dX ℚ F) = coeff 1 F := fun F => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
  have e : (1 - X ^ 2) * d⁄dX ℚ S = S := by
    ext k
    rcases k with _ | k
    · simp [sub_mul, hd0, hSdef, s0, s1]
    · have d : coeff (k+1) ((1 - X ^ 2) * d⁄dX ℚ S) = ((k:ℚ)+2)*coeff (k+2) S - k*coeff k S := by
        cases k <;> simp [sub_mul,sq,mul_assoc,coeff_derivative] <;> ring
      rw [d]
      simp only [hSdef, coeff_mk]
      linarith [hs k]
  set T := S ^ 2 * (1 - X) - (1 + X) with hT
  have eT : (1 + X) * d⁄dX ℚ T = T := by
    rw [hT]
    simp only [map_sub, map_add, Derivation.leibniz, sq, smul_eq_mul, derivative_X]
    simp only [Derivation.map_one_eq_zero]
    linear_combination (2 * S) * e
  have T0 : constantCoeff T = 0 := by
    simp [hT, hSdef, s0]
  have : T = 0 := by
    have rel0 : coeff 1 T = coeff 0 T := by
      have := congrArg (coeff 0) eT
      simp [add_mul, hd0] at this
      rw [coeff_zero_eq_constantCoeff_apply]
      linarith
    have rel : ∀ j : ℕ, ((j : ℚ) + 2) * coeff (j + 2) T + ((j : ℚ) + 1) * coeff (j + 1) T =
        coeff (j + 1) T := by
      intro j
      have := congrArg (coeff (j + 1)) eT
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative] at this
      push_cast at this
      linarith
    have : ∀ k, coeff k T = 0 := by
      intro k
      induction k with
      | zero => simpa using T0
      | succ k ih =>
        rcases k with _ | j
        · rw [rel0]; exact ih
        · have := rel j
          rw [ih] at this
          have hj : ((j : ℚ) + 2) ≠ 0 := by positivity
          have : ((j : ℚ) + 2) * coeff (j + 2) T = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left hj
    ext k
    simp [this k]
  rw [hT] at this
  exact sub_eq_zero.1 this

noncomputable def Lser : ℚ⟦X⟧ := mk fun j => if Even j ∧ j ≠ 0 then -2 / (j : ℚ) else 0

theorem L_exists : coeff 0 Lser = 0 ∧ (1 - X ^ 2) * derivative ℚ Lser = -(2 * X) := by
  have hd0 : ∀ F : ℚ⟦X⟧, constantCoeff (d⁄dX ℚ F) = coeff 1 F := fun F => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
  refine ⟨by simp [Lser], ?_⟩
  ext k
  rw [show (2 * X : ℚ⟦X⟧) = C (2 : ℚ) * X by simp [map_ofNat], map_neg, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k
  · simp [sub_mul, hd0, Lser]
  · simp [sub_mul, sq, mul_assoc, coeff_derivative, Lser]
    norm_num
  · simp only [sub_mul, one_mul, sq, mul_assoc, map_sub, coeff_succ_X_mul, coeff_derivative, Lser,
      coeff_mk]
    rw [if_neg (show k + 1 + 1 ≠ 1 by omega)]
    have e1 : Even (k + 1 + 1 + 1) ↔ Even (k + 1) := by
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 by ring, Nat.even_add]; simp
    by_cases h : Even (k + 1)
    · rw [if_pos ⟨e1.2 h, by omega⟩, if_pos ⟨h, by omega⟩]
      push_cast
      have : ((k : ℚ) + 1) ≠ 0 := by positivity
      have : ((k : ℚ) + 1 + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring
    · rw [if_neg (fun h' => h (e1.1 h'.1)), if_neg (fun h' => h h'.1)]
      simp

end N3E


open OMA.S_oeis_a096471_c2 PowerSeries in
theorem sol : ∀ S L G : ℚ⟦X⟧, S ^ 2 * (1 - X) = 1 + X →
    coeff 0 S = 1 →
    coeff 0 L = 0 →
    (1 - X ^ 2) * derivative ℚ L = -(2 * X) →
    2 * G = -(S * L) →
    ∀ n : ℕ, 5 ≤ n →
      (1) * a G n + (-3) * a G (n - 1) +
        (-3 + 8 * (n : ℚ) - 2 * (n : ℚ) ^ 2) * a G (n - 2) + (30 - 23 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * a G (n - 3) +
        (21 - 73 * (n : ℚ) + 49 * (n : ℚ) ^ 2 - 12 * (n : ℚ) ^ 3 + (n : ℚ) ^ 4) * a G (n - 4) + (-300 + 295 * (n : ℚ) - 107 * (n : ℚ) ^ 2 + 17 * (n : ℚ) ^ 3 - (n : ℚ) ^ 4) * a G (n - 5) = 0 := by
  intro S L G hS h0 _ hL hG n hn
  have t : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    simpa [map_ofNat] using congrArg constantCoeff h
  let D (F : ℚ⟦X⟧) := (1-X^2)*d⁄dX ℚ F - F
  have s : D S = 0 := by
    have nz : S ≠ 0 := by rintro rfl; simp at h0
    apply mul_left_cancel₀ (mul_ne_zero t nz)
    have e := congrArg (derivative ℚ) hS
    simp [Derivation.leibniz,sq] at e
    unfold D
    linear_combination (1+X)*e-hS
  have g : D G = X*S := by
    apply mul_left_cancel₀ t
    have e := congrArg (derivative ℚ) hG
    simp [Derivation.leibniz,show d⁄dX ℚ (2:ℚ⟦X⟧) = 0 from (derivative ℚ).map_natCast 2] at e
    unfold D at *
    linear_combination (1-X^2)*e-hG-L*s-S*hL
  have d (F : ℚ⟦X⟧) (k : ℕ) : coeff (k+1) (D F) =
      ((k:ℚ)+2)*coeff (k+2) F - k*coeff k F - coeff (k+1) F := by
    cases k <;> simp [D,sub_mul,sq,mul_assoc,coeff_derivative] <;> ring
  have b (k : ℕ) := d G k
  simp only [g,coeff_succ_X_mul] at b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := d S (m+1)
  have f := d S m
  simp only [s,map_zero,b,a,Nat.reduceSubDiff,Nat.factorial_succ] at h f ⊢
  push_cast at h f ⊢
  linear_combination (m.factorial:ℚ)*(m+1)*(m+2)*(f-(m+4)*h)

open Equiv Finset PowerSeries OMA.S_oeis_a096471_c2

theorem O_zero : N3.O 0 = 1 := by
  unfold N3.O
  rw [Finset.filter_true_of_mem]
  · simp
  · intro σ _
    rw [Subsingleton.elim σ 1]
    simp [N3.ev]

theorem count_eq (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) (hS0 : coeff 0 S = 1)
    (hL0 : coeff 0 L = 0) (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L))
    (n : ℕ) : (oneEvenCycle n : ℚ) = a G n := by
  have hc : oneEvenCycle n = #{σ : Perm (Fin n) | N3.ev σ = 1} := rfl
  rw [hc, N3.A_fin, a, N3S.aG_eq N3.O N3.O_fin O_zero S L G hS hS0 hL0 hL hG]

theorem solution_main : type_of% @OMA.S_oeis_a096471_c2.main := by
  refine ⟨count_eq, sol, fun n hn => ?_⟩
  obtain ⟨q0, q1⟩ := N3S.q_zero_one N3.O N3.O_fin O_zero
  have hS := N3E.S_exists (N3S.q N3.O) q0 q1 (N3S.q_rec N3.O N3.O_fin)
  have hS0 : coeff 0 (mk (N3S.q N3.O)) = 1 := by simp [q0]
  obtain ⟨hL0, hL⟩ := N3E.L_exists
  have hG : 2 * (C (-(1 / 2) : ℚ) * (mk (N3S.q N3.O) * N3E.Lser)) = -(mk (N3S.q N3.O) * N3E.Lser) := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) by simp [map_ofNat], ← mul_assoc, ← map_mul]
    norm_num
  simp only [count_eq _ _ _ hS hS0 hL0 hL hG]
  exact sol _ _ _ hS hS0 hL0 hL hG n hn

end OMA.P_oeis_a096471_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a096471_c2.main :=
  OMA.P_oeis_a096471_c2.solution_main
