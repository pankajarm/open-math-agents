import OMAStatements.S_mo_472701_c2
import Mathlib

/-!
Proof of mo-472701-c2. For out-stubs `a` at distinct positions and pairwise disjoint target
sets `B j`, the permutations with `σ (a j) ∈ B j` number `(∏ |B j|) * (N - k)!`: the fibre of
`σ ↦ σ ∘ a` over each embedding has the same size (any two embeddings differ by a permutation),
and these fibres partition all `N!` permutations over `N.descFactorial k` embeddings. Summing over
the `n.descFactorial k * d ^ k` rooted out-stub choices gives the exact formula; the limit follows
from `n.descFactorial k * (nd - k)! / (nd)! = ∏ (n - i) / (nd - i)`.
-/

namespace C2_472701

open Finset Filter

variable {X : Type} [Fintype X] [DecidableEq X]

lemma fiber_eq {k : ℕ} (a t : Fin k ↪ X) :
    (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) = t j)).card =
      (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) = a j)).card := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (a : Fin k → X) (t : Fin k → X)
    a.injective t.injective
  refine Finset.card_nbij' (fun σ => τ⁻¹ * σ) (fun σ => τ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    intro j
    rw [Equiv.Perm.mul_apply, hσ j, ← hτ j]
    simp
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    intro j
    rw [Equiv.Perm.mul_apply, hσ j, hτ j]
  · intro σ _
    simp
  · intro σ _
    simp

lemma stab_mul {k : ℕ} (a : Fin k ↪ X) :
    (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) = a j)).card *
      (Fintype.card X).descFactorial k = (Fintype.card X).factorial := by
  have h1 : (univ : Finset (Equiv.Perm X)).card = ∑ t : Fin k ↪ X,
      (univ.filter (fun σ : Equiv.Perm X => a.trans σ.toEmbedding = t)).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm X => a.trans σ.toEmbedding) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simpa using this
  have h2 : ∀ t : Fin k ↪ X,
      (univ.filter (fun σ : Equiv.Perm X => a.trans σ.toEmbedding = t)).card =
      (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) = a j)).card := by
    intro t
    rw [← fiber_eq a t]
    congr 1
    apply Finset.filter_congr
    intro σ _
    rw [Function.Embedding.ext_iff]
    simp
  rw [Finset.card_univ, Fintype.card_perm] at h1
  rw [h1, Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, smul_eq_mul, mul_comm]

lemma stab_card {k : ℕ} (a : Fin k ↪ X) :
    (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) = a j)).card =
      (Fintype.card X - k).factorial := by
  have hk : k ≤ Fintype.card X := by
    simpa using Fintype.card_le_of_embedding a
  have hpos : 0 < (Fintype.card X).descFactorial k := Nat.descFactorial_pos.mpr hk
  have h := stab_mul a
  rw [← Nat.factorial_mul_descFactorial hk] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

lemma count_perm {k : ℕ} (a : Fin k ↪ X) (B : Fin k → Finset X)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) ∈ B j)).card =
      (∏ j, (B j).card) * (Fintype.card X - k).factorial := by
  set T := (univ : Finset (Fin k ↪ X)).filter (fun t => ∀ j, t j ∈ B j) with hT
  have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm X => a.trans σ.toEmbedding)
      (s := univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) ∈ B j)) (t := T)
      (by
        intro σ hσ
        have hσ' : ∀ j, σ (a j) ∈ B j := by simpa using hσ
        rw [Finset.mem_coe, hT, mem_filter]
        exact ⟨mem_univ _, fun j => by simpa using hσ' j⟩)
  have h2 : ∀ t ∈ T,
      ((univ.filter (fun σ : Equiv.Perm X => ∀ j, σ (a j) ∈ B j)).filter
        (fun σ => a.trans σ.toEmbedding = t)).card = (Fintype.card X - k).factorial := by
    intro t ht
    simp only [hT, mem_filter, mem_univ, true_and] at ht
    rw [← stab_card a, ← fiber_eq a t, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro σ _
    rw [Function.Embedding.ext_iff]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨fun j => by rw [h j]; exact ht j, h⟩
  have h3 : T.card = ∏ j, (B j).card := by
    rw [← Fintype.card_piFinset]
    refine Finset.card_bij (fun t _ => (t : Fin k → X)) ?_ ?_ ?_
    · intro t ht
      simp only [hT, mem_filter, mem_univ, true_and] at ht
      simpa [Fintype.mem_piFinset] using ht
    · intro t₁ _ t₂ _ h
      exact DFunLike.coe_injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have := hB i j hne
        exact Finset.disjoint_left.mp this (hf i) (hij ▸ hf j)
      refine ⟨⟨f, hinj⟩, ?_, rfl⟩
      simp only [hT, mem_filter, mem_univ, true_and]
      exact hf
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, h3, smul_eq_mul]

lemma rooted_total (n d k : ℕ) [NeZero k] :
    ∑ σ : Equiv.Perm (Fin n × Fin d), OMA.S_mo_472701_c2.rootedCycles σ k =
      n.descFactorial k * d ^ k * (d ^ k * (n * d - k).factorial) := by
  classical
  set S := (univ : Finset (Fin k → Fin n × Fin d)).filter
    (fun s => Function.Injective (fun j => (s j).1)) with hS
  have hswap : ∑ σ : Equiv.Perm (Fin n × Fin d), OMA.S_mo_472701_c2.rootedCycles σ k =
      ∑ s ∈ S, (univ.filter (fun σ : Equiv.Perm (Fin n × Fin d) =>
        ∀ j, (σ (s j)).1 = (s (j + 1)).1)).card := by
    simp only [OMA.S_mo_472701_c2.rootedCycles, Finset.card_filter]
    rw [Finset.sum_comm, hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : Function.Injective (fun j => (s j).1)
    · simp [hs]
    · simp [hs]
  have hfib : ∀ s ∈ S, (univ.filter (fun σ : Equiv.Perm (Fin n × Fin d) =>
        ∀ j, (σ (s j)).1 = (s (j + 1)).1)).card = d ^ k * (n * d - k).factorial := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    have hsinj : Function.Injective s := by
      intro i j hij
      exact hs (by simp only [hij])
    let a : Fin k ↪ Fin n × Fin d := ⟨s, hsinj⟩
    let B : Fin k → Finset (Fin n × Fin d) :=
      fun j => ({(s (j + 1)).1} : Finset (Fin n)) ×ˢ (univ : Finset (Fin d))
    have hB : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      rintro x hxi hxj
      simp only [B, mem_product, mem_singleton, mem_univ, and_true] at hxi hxj
      have : i + 1 = j + 1 := hs (hxi.symm.trans hxj)
      exact hij (add_right_cancel this)
    have hc := count_perm a B hB
    have hBc : ∀ j, (B j).card = d := by
      intro j; simp [B]
    simp only [hBc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
      at hc
    rw [← hc]
    congr 1
    apply Finset.filter_congr
    intro σ _
    simp only [a, B, mem_product, mem_singleton, mem_univ, and_true,
      Function.Embedding.coeFn_mk]
  have hScard : S.card = n.descFactorial k * d ^ k := by
    have : (univ : Finset ((Fin k ↪ Fin n) × (Fin k → Fin d))).card =
        n.descFactorial k * d ^ k := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun]
      simp
    rw [← this]
    symm
    refine Finset.card_bij (fun p _ => fun j => (p.1 j, p.2 j)) ?_ ?_ ?_
    · intro p _
      simp only [hS, mem_filter, mem_univ, true_and]
      exact p.1.injective
    · intro p _ q _ h
      have h1 : ∀ j, p.1 j = q.1 j ∧ p.2 j = q.2 j := fun j => by
        have := congrFun h j
        simpa using this
      exact Prod.ext (Function.Embedding.ext fun j => (h1 j).1) (funext fun j => (h1 j).2)
    · intro s hs
      simp only [hS, mem_filter, mem_univ, true_and] at hs
      exact ⟨(⟨fun j => (s j).1, hs⟩, fun j => (s j).2), mem_univ _, rfl⟩
  rw [hswap, Finset.sum_congr rfl hfib, Finset.sum_const, hScard, smul_eq_mul]

lemma factor_tendsto (d i : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((n : ℝ) - i) / ((n : ℝ) * d - i)) atTop (nhds (1 / (d : ℝ))) := by
  have hd' : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : Tendsto (fun n : ℕ => (i : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
  have hnum : Tendsto (fun n : ℕ => 1 - (i : ℝ) / n) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h0
  have hden : Tendsto (fun n : ℕ => (d : ℝ) - (i : ℝ) / n) atTop (nhds ((d : ℝ) - 0)) :=
    tendsto_const_nhds.sub h0
  have := hnum.div hden (by simpa using hd')
  rw [sub_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Pi.div_apply]
  field_simp

lemma cast_desc (m k : ℕ) (hk : k ≤ m) :
    ((m.descFactorial k : ℕ) : ℝ) = ∏ i ∈ range k, ((m : ℝ) - i) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega)]

end C2_472701

open C2_472701 Filter Finset in
theorem OMA.solution : type_of% @OMA.S_mo_472701_c2.main := by
  have hexact : ∀ (n d k : ℕ) [NeZero k],
      OMA.S_mo_472701_c2.expectedCycles n d k =
        (n.descFactorial k * d ^ (2 * k) * (n * d - k).factorial : ℚ) /
          (k * (n * d).factorial) := by
    intro n d k _
    unfold OMA.S_mo_472701_c2.expectedCycles
    rw [← Nat.cast_sum, rooted_total]
    push_cast
    rw [two_mul, pow_add]
    ring
  refine ⟨hexact, ?_⟩
  intro d k _ hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ range k, (((n : ℝ) - i) / ((n : ℝ) * d - i)))
      atTop (nhds (∏ i ∈ range k, (1 / (d : ℝ)))) :=
    tendsto_finsetProd _ (fun i _ => factor_tendsto d i hd)
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) ^ (2 * k) / k *
      ∏ i ∈ range k, (((n : ℝ) - i) / ((n : ℝ) * d - i)))
      atTop (nhds ((d : ℝ) ^ (2 * k) / k * ∏ i ∈ range k, (1 / (d : ℝ)))) :=
    tendsto_const_nhds.mul hprod
  have htarget : (d : ℝ) ^ (2 * k) / k * ∏ i ∈ range k, (1 / (d : ℝ)) = (d : ℝ) ^ k / k := by
    rw [Finset.prod_const, Finset.card_range, two_mul, pow_add, div_pow, one_pow]
    field_simp
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hnd : k ≤ n * d := le_trans hn (Nat.le_mul_of_pos_right n hd)
  rw [hexact]
  push_cast
  have hfac : ((n * d).factorial : ℝ) =
      ((n * d - k).factorial : ℝ) * (((n * d).descFactorial k : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial hnd]
  have h1 := cast_desc n k hn
  have h2 := cast_desc (n * d) k hnd
  push_cast at h2
  rw [hfac, h2, h1, Finset.prod_div_distrib]
  have hkpos : (k : ℝ) ≠ 0 := by
    have : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    exact_mod_cast this.ne'
  have hfpos : ((n * d - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hdpos : (∏ i ∈ range k, ((n : ℝ) * d - i)) ≠ 0 := by
    rw [← h2]
    exact_mod_cast (Nat.descFactorial_pos.mpr hnd).ne'
  field_simp
