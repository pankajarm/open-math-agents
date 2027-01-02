import OMAStatements.S_mo_347783_c2
import Mathlib

/-!
Orbit counting gives (1). A d-cycle acts transitively, so for total ramification the nodes are free choices of transpositions.
For d = 3 the products of m transpositions are equidistributed on the permutations of the right sign.
-/

namespace NodalHurwitz
open OMA.S_mo_347783_c2 Equiv Finset

variable {d m δ : ℕ}

lemma isSwap_conj (g s : Perm (Fin d)) (h : s.IsSwap) : (g * s * g⁻¹).IsSwap := by
  rw [Perm.isSwap_iff_cycleType] at h ⊢
  rw [Perm.cycleType_conj, h]

lemma conn_conj (g : Perm (Fin d)) {S S' : Set (Perm (Fin d))} (hS : ∀ s ∈ S, g * s * g⁻¹ ∈ S') (h : Conn S) : Conn S' := by
  intro a b
  obtain ⟨x, hx, hxa⟩ := h (g⁻¹ a) (g⁻¹ b)
  refine ⟨g * x * g⁻¹, ?_, by rw [Perm.mul_apply, Perm.mul_apply, hxa]; exact g.apply_symm_apply b⟩
  have h1 : Subgroup.closure S ≤ (Subgroup.closure S').comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro s hs
    exact Subgroup.subset_closure (hS s hs)
  exact h1 hx

lemma prod_conj (g : Perm (Fin d)) (τ : Fin m → Perm (Fin d)) :
    (List.ofFn fun i => g * τ i * g⁻¹).prod = g * (List.ofFn τ).prod * g⁻¹ := by
  have := map_list_prod (MulAut.conj g) (List.ofFn τ)
  rw [List.map_ofFn] at this
  exact this.symm

lemma cover_smul (μ : Multiset ℕ) (g : ConjAct (Perm (Fin d))) (p : Data d m δ) (h : IsCover μ p) : IsCover μ (g • p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (g • p).1 = fun i => ConjAct.ofConjAct g * p.1 i * (ConjAct.ofConjAct g)⁻¹ := rfl
  have e2 : (g • p).2 = fun i => ConjAct.ofConjAct g * p.2 i * (ConjAct.ofConjAct g)⁻¹ := rfl
  refine ⟨fun i => by rw [e1]; exact isSwap_conj _ _ (h1 i), fun i => by rw [e2]; exact isSwap_conj _ _ (h2 i), ?_, ?_⟩
  · rw [e1, prod_conj, ← h3]
    congr 1
    exact Perm.partition_eq_of_isConj.mp (isConj_iff.mpr ⟨ConjAct.ofConjAct g, rfl⟩).symm
  · refine conn_conj (ConjAct.ofConjAct g) ?_ h4
    rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

lemma H_eq (d : ℕ) (μ : Multiset ℕ) (m δ : ℕ) :
    H d μ m δ = (Nat.card {p : Data d m δ // IsCover μ p} : ℚ) / (d.factorial * m.factorial * δ.factorial) := by
  classical
  set S : Finset (Data d m δ) := univ.filter fun p => IsCover μ p
  have hS : (Nat.card {p : Data d m δ // IsCover μ p}) = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let π : Data d m δ → IsoClass d m δ := Quotient.mk''
  have hset : (π '' {p | IsCover μ p}) = ((S.image π : Finset (IsoClass d m δ)) : Set (IsoClass d m δ)) := by
    rw [coe_image]; congr 1; ext p; simp [S]
  have hG : Nat.card (ConjAct (Perm (Fin d))) = d.factorial := by
    rw [Nat.card_congr ConjAct.ofConjAct.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hfib : ∀ c ∈ S.image π, ((S.filter fun p => π p = c).card) * autCard c.out = d.factorial := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    have hout : IsCover μ (π p).out := by
      have h1 : (π p).out ∈ MulAction.orbit (ConjAct (Perm (Fin d))) p := by
        rw [← MulAction.orbitRel_apply]
        exact Quotient.exact' (Quotient.out_eq' _)
      obtain ⟨g, hg⟩ := h1
      rw [← hg]
      exact cover_smul μ g p (mem_filter.mp hp).2
    have h2 : (S.filter fun q => π q = π p).card = Nat.card (MulAction.orbit (ConjAct (Perm (Fin d))) (π p).out) := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
      have h3 : q ∈ MulAction.orbit (ConjAct (Perm (Fin d))) (π p).out ↔ π q = π p := by
        rw [← MulAction.orbitRel_apply]
        exact (Quotient.eq''.symm).trans (by rw [Quotient.out_eq'])
      rw [mem_filter, h3]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨g, hg⟩ := h3.mpr h
      rw [← hg]
      exact mem_filter.mpr ⟨mem_univ _, cover_smul μ g _ hout⟩
    rw [h2, autCard, ← hG, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct (Perm (Fin d))) (π p).out)
  have hH : H d μ m δ = ∑ c ∈ S.image π, 1 / ((m.factorial * δ.factorial * autCard c.out : ℕ) : ℚ) := by
    rw [H]
    exact (finsum_mem_congr hset fun _ _ => rfl).trans (finsum_mem_coe_finset _ _)
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hδ : (δ.factorial : ℚ) ≠ 0 := by exact_mod_cast δ.factorial_ne_zero
  have hd : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  rw [hH, hS, card_eq_sum_card_image π S, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun c hc => ?_
  have h1 : ((S.filter fun p => π p = c).card : ℚ) * autCard c.out = d.factorial := by exact_mod_cast hfib c hc
  have h2 : (autCard c.out : ℚ) ≠ 0 := fun h => hd (by rw [← h1, h, mul_zero])
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [← h1]; ring

lemma collide (μ : Multiset ℕ) (p : Data d m δ) :
    IsCover μ p ↔ IsSmoothCover μ (List.ofFn p.1 ++ (List.ofFn p.2).flatMap fun s => [s, s]) := by
  have hmem : ∀ s, s ∈ (List.ofFn p.1 ++ (List.ofFn p.2).flatMap fun s => [s, s]) ↔ s ∈ Set.range p.1 ∪ Set.range p.2 := fun s => by
    simp [List.mem_flatMap, List.mem_ofFn, eq_comm]
  have hprod : ∀ l : List (Perm (Fin d)), (∀ s ∈ l, s.IsSwap) → (l.flatMap fun s => [s, s]).prod = 1 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a * a = 1 := by
        obtain ⟨x, y, -, rfl⟩ := hl a (by simp)
        exact swap_mul_self x y
      rw [List.flatMap_cons, List.prod_append, ih fun s hs => hl s (by simp [hs])]
      simp [ha]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · rcases (hmem s).mp hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [h1 i, h2 i]
    · rw [List.prod_append, hprod _ (by simpa [List.mem_ofFn] using h2), mul_one, h3]
    · rwa [show {s | s ∈ List.ofFn p.1 ++ (List.ofFn p.2).flatMap fun s => [s, s]} = Set.range p.1 ∪ Set.range p.2 from
        Set.ext hmem]
  · rintro ⟨h1, h2, h3⟩
    have h5 : ∀ j, (p.2 j).IsSwap := fun j => h1 _ ((hmem _).mpr (Or.inr ⟨j, rfl⟩))
    refine ⟨fun i => h1 _ ((hmem _).mpr (Or.inl ⟨i, rfl⟩)), h5, ?_, ?_⟩
    · rwa [List.prod_append, hprod _ (by simpa [List.mem_ofFn] using h5), mul_one] at h2
    · rwa [show {s | s ∈ List.ofFn p.1 ++ (List.ofFn p.2).flatMap fun s => [s, s]} = Set.range p.1 ∪ Set.range p.2 from
        Set.ext hmem] at h3

lemma parts_cycle (hd : 2 ≤ d) (σ : Perm (Fin d)) : σ.partition.parts = {d} ↔ σ.cycleType = {d} := by
  constructor
  · intro h
    rw [← Perm.filter_parts_partition_eq_cycleType, h, Multiset.filter_singleton, if_pos hd]
  · intro h
    have h1 : σ.support.card = d := by rw [← Perm.sum_cycleType, h]; simp
    rw [Perm.parts_partition, h, h1]; simp

lemma trans_cycle {σ : Perm (Fin d)} (h : σ.cycleType = {d}) {S : Set (Perm (Fin d))} (hσ : σ ∈ Subgroup.closure S) : Conn S := by
  have h1 : σ.support = univ := by
    apply eq_univ_of_card; rw [← Perm.sum_cycleType, h]; simp
  have hc : σ.IsCycle := by rw [← Perm.card_cycleType_eq_one, h]; simp
  intro a b
  have ha : ∀ x, σ x ≠ x := fun x => Perm.mem_support.mp (by rw [h1]; exact mem_univ x)
  obtain ⟨i, hi⟩ := hc.exists_zpow_eq (ha a) (ha b)
  exact ⟨σ ^ i, zpow_mem hσ i, hi⟩

lemma prod_mem (τ : Fin m → Perm (Fin d)) (S : Set (Perm (Fin d))) :
    (List.ofFn τ).prod ∈ Subgroup.closure (Set.range τ ∪ S) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_ofFn] at hx
  exact Subgroup.subset_closure (Or.inl hx)

lemma card_swaps (hd : 2 ≤ d) : Nat.card {s : Perm (Fin d) // s.IsSwap} = d.choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Perm.isSwap_iff_cycleType]
  rw [Perm.card_of_cycleType]
  simp [hd, Nat.choose_eq_factorial_div_factorial hd, mul_comm]

/-- Sequences of `m` transpositions whose product is a `d`-cycle. -/
abbrev Seqs (d m : ℕ) : Type := {τ : Fin m → Perm (Fin d) // (∀ i, (τ i).IsSwap) ∧ (List.ofFn τ).prod.cycleType = {d}}

lemma card_one_part (hd : 2 ≤ d) (m δ : ℕ) :
    Nat.card {p : Data d m δ // IsCover {d} p} = Nat.card (Seqs d m) * d.choose 2 ^ δ := by
  rw [← card_swaps hd]
  have e : Nat.card (Fin δ → {s : Perm (Fin d) // s.IsSwap}) = Nat.card {s : Perm (Fin d) // s.IsSwap} ^ δ := by
    rw [Nat.card_fun]; simp
  rw [← e, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => (⟨p.1.1, p.2.1, (parts_cycle hd _).mp p.2.2.2.1⟩, fun j => ⟨p.1.2 j, p.2.2.1 j⟩)
      invFun := fun q => ⟨(q.1.1, fun j => (q.2 j).1), q.1.2.1, fun j => (q.2 j).2, (parts_cycle hd _).mpr q.1.2.2,
        trans_cycle q.1.2.2 (prod_mem _ _)⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }

/-- The number of sequences of `m` transpositions with product `σ`. -/
noncomputable def cnt (m : ℕ) (σ : Perm (Fin 3)) : ℕ :=
  Nat.card {τ : Fin m → Perm (Fin 3) // (∀ i, (τ i).IsSwap) ∧ (List.ofFn τ).prod = σ}

open scoped Classical in
lemma cnt_succ (m : ℕ) (σ : Perm (Fin 3)) : cnt (m + 1) σ = ∑ s : {s : Perm (Fin 3) // s.IsSwap}, cnt m (s.1⁻¹ * σ) := by
  simp only [cnt]
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun τ => ⟨⟨τ.1 0, τ.2.1 0⟩, ⟨fun i => τ.1 i.succ, fun i => τ.2.1 i.succ, by
        have := τ.2.2
        rw [List.ofFn_succ, List.prod_cons] at this
        exact eq_inv_mul_of_mul_eq this⟩⟩
      invFun := fun q => ⟨Fin.cons q.1.1 q.2.1, fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact q.1.2
          · exact q.2.2.1 j, by
        rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [q.2.2.2, mul_inv_cancel_left]⟩
      left_inv := fun τ => Subtype.ext (Fin.cons_self_tail τ.1)
      right_inv := fun q => rfl }

lemma sign3 : ∀ σ : Perm (Fin 3), σ.IsSwap ↔ Perm.sign σ = -1 := by
  intro σ
  refine ⟨fun h => h.sign_eq, ?_⟩
  revert σ
  unfold Perm.IsSwap
  decide

open scoped Classical in
lemma cnt_eq (m : ℕ) : ∀ σ : Perm (Fin 3), cnt (m + 1) σ = if Perm.sign σ = (-1) ^ (m + 1) then 3 ^ m else 0 := by
  have h3 : Fintype.card {s : Perm (Fin 3) // s.IsSwap} = 3 := by
    rw [← Nat.card_eq_fintype_card, card_swaps (by norm_num)]; rfl
  induction m with
  | zero =>
    intro σ
    rw [cnt_succ]
    have h0 : ∀ ρ : Perm (Fin 3), cnt 0 ρ = if ρ = 1 then 1 else 0 := fun ρ => by
      by_cases h : ρ = 1
      · subst h
        rw [if_pos rfl, cnt, Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨Fin.elim0, fun i => i.elim0, by simp⟩⟩⟩
      · rw [if_neg h, cnt, Nat.card_eq_zero]
        exact Or.inl ⟨fun a => h (by simpa using a.2.2.symm)⟩
    simp only [h0, inv_mul_eq_one]
    by_cases h : σ.IsSwap
    · rw [if_pos (by simpa using (sign3 σ).mp h), sum_eq_single ⟨σ, h⟩]
      · simp
      · intro b _ hb; exact if_neg fun e => hb (Subtype.ext e)
      · simp
    · rw [if_neg (by simpa using fun e => h ((sign3 σ).mpr e))]
      exact sum_eq_zero fun s _ => if_neg fun e : s.1 = σ => h (e ▸ s.2)
  | succ m ih =>
    intro σ
    rw [cnt_succ]
    have h1 : ∀ s : {s : Perm (Fin 3) // s.IsSwap}, cnt (m + 1) (s.1⁻¹ * σ) =
        if Perm.sign σ = (-1) ^ (m + 1 + 1) then 3 ^ m else 0 := fun s => by
      rw [ih, map_mul, Perm.sign_inv, s.2.sign_eq]
      congr 1
      rw [pow_succ _ (m + 1), mul_neg_one, neg_one_mul, neg_eq_iff_eq_neg]
    rw [sum_congr rfl fun s _ => h1 s, sum_const, card_univ, h3]
    split_ifs
    · rw [smul_eq_mul, pow_succ]; ring
    · simp

lemma card_seqs (k : ℕ) : Nat.card (Seqs 3 (2 * k + 2)) = 2 * 3 ^ (2 * k + 1) := by
  classical
  have h1 : Nat.card (Seqs 3 (2 * k + 2)) = ∑ σ : {σ : Perm (Fin 3) // σ.cycleType = {3}}, cnt (2 * k + 1 + 1) σ.1 := by
    simp only [cnt]
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun τ => ⟨⟨_, τ.2.2⟩, ⟨τ.1, τ.2.1, rfl⟩⟩
        invFun := fun q => ⟨q.2.1, q.2.2.1, by rw [q.2.2.2]; exact q.1.2⟩
        left_inv := fun τ => rfl
        right_inv := by rintro ⟨⟨σ, h⟩, ⟨τ, h1, h2⟩⟩; obtain rfl : σ = (List.ofFn τ).prod := h2.symm; rfl }
  have h2 : Fintype.card {σ : Perm (Fin 3) // σ.cycleType = {3}} = 2 := by
    rw [Fintype.card_subtype, Perm.card_of_cycleType]
    simp [Nat.factorial]
  rw [h1, sum_congr rfl fun σ _ => ?_, sum_const, card_univ, h2, smul_eq_mul]
  have h3 : Perm.sign σ.1 = 1 := by rw [Perm.sign_of_cycleType, σ.2]; decide
  rw [cnt_eq, h3, if_pos]
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp

lemma value (k δ : ℕ) : 3 * H 3 {3} (2 * k + 2) δ = 3 ^ (2 * k + 1 + δ) / ((2 * k + 2).factorial * δ.factorial) := by
  rw [H_eq, card_one_part (by norm_num), card_seqs, show Nat.choose 3 2 = 3 from rfl]
  have hm : ((2 * k + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hδ : (δ.factorial : ℚ) ≠ 0 := by exact_mod_cast δ.factorial_ne_zero
  rw [show (Nat.factorial 3 : ℚ) = 6 by norm_num [Nat.factorial]]
  push_cast
  field_simp
  ring

end NodalHurwitz

open OMA.S_mo_347783_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_347783_c2.main := by
  refine ⟨fun d μ m δ => ⟨Set.toFinite _, NodalHurwitz.H_eq d μ m δ⟩, fun d μ m δ p => NodalHurwitz.collide μ p,
    fun d m δ hd => ?_, NodalHurwitz.value, ?_, ?_⟩
  · rw [NodalHurwitz.H_eq, NodalHurwitz.H_eq, NodalHurwitz.card_one_part hd, NodalHurwitz.card_one_part hd]
    have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hδ : (δ.factorial : ℚ) ≠ 0 := by exact_mod_cast δ.factorial_ne_zero
    have hd' : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    push_cast
    rw [pow_zero, Nat.factorial_zero]
    field_simp
    simp
  · have := NodalHurwitz.value 0 0
    norm_num [Nat.factorial] at this ⊢
    linarith
  · have := NodalHurwitz.value 1 0
    norm_num [Nat.factorial] at this ⊢
    linarith
