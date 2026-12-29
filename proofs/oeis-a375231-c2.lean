import OMAStatements.S_oeis_a375231_c2

namespace OMA.P_oeis_a375231_c2
open OMA.S_oeis_a375231_c2 Finset

section count
variable {ι : Type} [Fintype ι] [DecidableEq ι] (col : ι → Bool)

/-- A permutation is good when every moved point changes colour. -/
def Good (σ : Equiv.Perm ι) : Prop := ∀ i, σ i = i ∨ col (σ i) ≠ col i

instance (σ : Equiv.Perm ι) : Decidable (Good col σ) := by unfold Good; infer_instance

/-- The points of `S` of colour `b`. -/
abbrev Cls (S : Finset ι) (b : Bool) : Type := {i // i ∈ S ∧ col i = b}

lemma fwd {S : Finset ι} {σ : Equiv.Perm ι} (hg : Good col σ) (hS : σ.support = S) (b : Bool)
    (i : ι) (hi : i ∈ S ∧ col i = b) : σ i ∈ S ∧ col (σ i) = !b := by
  have hs : i ∈ σ.support := (Finset.ext_iff.1 hS i).2 hi.1
  refine ⟨(Finset.ext_iff.1 hS _).1 (Equiv.Perm.apply_mem_support.2 hs), ?_⟩
  rcases hg i with h | h
  · exact absurd h (Equiv.Perm.mem_support.1 hs)
  · rw [hi.2] at h
    cases hc : col (σ i) <;> cases b <;> simp_all

lemma bwd {S : Finset ι} {σ : Equiv.Perm ι} (hg : Good col σ) (hS : σ.support = S) (b : Bool)
    (i : ι) (hi : i ∈ S ∧ col i = b) : σ.symm i ∈ S ∧ col (σ.symm i) = !b := by
  have hs : i ∈ σ.support := (Finset.ext_iff.1 hS i).2 hi.1
  have hs' : σ.symm i ∈ σ.support := by
    have := Equiv.Perm.apply_mem_support (f := σ) (x := σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.1 hs
  refine ⟨(Finset.ext_iff.1 hS _).1 hs', ?_⟩
  rcases hg (σ.symm i) with h | h
  · exact absurd h (Equiv.Perm.mem_support.1 hs')
  · rw [Equiv.apply_symm_apply, hi.2] at h
    cases hc : col (σ.symm i) <;> cases b <;> simp_all

/-- The map glued from two maps between the colour classes of `S`, the identity off `S`. -/
def glue (S : Finset ι) (f : Cls col S true → Cls col S false) (g : Cls col S false → Cls col S true)
    (i : ι) : ι :=
  if h : i ∈ S ∧ col i = true then (f ⟨i, h⟩ : ι)
  else if h' : i ∈ S ∧ col i = false then (g ⟨i, h'⟩ : ι) else i

lemma glue_t {S : Finset ι} (f : Cls col S true → Cls col S false)
    (g : Cls col S false → Cls col S true) (i : ι) (h : i ∈ S ∧ col i = true) :
    glue col S f g i = f ⟨i, h⟩ := by
  unfold glue; rw [dif_pos h]

lemma glue_f {S : Finset ι} (f : Cls col S true → Cls col S false)
    (g : Cls col S false → Cls col S true) (i : ι) (h : i ∈ S ∧ col i = false) :
    glue col S f g i = g ⟨i, h⟩ := by
  have h0 : ¬ (i ∈ S ∧ col i = true) := by simp [h.2]
  unfold glue; rw [dif_neg h0, dif_pos h]

lemma glue_n {S : Finset ι} (f : Cls col S true → Cls col S false)
    (g : Cls col S false → Cls col S true) (i : ι) (h : i ∉ S) :
    glue col S f g i = i := by
  have h0 : ¬ (i ∈ S ∧ col i = true) := fun x => h x.1
  have h1 : ¬ (i ∈ S ∧ col i = false) := fun x => h x.1
  unfold glue; rw [dif_neg h0, dif_neg h1]

lemma glue_glue {S : Finset ι} (f : Cls col S true ≃ Cls col S false)
    (g : Cls col S false ≃ Cls col S true) (i : ι) :
    glue col S g.symm f.symm (glue col S f g i) = i := by
  by_cases hS : i ∈ S
  · cases hc : col i
    · rw [glue_f col _ _ i ⟨hS, hc⟩, glue_t col _ _ _ (g ⟨i, ⟨hS, hc⟩⟩).2]
      simp
    · rw [glue_t col _ _ i ⟨hS, hc⟩, glue_f col _ _ _ (f ⟨i, ⟨hS, hc⟩⟩).2]
      simp
  · rw [glue_n col _ _ i hS, glue_n col _ _ i hS]

/-- The permutation glued from two bijections between the colour classes of `S`. -/
def gluePerm (S : Finset ι) (f : Cls col S true ≃ Cls col S false)
    (g : Cls col S false ≃ Cls col S true) : Equiv.Perm ι where
  toFun := glue col S f g
  invFun := glue col S g.symm f.symm
  left_inv := glue_glue col f g
  right_inv := by
    intro i
    have := glue_glue col g.symm f.symm i
    simpa using this

lemma gluePerm_good (S : Finset ι) (f : Cls col S true ≃ Cls col S false)
    (g : Cls col S false ≃ Cls col S true) : Good col (gluePerm col S f g) := by
  intro i
  show glue col S f g i = i ∨ col (glue col S f g i) ≠ col i
  by_cases hS : i ∈ S
  · right
    cases hc : col i
    · rw [glue_f col _ _ i ⟨hS, hc⟩, (g ⟨i, ⟨hS, hc⟩⟩).2.2]; simp
    · rw [glue_t col _ _ i ⟨hS, hc⟩, (f ⟨i, ⟨hS, hc⟩⟩).2.2]; simp
  · left; exact glue_n col _ _ i hS

lemma gluePerm_support (S : Finset ι) (f : Cls col S true ≃ Cls col S false)
    (g : Cls col S false ≃ Cls col S true) : (gluePerm col S f g).support = S := by
  ext i
  rw [Equiv.Perm.mem_support]
  show glue col S f g i ≠ i ↔ i ∈ S
  by_cases hS : i ∈ S
  · refine ⟨fun _ => hS, fun _ => ?_⟩
    cases hc : col i
    · rw [glue_f col _ _ i ⟨hS, hc⟩]
      intro e
      have := (g ⟨i, ⟨hS, hc⟩⟩).2.2
      rw [e, hc] at this
      exact absurd this (by simp)
    · rw [glue_t col _ _ i ⟨hS, hc⟩]
      intro e
      have := (f ⟨i, ⟨hS, hc⟩⟩).2.2
      rw [e, hc] at this
      exact absurd this (by simp)
  · rw [glue_n col _ _ i hS]
    simp [hS]

/-- The good permutations with support `S` correspond to pairs of bijections between the two
colour classes of `S`. -/
def pairEquiv (S : Finset ι) :
    {σ : Equiv.Perm ι // Good col σ ∧ σ.support = S} ≃
      (Cls col S true ≃ Cls col S false) × (Cls col S false ≃ Cls col S true) where
  toFun σ :=
    (⟨fun a => ⟨σ.1 a, fwd col σ.2.1 σ.2.2 true a a.2⟩,
      fun b => ⟨σ.1.symm b, bwd col σ.2.1 σ.2.2 false b b.2⟩,
      fun a => by simp, fun b => by simp⟩,
     ⟨fun b => ⟨σ.1 b, fwd col σ.2.1 σ.2.2 false b b.2⟩,
      fun a => ⟨σ.1.symm a, bwd col σ.2.1 σ.2.2 true a a.2⟩,
      fun a => by simp, fun b => by simp⟩)
  invFun fg := ⟨gluePerm col S fg.1 fg.2, gluePerm_good col S fg.1 fg.2,
    gluePerm_support col S fg.1 fg.2⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    show glue col S _ _ i = σ.1 i
    by_cases hS : i ∈ S
    · cases hc : col i
      · rw [glue_f col _ _ i ⟨hS, hc⟩]; rfl
      · rw [glue_t col _ _ i ⟨hS, hc⟩]; rfl
    · rw [glue_n col _ _ i hS]
      have : i ∉ σ.1.support := fun h => hS ((Finset.ext_iff.1 σ.2.2 i).1 h)
      exact (Equiv.Perm.notMem_support.1 this).symm
  right_inv fg := by
    apply Prod.ext
    · ext a
      show glue col S _ _ a.1 = _
      rw [glue_t col _ _ a.1 a.2]
    · ext b
      show glue col S _ _ b.1 = _
      rw [glue_f col _ _ b.1 b.2]

/-- The number of good permutations with given numbers of moved points of each colour. -/
def Npq (p q : ℕ) : ℕ := if p = q then p.factorial * p.factorial else 0

lemma card_cls (S : Finset ι) (b : Bool) :
    Fintype.card (Cls col S b) = (S.filter (fun i => col i = b)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp

lemma card_support (S : Finset ι) :
    Fintype.card {σ : Equiv.Perm ι // Good col σ ∧ σ.support = S}
      = Npq (S.filter (fun i => col i = true)).card (S.filter (fun i => col i = false)).card := by
  rw [Fintype.card_congr (pairEquiv col S), Fintype.card_prod, ← card_cls, ← card_cls]
  unfold Npq
  split_ifs with h
  · obtain ⟨e⟩ := Fintype.card_eq.1 h
    rw [Fintype.card_equiv e, Fintype.card_equiv e.symm, ← h]
  · have h1 : IsEmpty (Cls col S true ≃ Cls col S false) := ⟨fun e => h (Fintype.card_congr e)⟩
    rw [Fintype.card_eq_zero_iff.2 h1, zero_mul]

lemma card_good_eq_sum :
    (univ.filter (fun σ : Equiv.Perm ι => Good col σ)).card
      = ∑ S : Finset ι,
          Npq (S.filter (fun i => col i = true)).card (S.filter (fun i => col i = false)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm ι => σ.support)
    (t := (univ : Finset (Finset ι))) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← card_support, Fintype.card_subtype, Finset.filter_filter]

lemma sum_split (h : ℕ → ℕ → ℕ) :
    ∑ S : Finset ι, h (S.filter (fun i => col i = true)).card (S.filter (fun i => col i = false)).card
      = ∑ A ∈ (univ.filter (fun i => col i = true)).powerset,
          ∑ B ∈ (univ.filter (fun i => col i = false)).powerset, h A.card B.card := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun S _ => (S.filter (fun i => col i = true), S.filter (fun i => col i = false)))
    (fun AB _ => AB.1 ∪ AB.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨Finset.filter_subset_filter _ (subset_univ _), Finset.filter_subset_filter _ (subset_univ _)⟩
  · intro AB _; exact mem_univ _
  · intro S _
    ext i
    simp only [mem_union, mem_filter]
    cases col i <;> simp
  · intro AB hAB
    rw [mem_product, mem_powerset, mem_powerset] at hAB
    have hA : ∀ i ∈ AB.1, col i = true := fun i hi => (mem_filter.1 (hAB.1 hi)).2
    have hB : ∀ i ∈ AB.2, col i = false := fun i hi => (mem_filter.1 (hAB.2 hi)).2
    apply Prod.ext
    · ext i
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · rw [hB i h1] at h2; exact absurd h2 (by simp)
      · intro h1; exact ⟨Or.inl h1, hA i h1⟩
    · ext i
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · rw [hA i h1] at h2; exact absurd h2 (by simp)
        · exact h1
      · intro h1; exact ⟨Or.inr h1, hB i h1⟩
  · intro S _; rfl

/-- The count in closed form. -/
def Rd (o e : ℕ) : ℕ := ∑ a ∈ range (o + 1), o.descFactorial a * e.descFactorial a

omit [Fintype ι] [DecidableEq ι] in
lemma aux (o e : ℕ) :
    ∑ a ∈ range (o + 1), o.choose a • ∑ b ∈ range (e + 1), e.choose b • Npq a b = Rd o e := by
  unfold Rd
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Npq, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, mem_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  split_ifs with h
  · ring
  · have hz : e.choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]; ring

lemma card_good :
    (univ.filter (fun σ : Equiv.Perm ι => Good col σ)).card
      = Rd (univ.filter (fun i => col i = true)).card (univ.filter (fun i => col i = false)).card := by
  rw [card_good_eq_sum, sum_split col Npq, Finset.sum_powerset_apply_card
    (f := fun a => ∑ B ∈ (univ.filter (fun i => col i = false)).powerset, Npq a B.card), ← aux]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_powerset_apply_card (f := fun b => Npq a b)]

end count

lemma Rd_balanced (m : ℕ) : Rd m m = balanced m := by
  unfold Rd balanced
  exact Finset.sum_congr rfl fun a _ => by ring

lemma Rd_adjacent (m : ℕ) : Rd (m + 1) m = adjacent m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [adjacent, ← ih]
    unfold Rd
    rw [Finset.sum_range_succ']
    simp only [Nat.descFactorial_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    ring

lemma range_even (N : ℕ) :
    ∑ i ∈ range N, (if decide (i % 2 = 0) = true then 1 else 0) = (N + 1) / 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hN : N % 2 = 0 <;> simp [hN] <;> omega

lemma range_odd (N : ℕ) :
    ∑ i ∈ range N, (if decide (i % 2 = 0) = false then 1 else 0) = N / 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hN : N % 2 = 0 <;> simp [hN] <;> omega

lemma count_even (N : ℕ) :
    (univ.filter (fun i : Fin N => decide (i.val % 2 = 0) = true)).card = (N + 1) / 2 := by
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if decide (i % 2 = 0) = true then 1 else 0) N]
  exact range_even N

lemma count_odd (N : ℕ) :
    (univ.filter (fun i : Fin N => decide (i.val % 2 = 0) = false)).card = N / 2 := by
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if decide (i % 2 = 0) = false then 1 else 0) N]
  exact range_odd N

lemma permanent_eq (N : ℕ) :
    (checker N).permanent = Rd ((N + 1) / 2) (N / 2) := by
  rw [← count_even N, ← count_odd N, ← card_good (fun i : Fin N => decide (i.val % 2 = 0))]
  unfold Matrix.permanent checker
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_boole]
  have hiff : (∀ i ∈ (univ : Finset (Fin N)), σ i = i ∨ ((σ i).val + i.val) % 2 = 1)
      ↔ Good (fun i : Fin N => decide (i.val % 2 = 0)) σ := by
    unfold Good
    constructor
    · intro h i
      rcases h i (mem_univ _) with h1 | h1
      · exact Or.inl h1
      · right
        simp only [ne_eq, decide_eq_decide]
        omega
    · intro h i _
      rcases h i with h1 | h1
      · exact Or.inl h1
      · right
        simp only [ne_eq, decide_eq_decide] at h1
        omega
  by_cases hg : Good (fun i : Fin N => decide (i.val % 2 = 0)) σ
  · rw [if_pos (hiff.2 hg), if_pos hg]
  · rw [if_neg (fun h => hg (hiff.1 h)), if_neg hg]

theorem main : ∀ n, a n = (checker (n + 1)).permanent := by
  intro n
  rw [permanent_eq]
  unfold a
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * m / 2 = m by omega, Rd_adjacent]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      Rd_balanced]

end OMA.P_oeis_a375231_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a375231_c2.main := OMA.P_oeis_a375231_c2.main
