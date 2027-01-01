import OMAStatements.S_arxiv_2608_14910_c2
import Mathlib

open OMA.S_arxiv_2608_14910_c2

namespace StabStrip

lemma low_range (S : Finset ℕ) (h : ∀ j, j + 1 ∈ S → j ∈ S) : S = Finset.range S.card := by
  have h' : ∀ j k, j + k ∈ S → j ∈ S := fun j k => by
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk => ih (h _ hk)
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by simp)
  have : Finset.range (x + 1) ⊆ S := fun y hy => by
    have hy := Finset.mem_range.1 hy
    exact h' y (x - y) (by rwa [Nat.add_sub_cancel' (by omega)])
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact Finset.mem_range.2 this

lemma tr {μ : YoungDiagram} {i j : ℕ} : (i, j) ∈ μ.transpose ↔ (j, i) ∈ μ := YoungDiagram.mem_transpose

lemma lt_rank {μ : YoungDiagram} {j : ℕ} : j < rank μ ↔ (j, j) ∈ μ := by
  have h : ∀ j, j ∈ (μ.cells.filter (fun c => c.1 = c.2)).image Prod.fst ↔ (j, j) ∈ μ := fun j => by
    simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩
      simp only at h2 h3
      subst h2; subst h3; exact h1
    · exact fun h => ⟨(j, j), ⟨h, rfl⟩, rfl⟩
  have hc : ((μ.cells.filter (fun c => c.1 = c.2)).image Prod.fst).card = rank μ := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h3
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2 h3
    ext
    · exact h3
    · exact h1.2.symm.trans (h3.trans h2.2)
  have := low_range _ (fun j hj => (h j).2 (μ.up_left_mem (Nat.le_succ j) (Nat.le_succ j) ((h _).1 hj)))
  rw [hc] at this
  rw [← h, this, Finset.mem_range]

lemma mem_stab {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ stab μ ↔ (i, j) ∈ μ ∨ ∃ p, i = p + 1 ∧ (p, j) ∈ μ ∧ (j, j) ∈ μ := by
  rw [← YoungDiagram.mem_cells]
  simp only [stab, Finset.mem_union, Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells, lt_rank]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    exact ⟨a, rfl, h1, h2⟩
  · rintro ⟨p, rfl, h1, h2⟩
    exact ⟨(p, j), ⟨h1, h2⟩, rfl⟩

/-- The two bound partitions of `α` and `γ` agree. -/
structure Tight (α γ : YoungDiagram) : Prop where
  a : ∀ i j, (i + 1, j) ∈ α → (i, j) ∈ γ
  b : ∀ i j, (i, j + 1) ∈ γ → (i, j) ∈ α
  c : ∀ i j, (i, j) ∈ α → (i, j) ∈ γ → (i + 1, j) ∈ α ∨ (i, j + 1) ∈ γ

lemma Tight.symm {α γ : YoungDiagram} (h : Tight α γ) : Tight γ.transpose α.transpose :=
  ⟨fun i j => by simpa only [tr] using h.b j i, fun i j => by simpa only [tr] using h.a j i,
    fun i j h1 h2 => by simpa only [tr] using (h.c j i (tr.1 h2) (tr.1 h1)).symm⟩

/-- Column `j` contains a box of `α` outside `γ`. -/
def InJ (α γ : YoungDiagram) (j : ℕ) : Prop := ∃ i, (i, j) ∈ α ∧ (i, j) ∉ γ

lemma Tight.down {α γ : YoungDiagram} (h : Tight α γ) {j : ℕ} (hj : InJ α γ (j + 1)) : InJ α γ j := by
  obtain ⟨i, h1, h2⟩ := hj
  by_contra hn
  have hn' : ∀ i, (i, j) ∈ α → (i, j) ∈ γ := fun i h3 => by
    by_contra h4; exact hn ⟨i, h3, h4⟩
  have key : ∀ n, (i + n, j) ∈ α := fun n => by
    induction n with
    | zero => exact α.up_left_mem le_rfl (Nat.le_succ j) h1
    | succ n ih =>
      rcases h.c _ _ ih (hn' _ ih) with h5 | h5
      · exact h5
      · exact absurd (γ.up_left_mem (Nat.le_add_right i n) le_rfl h5) h2
  obtain ⟨m, hm⟩ := α.exists_notMem_col j
  exact hm (α.up_left_mem (Nat.le_add_left m i) le_rfl (key m))

lemma Tight.down' {α γ : YoungDiagram} (h : Tight α γ) {j k : ℕ} (hjk : j ≤ k) (hj : InJ α γ k) :
    InJ α γ j := by
  induction hjk with
  | refl => exact hj
  | step _ ih => exact ih (h.down hj)

lemma Tight.count {α γ : YoungDiagram} (h : Tight α γ) :
    ∃ n, (∀ j, InJ α γ j ↔ j < n) ∧ n + (α.cells ∩ γ.cells).card = α.card := by
  set S := (α.cells \ γ.cells).image Prod.snd with hS
  have hm : ∀ j, j ∈ S ↔ InJ α γ j := fun j => by
    simp only [hS, Finset.mem_image, Finset.mem_sdiff, YoungDiagram.mem_cells, InJ]
    constructor
    · rintro ⟨⟨a, b⟩, h1, rfl⟩; exact ⟨a, h1⟩
    · rintro ⟨i, h1⟩; exact ⟨(i, j), h1, rfl⟩
  have hr := low_range S fun j hj => (hm j).2 (h.down ((hm _).1 hj))
  have hc : S.card = (α.cells \ γ.cells).card := by
    refine Finset.card_image_of_injOn ?_
    have aux : ∀ a c b, (c, b) ∈ α → (a, b) ∉ γ → ¬ a < c := fun a c b h1 h2 hlt => by
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact h2 (γ.up_left_mem (by omega) le_rfl (h.a _ _ h1))
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h3
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, YoungDiagram.mem_cells] at h1 h2 h3
    subst h3
    have h4 := aux a c b h2.1 h1.2
    have h5 := aux c a b h1.1 h2.2
    rw [show a = c by omega]
  refine ⟨S.card, fun j => ?_, ?_⟩
  · rw [← hm]; conv_lhs => rw [hr]
    exact Finset.mem_range
  · rw [hc]; exact Finset.card_sdiff_add_card_inter _ _

lemma Tight.cover {α γ : YoungDiagram} (h : Tight α γ) {i j : ℕ} (h1 : (i, j) ∈ α) (h2 : (i, j) ∈ γ) :
    InJ α γ j ∨ InJ γ.transpose α.transpose i := by
  by_contra hn
  rw [not_or] at hn
  have key : ∀ n, ∃ p q, i ≤ p ∧ j ≤ q ∧ p + q = i + j + n ∧ (p, q) ∈ α ∧ (p, q) ∈ γ := fun n => by
    induction n with
    | zero => exact ⟨i, j, le_rfl, le_rfl, rfl, h1, h2⟩
    | succ n ih =>
      obtain ⟨p, q, hp, hq, hs, h3, h4⟩ := ih
      rcases h.c _ _ h3 h4 with h5 | h5
      · refine ⟨p + 1, q, by omega, hq, by omega, h5, ?_⟩
        by_contra h6; exact hn.1 (h.down' hq ⟨_, h5, h6⟩)
      · refine ⟨p, q + 1, hp, by omega, by omega, ?_, h5⟩
        by_contra h6; exact hn.2 (h.symm.down' hp ⟨_, tr.2 h5, fun h7 => h6 (tr.1 h7)⟩)
  obtain ⟨p, q, -, -, hs, h3, -⟩ := key (α.colLen 0 + α.rowLen 0)
  have h4 := YoungDiagram.mem_iff_lt_colLen.1 (α.up_left_mem le_rfl (Nat.zero_le q) h3)
  have h5 := YoungDiagram.mem_iff_lt_rowLen.1 (α.up_left_mem (Nat.zero_le p) le_rfl h3)
  omega

/-- Proposition 4.8 of the paper, one half. -/
lemma Tight.stab_eq {α γ : YoungDiagram} (h : Tight α γ) (hc : α.card = γ.card) : α = stab (α ⊓ γ) := by
  obtain ⟨n, hn, hn'⟩ := h.count
  obtain ⟨m, hm, hm'⟩ := h.symm.count
  have hcap : (γ.transpose.cells ∩ α.transpose.cells).card = (α.cells ∩ γ.cells).card := by
    refine Finset.card_bij (fun c _ => c.swap) (fun c hc => ?_) (fun _ _ _ _ he => Prod.swap_injective he)
      (fun c hc => ⟨c.swap, ?_, by simp⟩) <;>
    simp only [Finset.mem_inter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] at hc ⊢ <;>
    exact hc.symm
  have htc : γ.transpose.card = γ.card := by
    refine Finset.card_bij (fun c _ => c.swap) (fun c hc => ?_) (fun _ _ _ _ he => Prod.swap_injective he)
      (fun c hc => ⟨c.swap, ?_, by simp⟩) <;>
    simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] using hc
  have hnm : m = n := by omega
  subst hnm
  have hdiag : ∀ j, InJ α γ j ↔ (j, j) ∈ α ⊓ γ := fun j => by
    rw [YoungDiagram.mem_inf]
    constructor
    · intro hj
      have hj' : InJ γ.transpose α.transpose j := (hm j).2 ((hn j).1 hj)
      obtain ⟨i, h1, h2⟩ := hj
      obtain ⟨l, h3, h4⟩ := hj'
      rw [tr] at h3 h4
      have hi : j ≤ i := by
        by_contra hlt
        obtain ⟨q, h5, h6⟩ := (hm i).2 (lt_trans (not_le.1 hlt) ((hn j).1 ⟨i, h1, h2⟩))
        rw [tr] at h5 h6
        have hq : q < j := by
          by_contra hq; exact h2 (γ.up_left_mem le_rfl (not_lt.1 hq) h5)
        exact h6 (α.up_left_mem le_rfl hq.le h1)
      have hl : j ≤ l := by
        by_contra hlt
        exact h4 (α.up_left_mem hi (not_le.1 hlt).le h1)
      exact ⟨α.up_left_mem hi le_rfl h1, γ.up_left_mem le_rfl hl h3⟩
    · rintro ⟨h1, h2⟩
      rcases h.cover h1 h2 with h3 | h3
      · exact h3
      · exact (hn j).2 ((hm j).1 h3)
  refine SetLike.ext ?_
  rintro ⟨i, j⟩
  rw [mem_stab]
  constructor
  · intro h1
    by_cases h2 : (i, j) ∈ γ
    · exact Or.inl (YoungDiagram.mem_inf.2 ⟨h1, h2⟩)
    · have hd := (hdiag j).1 ⟨i, h1, h2⟩
      rcases i with _ | i
      · exact absurd (γ.up_left_mem (Nat.zero_le j) le_rfl (YoungDiagram.mem_inf.1 hd).2) h2
      · exact Or.inr ⟨i, rfl, YoungDiagram.mem_inf.2 ⟨α.up_left_mem (Nat.le_succ i) le_rfl h1, h.a _ _ h1⟩, hd⟩
  · rintro (h1 | ⟨p, rfl, h1, h2⟩)
    · exact (YoungDiagram.mem_inf.1 h1).1
    · obtain ⟨q, h3, h4⟩ := (hdiag j).2 h2
      refine α.up_left_mem ?_ le_rfl h3
      by_contra hlt
      exact h4 (γ.up_left_mem (by omega) le_rfl (YoungDiagram.mem_inf.1 h1).2)

lemma hstrip_iff {α ν : YoungDiagram} :
    HStrip α ν ↔ ν ≤ α ∧ ∀ i j, (i + 1, j) ∈ α → (i, j) ∈ ν := by
  refine and_congr_right fun _ => ⟨fun h i j h1 => ?_, fun h i i' j h1 h2 h3 h4 => ?_⟩
  · by_contra h2
    have := h i (i + 1) j (α.up_left_mem (Nat.le_succ i) le_rfl h1) h2 h1
      (fun h3 => h2 (ν.up_left_mem (Nat.le_succ i) le_rfl h3))
    omega
  · have aux : ∀ a c, (c, j) ∈ α → (a, j) ∉ ν → ¬ a < c := fun a c h1 h2 hlt => by
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact h2 (ν.up_left_mem (by omega) le_rfl (h _ _ h1))
    have := aux i i' h3 h2
    have := aux i' i h1 h4
    omega

lemma mem_X {α β ν : YoungDiagram} : ν ∈ X α β ↔
    (∀ i j, (i, j) ∈ ν → (i, j) ∈ α ∧ (i, j) ∈ β.transpose) ∧
    (∀ i j, (i + 1, j) ∈ α → (i, j) ∈ ν) ∧ (∀ i j, (i, j + 1) ∈ β.transpose → (i, j) ∈ ν) := by
  simp only [X, Set.mem_setOf_eq, hstrip_iff, tr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun i j h => ⟨h1 h, h3 (tr.2 h)⟩, h2, fun i j h => h4 _ _ h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun ⟨i, j⟩ h => (h1 i j h).1, h2⟩, fun ⟨i, j⟩ h => (h1 j i (tr.1 h)).2, fun i j h => h3 _ _ h⟩

lemma X_finite (α β : YoungDiagram) : (X α β).Finite := by
  refine Set.Finite.of_finite_image (f := YoungDiagram.cells)
    ((Finset.finite_toSet α.cells.powerset).subset ?_) (fun _ _ _ _ h => YoungDiagram.ext h)
  rintro _ ⟨ν, hν, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (YoungDiagram.cells_subset_iff.2 hν.1.1))

/-- Proposition 4.5 of the paper and its consequence for the index set. -/
lemma X_stab (μ : YoungDiagram) : X (stab μ) (stab μ.transpose) = {μ} := by
  have hb : ∀ i j, (i, j) ∈ (stab μ.transpose).transpose ↔
      (i, j) ∈ μ ∨ ∃ p, j = p + 1 ∧ (i, p) ∈ μ ∧ (i, i) ∈ μ := fun i j => by
    rw [tr, mem_stab]; simp only [tr]
  have hcov : ∀ i j, (i, j) ∈ μ → (i, i) ∈ μ ∨ (j, j) ∈ μ := fun i j h => by
    rcases le_total i j with hij | hij
    · exact Or.inl (μ.up_left_mem le_rfl hij h)
    · exact Or.inr (μ.up_left_mem hij le_rfl h)
  ext ν
  rw [mem_X, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine SetLike.ext ?_
    rintro ⟨i, j⟩
    constructor
    · intro h
      obtain ⟨h4, h5⟩ := h1 i j h
      rw [mem_stab] at h4
      rw [hb] at h5
      rcases h4 with h4 | ⟨p, rfl, h4, h6⟩
      · exact h4
      · rcases h5 with h5 | ⟨q, rfl, h5, h7⟩
        · exact h5
        · rcases le_total (p + 1) (q + 1) with hl | hl
          · exact μ.up_left_mem hl le_rfl h6
          · exact μ.up_left_mem le_rfl hl h7
    · intro h
      rcases hcov i j h with h4 | h4
      · exact h3 _ _ ((hb _ _).2 (Or.inr ⟨j, rfl, h, h4⟩))
      · exact h2 _ _ (mem_stab.2 (Or.inr ⟨i, rfl, h, h4⟩))
  · rintro rfl
    refine ⟨fun i j h => ⟨mem_stab.2 (Or.inl h), (hb _ _).2 (Or.inl h)⟩, fun i j h => ?_, fun i j h => ?_⟩
    · rcases mem_stab.1 h with h | ⟨p, hp, h, -⟩
      · exact ν.up_left_mem (Nat.le_succ i) le_rfl h
      · rwa [Nat.succ_injective hp]
    · rcases (hb _ _).1 h with h | ⟨p, hp, h, -⟩
      · exact ν.up_left_mem le_rfl (Nat.le_succ j) h
      · rwa [Nat.succ_injective hp]

/-- Add or remove the box `c`, when the result is a Young diagram. -/
noncomputable def toggle (c : ℕ × ℕ) (ν : YoungDiagram) : YoungDiagram := by
  classical
  exact if h : IsLowerSet ((if c ∈ ν.cells then ν.cells.erase c else insert c ν.cells : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) then ⟨_, h⟩ else ν

lemma toggle_X {α β : YoungDiagram} {i j : ℕ} (ha : (i, j) ∈ α) (hb : (i, j) ∈ β.transpose)
    (ha' : (i + 1, j) ∉ α) (hb' : (i, j + 1) ∉ β.transpose) {ν : YoungDiagram} (hν : ν ∈ X α β) :
    toggle (i, j) ν ∈ X α β ∧ (toggle (i, j) ν).cells =
      if (i, j) ∈ ν.cells then ν.cells.erase (i, j) else insert (i, j) ν.cells := by
  obtain ⟨h1, h2, h3⟩ := mem_X.1 hν
  have hlow : IsLowerSet ((if (i, j) ∈ ν.cells then ν.cells.erase (i, j) else insert (i, j) ν.cells :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ ⟨p, q⟩ ⟨hp, hq⟩ h
    simp only at hp hq
    split_ifs at h ⊢ with hc
    · simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, YoungDiagram.mem_cells,
        Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
      refine ⟨ν.up_left_mem hp hq h.1, ?_⟩
      rintro ⟨rfl, rfl⟩
      obtain ⟨h4, h5⟩ := h1 _ _ h.1
      rcases hp.eq_or_lt with h6 | h6
      · rcases hq.eq_or_lt with h7 | h7
        · exact h.2 ⟨h6.symm, h7.symm⟩
        · exact hb' (β.transpose.up_left_mem hp h7 h5)
      · exact ha' (α.up_left_mem h6 hq h4)
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, YoungDiagram.mem_cells,
        Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · rcases hp.eq_or_lt with h6 | h6
        · rcases hq.eq_or_lt with h7 | h7
          · exact Or.inl ⟨h6, h7⟩
          · exact Or.inr (h3 _ _ (β.transpose.up_left_mem hp h7 hb))
        · exact Or.inr (h2 _ _ (α.up_left_mem h6 hq ha))
      · exact Or.inr (ν.up_left_mem hp hq h)
  have hcells : (toggle (i, j) ν).cells =
      if (i, j) ∈ ν.cells then ν.cells.erase (i, j) else insert (i, j) ν.cells := by
    unfold toggle
    split_ifs with h4 h5 h5 <;> first | rfl | simp_all
  have hm : ∀ p q, (p, q) ∈ toggle (i, j) ν ↔
      (((p, q) ∈ ν ∧ ¬ (p = i ∧ q = j)) ∨ ((i, j) ∉ ν ∧ p = i ∧ q = j)) := fun p q => by
    rw [← YoungDiagram.mem_cells, hcells]
    split_ifs with h4
    · rw [YoungDiagram.mem_cells] at h4
      simp [h4, and_comm]
    · rw [YoungDiagram.mem_cells] at h4
      simp only [Finset.mem_insert, Prod.mk.injEq, YoungDiagram.mem_cells, h4, not_false_eq_true, true_and]
      tauto
  refine ⟨mem_X.2 ⟨fun p q h => ?_, fun p q h => (hm p q).2 (Or.inl ⟨h2 _ _ h, ?_⟩),
    fun p q h => (hm p q).2 (Or.inl ⟨h3 _ _ h, ?_⟩)⟩, hcells⟩
  · rcases (hm p q).1 h with h | ⟨-, rfl, rfl⟩
    · exact h1 _ _ h.1
    · exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; exact ha' h
  · rintro ⟨rfl, rfl⟩; exact hb' h

end StabStrip

open StabStrip in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14910_c2.main := by
  intro α β hc
  refine ⟨X_finite α β, ?_, fun hno => ?_⟩
  · rintro μ rfl rfl
    rw [X_stab]
    exact ⟨rfl, finsum_mem_singleton⟩
  have hinv : ∃ σ : YoungDiagram → YoungDiagram, ∀ ν ∈ X α β, σ ν ∈ X α β ∧ σ (σ ν) = ν ∧
        ((σ ν).card = ν.card + 1 ∨ ν.card = (σ ν).card + 1) := by
    by_cases hbox : ∃ i j, (i, j) ∈ α ∧ (i, j) ∈ β.transpose ∧ (i + 1, j) ∉ α ∧ (i, j + 1) ∉ β.transpose
    · obtain ⟨i, j, h1, h2, h3, h4⟩ := hbox
      refine ⟨toggle (i, j), fun ν hν => ?_⟩
      obtain ⟨h5, h6⟩ := toggle_X h1 h2 h3 h4 hν
      obtain ⟨-, h7⟩ := toggle_X h1 h2 h3 h4 h5
      refine ⟨h5, YoungDiagram.ext ?_, ?_⟩
      · rw [h7, h6]
        by_cases h : (i, j) ∈ ν.cells
        · simp only [h, if_true, Finset.notMem_erase, if_false, Finset.insert_erase h]
        · simp only [h, if_false, Finset.mem_insert_self, if_true, Finset.erase_insert h]
      · unfold YoungDiagram.card
        rw [h6]
        by_cases h : (i, j) ∈ ν.cells
        · right; rw [if_pos h, Finset.card_erase_add_one h]
        · left; rw [if_neg h, Finset.card_insert_of_notMem h]
    · refine ⟨id, fun ν hν => absurd ?_ hno⟩
      obtain ⟨h1, h2, h3⟩ := mem_X.1 hν
      have ht : Tight α β.transpose := by
        refine ⟨fun i j h => (h1 _ _ (h2 _ _ h)).2, fun i j h => (h1 _ _ (h3 _ _ h)).1, fun i j h4 h5 => ?_⟩
        by_contra h6
        rw [not_or] at h6
        exact hbox ⟨i, j, h4, h5, h6⟩
      have hct : β.transpose.card = β.card := by
        refine Finset.card_bij (fun c _ => c.swap) (fun c hc => ?_) (fun _ _ _ _ he => Prod.swap_injective he)
          (fun c hc => ⟨c.swap, ?_, by simp⟩) <;>
        simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] using hc
      have hct' : α.transpose.card = α.card := by
        refine Finset.card_bij (fun c _ => c.swap) (fun c hc => ?_) (fun _ _ _ _ he => Prod.swap_injective he)
          (fun c hc => ⟨c.swap, ?_, by simp⟩) <;>
        simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] using hc
      refine ⟨α ⊓ β.transpose, ht.stab_eq (hc.trans hct.symm), ?_⟩
      have h7 := ht.symm.stab_eq (by rw [YoungDiagram.transpose_transpose, hct', hc])
      rw [YoungDiagram.transpose_transpose] at h7
      have h8 : (α ⊓ β.transpose).transpose = β ⊓ α.transpose := by
        refine SetLike.ext ?_
        rintro ⟨i, j⟩
        simp only [tr, YoungDiagram.mem_inf]
        exact and_comm
      rw [h8]; exact h7
  refine ⟨hinv, ?_⟩
  obtain ⟨σ, hσ⟩ := hinv
  rw [finsum_mem_eq_finite_toFinset_sum _ (X_finite α β)]
  refine Finset.sum_involution (fun ν _ => σ ν) (fun ν hν => ?_) (fun ν hν _ he => ?_) (fun ν hν => ?_)
    (fun ν hν => ?_)
  · rcases (hσ ν ((X_finite α β).mem_toFinset.1 hν)).2.2 with h | h <;> rw [h, pow_succ] <;> ring
  · have := (hσ ν ((X_finite α β).mem_toFinset.1 hν)).2.2
    rw [he] at this
    omega
  · exact (X_finite α β).mem_toFinset.2 (hσ ν ((X_finite α β).mem_toFinset.1 hν)).1
  · exact (hσ ν ((X_finite α β).mem_toFinset.1 hν)).2.1
