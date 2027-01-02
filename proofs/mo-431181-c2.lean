import OMAStatements.S_mo_431181_c2
import Mathlib

namespace W5

open OMA.S_mo_431181_c2

variable {k : Type} [Field k]

lemma vec_ext (v w : Jet4 k) (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) :
    v = w := by
  funext i; fin_cases i <;> assumption

lemma mem_A2 (b e : k) (v : Jet4 k) :
    v ∈ cell (Sum.inl (b, e)) ↔ v 1 = b * v 0 ∧ v 3 = e * v 0 + b * v 2 := by
  simp only [cell, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    simp; constructor <;> ring
  · rintro ⟨h1, h3⟩
    refine ⟨v 0, v 2, ?_⟩
    apply vec_ext <;> simp [h1, h3] <;> ring

lemma mem_A1 (c : k) (v : Jet4 k) :
    v ∈ cell (Sum.inr (Sum.inl c)) ↔ v 0 = 0 ∧ v 2 = c * v 1 := by
  simp only [cell, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    simp; ring
  · rintro ⟨h0, h2⟩
    refine ⟨v 1, v 3, ?_⟩
    apply vec_ext <;> simp [h0, h2] <;> ring

lemma mem_A0 (u : Unit) (v : Jet4 k) :
    v ∈ cell (Sum.inr (Sum.inr u)) ↔ v 0 = 0 ∧ v 1 = 0 := by
  simp only [cell, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨v 2, v 3, ?_⟩
    apply vec_ext <;> simp [h0, h1]


lemma finrank_pair (x y : Jet4 k) (h : ∀ s t : k, s • x + t • y = 0 → s = 0 ∧ t = 0) :
    Module.finrank k (Submodule.span k {x, y}) = 2 := by
  have hli : LinearIndependent k ![x, y] := LinearIndependent.pair_iff.mpr h
  have := finrank_span_eq_card hli
  have hr : Set.range ![x, y] = {x, y} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h) <;> simp [h]
  rw [hr] at this
  simpa using this

lemma finrank_cell (p : (k × k) ⊕ k ⊕ Unit) : Module.finrank k (cell p) = 2 := by
  rcases p with ⟨b, e⟩ | c | u
  · apply finrank_pair
    intro s t hst
    have h0 := congrFun hst 0
    have h2 := congrFun hst 2
    simp at h0 h2
    exact ⟨h0, by simpa [h0] using h2⟩
  · apply finrank_pair
    intro s t hst
    have h1 := congrFun hst 1
    have h3 := congrFun hst 3
    simp at h1 h3
    exact ⟨h1, by simpa [h1] using h3⟩
  · apply finrank_pair
    intro s t hst
    have h2 := congrFun hst 2
    have h3 := congrFun hst 3
    simp at h2 h3
    exact ⟨h2, h3⟩

lemma tmul_apply (f v : Jet4 k) (hf : InO f) :
    tmul f v = ![f 0 * v 0, f 0 * v 1, f 0 * v 2 + f 2 * v 0, f 0 * v 3 + f 2 * v 1] := by
  obtain ⟨h1, h3⟩ := hf
  apply vec_ext <;> simp [tmul, h1, h3]

lemma cell_isO (p : (k × k) ⊕ k ⊕ Unit) : IsOSubmodule (cell p) := by
  intro f hf v hv
  rw [tmul_apply f v hf]
  rcases p with ⟨b, e⟩ | c | u
  · rw [mem_A2] at hv ⊢
    obtain ⟨h1, h3⟩ := hv
    simp only [Matrix.cons_val]
    constructor
    · rw [h1]; ring
    · rw [h1, h3]; ring
  · rw [mem_A1] at hv ⊢
    obtain ⟨h0, h2⟩ := hv
    simp only [Matrix.cons_val]
    constructor
    · rw [h0]; ring
    · rw [h0, h2]; ring
  · rw [mem_A0] at hv ⊢
    obtain ⟨h0, h1⟩ := hv
    simp [h0, h1]

lemma shift_mem (U : Submodule k (Jet4 k)) (hU : IsOSubmodule U) (v : Jet4 k) (hv : v ∈ U) :
    (![0, 0, v 0, v 1] : Jet4 k) ∈ U := by
  have h := hU ![0, 0, 1, 0] ⟨rfl, rfl⟩ v hv
  rw [tmul_apply _ _ ⟨rfl, rfl⟩] at h
  convert h using 1
  apply vec_ext <;> simp

lemma classify (U : Submodule k (Jet4 k)) (hU : IsOSubmodule U) (h2 : Module.finrank k U = 2) :
    ∃ p, cell p = U := by
  by_cases hA : ∃ v ∈ U, v 0 ≠ 0
  · obtain ⟨v, hv, h0⟩ := hA
    have hN := shift_mem U hU v hv
    refine ⟨Sum.inl (v 1 / v 0, v 3 / v 0 - v 2 * v 1 / v 0 ^ 2), ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_cell, h2])
    rw [cell, Submodule.span_le]
    have g2 : (![0, 0, 1, v 1 / v 0] : Jet4 k) = (v 0)⁻¹ • ![0, 0, v 0, v 1] := by
      apply vec_ext <;> simp <;> field_simp
    have g2U : (![0, 0, 1, v 1 / v 0] : Jet4 k) ∈ U := by
      rw [g2]; exact U.smul_mem _ hN
    have g1 : (![1, v 1 / v 0, 0, v 3 / v 0 - v 2 * v 1 / v 0 ^ 2] : Jet4 k) =
        (v 0)⁻¹ • v - (v 2 / v 0) • ![0, 0, 1, v 1 / v 0] := by
      apply vec_ext <;> simp <;> field_simp <;> ring
    intro w hw
    rcases hw with rfl | rfl
    · rw [g1]; exact U.sub_mem (U.smul_mem _ hv) (U.smul_mem _ g2U)
    · exact g2U
  push Not at hA
  by_cases hB : ∃ v ∈ U, v 1 ≠ 0
  · obtain ⟨v, hv, h1⟩ := hB
    have h0 := hA v hv
    have hN := shift_mem U hU v hv
    refine ⟨Sum.inr (Sum.inl (v 2 / v 1)), ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_cell, h2])
    rw [cell, Submodule.span_le]
    have g2 : (![0, 0, 0, 1] : Jet4 k) = (v 1)⁻¹ • ![0, 0, v 0, v 1] := by
      apply vec_ext <;> simp [h0] <;> field_simp
    have g2U : (![0, 0, 0, 1] : Jet4 k) ∈ U := by
      rw [g2]; exact U.smul_mem _ hN
    have g1 : (![0, 1, v 2 / v 1, 0] : Jet4 k) =
        (v 1)⁻¹ • v - (v 3 / v 1) • ![0, 0, 0, 1] := by
      apply vec_ext <;> simp [h0] <;> field_simp <;> ring
    intro w hw
    rcases hw with rfl | rfl
    · rw [g1]; exact U.sub_mem (U.smul_mem _ hv) (U.smul_mem _ g2U)
    · exact g2U
  push Not at hB
  refine ⟨Sum.inr (Sum.inr ()), ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_cell, h2])
  intro v hv
  rw [mem_A0]
  exact ⟨hA v hv, hB v hv⟩

lemma cell_inj : Function.Injective (cell (k := k)) := by
  intro p q h
  have key : ∀ v, v ∈ cell p ↔ v ∈ cell q := fun v => by rw [h]
  rcases p with ⟨b, e⟩ | c | u <;> rcases q with ⟨b', e'⟩ | c' | u'
  · have := (key ![1, b', 0, e']).mpr (by rw [mem_A2]; simp)
    rw [mem_A2] at this
    simp at this
    obtain ⟨h1, h3⟩ := this
    rw [h1, h3]
  · have := (key ![1, b, 0, e]).mp (by rw [mem_A2]; simp)
    rw [mem_A1] at this; simp at this
  · have := (key ![1, b, 0, e]).mp (by rw [mem_A2]; simp)
    rw [mem_A0] at this; simp at this
  · have := (key ![1, b', 0, e']).mpr (by rw [mem_A2]; simp)
    rw [mem_A1] at this; simp at this
  · have := (key ![0, 1, c', 0]).mpr (by rw [mem_A1]; simp)
    rw [mem_A1] at this; simp at this
    rw [this]
  · have := (key ![0, 1, c, 0]).mp (by rw [mem_A1]; simp)
    rw [mem_A0] at this; simp at this
  · have := (key ![1, b', 0, e']).mpr (by rw [mem_A2]; simp)
    rw [mem_A0] at this; simp at this
  · have := (key ![0, 1, c', 0]).mpr (by rw [mem_A1]; simp)
    rw [mem_A0] at this; simp at this
  · rfl

end W5

theorem OMA.solution : type_of% @OMA.S_mo_431181_c2.main := by
  intro k _
  refine ⟨W5.cell_inj, ?_⟩
  ext U
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨W5.cell_isO p, W5.finrank_cell p⟩
  · rintro ⟨hU, h2⟩
    exact W5.classify U hU h2
