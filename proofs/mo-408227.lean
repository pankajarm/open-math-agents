import OMAStatements.S_mo_408227
import Mathlib

namespace OMA.P408227

theorem closure_abs (R : Type) [Ring R] (B : Set R)
    (hB : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) (r x : R)
    (hx : x ∈ AddSubgroup.closure B) :
    r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨AddSubgroup.subset_closure (hB r y hy).1,
      AddSubgroup.subset_closure (hB r y hy).2⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add, add_mul]
    exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | neg a _ ha =>
    rw [mul_neg, neg_mul]
    exact ⟨neg_mem ha.1, neg_mem ha.2⟩

end OMA.P408227

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨fun R _ B => ⟨⟨fun hB => ⟨B, ?_⟩, ?_⟩, OMA.P408227.closure_abs R B⟩, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨x, hx, 1, 1, by simp⟩
    · rintro ⟨b, hb, r, s, rfl⟩
      exact (hB s (r * b) (hB r b hb).1).2
  · rintro ⟨C, rfl⟩ r b hb
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_ofPred_eq] at hb ⊢
    obtain ⟨c, hc, u, v, rfl⟩ := hb
    exact ⟨⟨c, hc, r * u, v, by simp [mul_assoc]⟩, ⟨c, hc, u, v * r, by simp [mul_assoc]⟩⟩
  · intro K R _ _ _ B hB
    apply le_antisymm
    · let S : Submodule K R :=
        { carrier := AddSubgroup.closure B
          add_mem' := fun ha hb => add_mem ha hb
          zero_mem' := zero_mem _
          smul_mem' := fun c x hx => by
            rw [Algebra.smul_def]
            exact (OMA.P408227.closure_abs R B hB _ x hx).1 }
      have : Submodule.span K B ≤ S := Submodule.span_le.mpr AddSubgroup.subset_closure
      exact this
    · intro x hx
      exact (AddSubgroup.closure_le (Submodule.span K B).toAddSubgroup).mpr
        Submodule.subset_span hx
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · rintro r b (hb | hb) <;> simp [hb]
    · rw [eq_top_iff]
      intro x _
      have h1 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (by simp)
      have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (by simp)
      have : x = x.1 • ((1 : ℚ), (0 : ℚ)) + x.2 • ((0 : ℚ), (1 : ℚ)) := by
        ext <;> simp
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
    · intro h
      have : ((1 : ℚ), (1 : ℚ)) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := by rw [h]; trivial
      simp at this

