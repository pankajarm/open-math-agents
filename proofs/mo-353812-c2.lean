import OMAStatements.S_mo_353812_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_353812_c2

theorem OMA.solution : type_of% @OMA.S_mo_353812_c2.main := by
  intro N r hN hr h
  have hr0 : r ≠ 0 := by linarith
  have inv (f) (hf : Word N r f) : ∀ v, level N r v → level N r (f v) := by
    induction hf with
    | block i j k l det =>
      rintro _ (⟨a,b,c,d,rfl⟩ | ⟨a,b,c,d,rfl⟩)
      · refine Or.inl ⟨i*a+j*N*c,b,k*a+l*c,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
      · refine Or.inr ⟨i*a+j*c,b,N*k*a+l*c,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
    | shear m =>
      rintro _ (⟨a,b,c,d,rfl⟩ | ⟨a,b,c,d,rfl⟩)
      · refine Or.inl ⟨a+m*N*d,b+m*N*c,c,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
      · refine Or.inr ⟨a+m*N*d,b+m*N*c,c,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
    | lower m =>
      rintro _ (⟨a,b,c,d,rfl⟩ | ⟨a,b,c,d,rfl⟩)
      · refine Or.inl ⟨a,b+m*a,c-m*d,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
      · refine Or.inr ⟨a,b+m*N*a,c-m*N*d,d,?_⟩
        simp only [Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
    | flip =>
      rintro _ (⟨a,b,c,d,rfl⟩ | ⟨a,b,c,d,rfl⟩)
      · refine Or.inr ⟨b,-a,d,-c,?_⟩
        simp only [flipV, Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
      · refine Or.inl ⟨b,-a,d,-c,?_⟩
        simp only [flipV, Prod.mk.injEq]
        push_cast
        try rw [← h]
        repeat' apply And.intro
        all_goals first | trivial | ring1 | (field_simp <;> ring_nf <;> simp)
    | comp _ _ hf hg => exact fun v hv => hf _ (hg v hv)
  refine ⟨inv, ?_, ?_⟩
  · intro bad
    have h₀ : level N r (1,0,0,0) := Or.inl ⟨1,0,0,0,by simp⟩
    have impossible (u : ℝ) (hu : 1 < u) (c : ℤ) (hc : 1 = u*c) : False := by
      by_cases hs : c ≤ 0
      · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast hs
        linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ u) hc']
      · have hc' : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
        nlinarith
    rcases inv _ bad _ h₀ with ⟨a,b,c,d,hv⟩ | ⟨a,b,c,d,hv⟩
    · apply impossible N (by exact_mod_cast hN) c
      simpa using congrArg (fun v : Vec => v.2.2.1) hv
    · apply impossible r hr c
      simpa using congrArg (fun v : Vec => v.2.2.1) hv
  · have w := Word.comp (Word.flip (N := N) (r := r))
      (Word.comp (Word.block 1 1 0 1 (by ring))
        (Word.comp Word.flip (Word.comp Word.flip Word.flip)))
    convert w using 1
    funext ⟨x,y,z,t⟩
    simp [Function.comp, flipV, ← h]
    <;> field_simp <;> ring_nf <;> simp
