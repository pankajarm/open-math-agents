import OMAStatements.S_mo_209190_c2
import Mathlib

namespace IngletonProof

open Module OMA.S_mo_209190_c2

private lemma dim_eq {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (s t : Submodule K W) :
    (finrank K ↥(s ⊔ t) : ℤ) + finrank K ↥(s ⊓ t) = finrank K s + finrank K t := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq s t

private lemma dim_mono {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {s t : Submodule K W} (h : s ≤ t) :
    (finrank K s : ℤ) ≤ finrank K t := by
  exact_mod_cast Submodule.finrank_mono h

/-- The part of `a ⊓ b` inside `c` is large. -/
private lemma slice {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (a b c : Submodule K W) :
    (finrank K ↥(a ⊓ c) : ℤ) + finrank K ↥(b ⊓ c) ≤
      finrank K ↥(a ⊓ b ⊓ c) + finrank K ↥((a ⊔ b) ⊓ c) := by
  have h1 := dim_eq (a ⊓ c) (b ⊓ c)
  have h2 : a ⊓ c ⊓ (b ⊓ c) = a ⊓ b ⊓ c := by
    rw [inf_inf_inf_comm, inf_idem]
  have h3 := dim_mono (le_inf (sup_le_sup inf_le_left inf_le_left)
    (sup_le inf_le_right inf_le_right) : a ⊓ c ⊔ b ⊓ c ≤ (a ⊔ b) ⊓ c)
  rw [h2] at h1
  linarith

private lemma ingleton {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (a b c d : Submodule K W) :
    (finrank K a : ℤ) + finrank K b + finrank K ↥(a ⊔ b ⊔ c) + finrank K ↥(a ⊔ b ⊔ d)
        + finrank K ↥(c ⊔ d) ≤
      finrank K ↥(a ⊔ b) + finrank K ↥(a ⊔ c) + finrank K ↥(a ⊔ d) + finrank K ↥(b ⊔ c)
        + finrank K ↥(b ⊔ d) := by
  have hc := slice a b c
  have hd := slice a b d
  have h1 := dim_eq (a ⊓ b ⊓ c) (a ⊓ b ⊓ d)
  have h2 := dim_mono (sup_le inf_le_left inf_le_left : a ⊓ b ⊓ c ⊔ a ⊓ b ⊓ d ≤ a ⊓ b)
  have h3 := dim_mono (inf_le_inf inf_le_right inf_le_right : a ⊓ b ⊓ c ⊓ (a ⊓ b ⊓ d) ≤ c ⊓ d)
  have e1 := dim_eq a b
  have e2 := dim_eq a c
  have e3 := dim_eq a d
  have e4 := dim_eq b c
  have e5 := dim_eq b d
  have e6 := dim_eq c d
  have e7 := dim_eq (a ⊔ b) c
  have e8 := dim_eq (a ⊔ b) d
  linarith

/-- A four-element polymatroid violating Ingleton's inequality. -/
private def bad (s : Finset (Fin 4)) : ℤ :=
  if s.card = 0 then 0 else if s.card = 1 then 2 else if s = {2, 3} then 4
    else if s.card = 2 then 3 else 4

private lemma bad_poly : IsPolymatroid bad := by
  unfold IsPolymatroid bad
  decide +kernel

private lemma bad_not : ¬ Ingleton bad := by
  intro h
  have := h {0} {1} {2} {3}
  revert this
  decide +kernel

private lemma union_eq {K W ι : Type} [Field K] [AddCommGroup W] [Module K W]
    [DecidableEq ι] (V : ι → Submodule K W) (A B : Finset ι) :
    (⨆ i ∈ A ∪ B, V i) = (⨆ i ∈ A, V i) ⊔ ⨆ i ∈ B, V i := Finset.iSup_union

private lemma good {K W ι : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [DecidableEq ι] (V : ι → Submodule K W) : IsPolymatroid (rk V) ∧ Ingleton (rk V) := by
  refine ⟨⟨by simp [rk], fun A B h => dim_mono (biSup_mono h), fun A B => ?_⟩, fun A B C D => ?_⟩
  · have h := dim_eq (⨆ i ∈ A, V i) (⨆ i ∈ B, V i)
    have h' := dim_mono (le_inf (biSup_mono fun i hi => (Finset.mem_inter.mp hi).1)
      (biSup_mono fun i hi => (Finset.mem_inter.mp hi).2) :
      (⨆ i ∈ A ∩ B, V i) ≤ (⨆ i ∈ A, V i) ⊓ ⨆ i ∈ B, V i)
    rw [← union_eq] at h
    unfold rk
    linarith
  · have h := ingleton (⨆ i ∈ A, V i) (⨆ i ∈ B, V i) (⨆ i ∈ C, V i) (⨆ i ∈ D, V i)
    rw [← union_eq V A B, ← union_eq V (A ∪ B) C, ← union_eq V (A ∪ B) D, ← union_eq V C D,
      ← union_eq V A C, ← union_eq V A D, ← union_eq V B C, ← union_eq V B D] at h
    exact h

end IngletonProof

open IngletonProof in
theorem OMA.solution : type_of% @OMA.S_mo_209190_c2.main := by
  refine ⟨fun K W ι _ _ _ _ _ V => good V, bad, bad_poly, bad_not, ?_⟩
  intro K W _ _ _ _ V h
  exact bad_not (h ▸ (good V).2)
