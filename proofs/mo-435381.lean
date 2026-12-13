import OMAStatements.S_mo_435381
import Mathlib
-- Credit: @pankajarm

namespace OMA.X435381

open OMA.S_mo_435381

theorem mk_eq (a : List ℕ) (h1 : a ≠ []) (b : List ℕ) (h2 : b ≠ []) (h : a = b) :
    (⟨a, h1⟩ : NonemptyStr) = ⟨b, h2⟩ := Subtype.ext h

theorem le_refl' (c : Cond) : le c c := by
  refine ⟨subset_rfl, fun σ => ⟨[], [], ?_⟩⟩
  simp only [List.append_nil, List.nil_append]

theorem le_trans' (c₁ c₂ c₃ : Cond) (h12 : le c₁ c₂) (h23 : le c₂ c₃) : le c₁ c₃ := by
  refine ⟨h23.1.trans h12.1, fun σ => ?_⟩
  obtain ⟨η, θ, h⟩ := h12.2 σ
  obtain ⟨η', θ', h'⟩ := h23.2 ⟨σ.1 ++ η, by simp [σ.2]⟩
  refine ⟨η ++ η', θ' ++ θ, ?_⟩
  rw [h, h']
  have : (⟨σ.1 ++ η ++ η', by simp [σ.2]⟩ : NonemptyStr) = ⟨σ.1 ++ (η ++ η'), by simp [σ.2]⟩ :=
    Subtype.ext (List.append_assoc _ _ _)
  simp only at this ⊢
  rw [this]
  simp only [List.append_assoc]

open Classical in
noncomputable def refine2 (c₁ c₂ : Cond) (hs : c₁.stem = c₂.stem) : Cond where
  stem := c₁.stem
  ext σ := if ∃ b, (σ, b) ∈ c₁.stem then c₁.ext σ else
    ⟨(c₁.ext σ).1 ++ (c₂.ext ⟨σ.1 ++ (c₁.ext σ).1, by simp [σ.2]⟩).1, by simp [(c₁.ext σ).2]⟩
  extends_stem a b h := by
    rw [if_pos ⟨b, h⟩]
    exact c₁.extends_stem a b h

theorem refine2_le1 (c₁ c₂ : Cond) (hs : c₁.stem = c₂.stem) : le (refine2 c₁ c₂ hs) c₁ := by
  refine ⟨subset_rfl, fun σ => ⟨[], ?_⟩⟩
  have e : (⟨σ.1 ++ [], by simp [σ.2]⟩ : NonemptyStr) = σ := Subtype.ext (List.append_nil _)
  simp only [List.nil_append]
  rw [e]
  unfold refine2
  simp only
  split_ifs
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem refine2_le2 (c₁ c₂ : Cond) (hs : c₁.stem = c₂.stem) : le (refine2 c₁ c₂ hs) c₂ := by
  refine ⟨hs ▸ subset_rfl, fun σ => ?_⟩
  unfold refine2
  simp only
  split_ifs with hb
  · obtain ⟨b, hb⟩ := hb
    refine ⟨[], [], ?_⟩
    have e : (⟨σ.1 ++ [], by simp [σ.2]⟩ : NonemptyStr) = σ := Subtype.ext (List.append_nil _)
    rw [e, c₁.extends_stem σ b hb, c₂.extends_stem σ b (hs ▸ hb)]
    simp
  · exact ⟨(c₁.ext σ).1, [], by simp⟩

theorem solve : type_of% @OMA.S_mo_435381.main := by
  refine ⟨le_refl', le_trans', fun c₁ c₂ hs => ⟨refine2 c₁ c₂ hs, rfl, refine2_le1 c₁ c₂ hs,
    refine2_le2 c₁ c₂ hs⟩, ?_⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Finset (NonemptyStr × NonemptyStr))
  refine ⟨fun c => f c.stem, fun c₁ c₂ h => ?_⟩
  have hs : c₁.stem = c₂.stem := hf h
  exact ⟨refine2 c₁ c₂ hs, refine2_le1 c₁ c₂ hs, refine2_le2 c₁ c₂ hs⟩

end OMA.X435381

theorem OMA.solution : type_of% @OMA.S_mo_435381.main := OMA.X435381.solve
