import OMAStatements.S_mo_161032
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_161032

theorem frame_aux {T D : Type*} (R : T → T → Prop) :
      (∀ (α : T → D → Prop) (t : T),
        ((∀ x : D, G R (fun s => α s x) t) ↔ G R (fun s => ∀ x : D, α s x) t) ∧
        ((∀ x : D, H R (fun s => α s x) t) ↔ H R (fun s => ∀ x : D, α s x) t)) ∧
      ((∀ (φ : T → Prop) (t : T), G R φ t → F R φ t) ↔ ∀ t : T, ∃ s : T, R t s) ∧
      ((∀ (φ : T → Prop) (t : T), H R φ t → P R φ t) ↔ ∀ t : T, ∃ s : T, R s t) ∧
      ((∀ (φ : T → Prop) (t : T), G R φ t → G R (G R φ) t) ↔
        ∀ t₁ t₂ t₃ : T, R t₁ t₂ → R t₂ t₃ → R t₁ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), H R φ t → H R (H R φ) t) ↔
        ∀ t₁ t₂ t₃ : T, R t₁ t₂ → R t₂ t₃ → R t₁ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), F R (G R φ) t → G R (F R φ) t) ↔
        ∀ t t₁ t₂ : T, R t t₁ → R t t₂ → ∃ t₃ : T, R t₁ t₃ ∧ R t₂ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), P R (H R φ) t → H R (P R φ) t) ↔
        ∀ t t₁ t₂ : T, R t₁ t → R t₂ t → ∃ t₃ : T, R t₃ t₁ ∧ R t₃ t₂) := by
  refine ⟨fun α t => ⟨⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩,
    ⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, -⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t hG
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, hG s hs⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, -⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t hH
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, hH s hs⟩
  · constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R t₁ s) t₁ (fun s hs => hs) t₂ h12 t₃ h23
    · intro h φ t hG s hs u hu
      exact hG u (h _ _ _ hs hu)
  · constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R s t₃) t₃ (fun s hs => hs) t₂ h23 t₁ h12
    · intro h φ t hH s hs u hu
      exact hH u (h _ _ _ hu hs)
  · constructor
    · intro h t t₁ t₂ h1 h2
      obtain ⟨t₃, h3, h4⟩ := h (fun s => R t₁ s) t ⟨t₁, h1, fun s hs => hs⟩ t₂ h2
      exact ⟨t₃, h4, h3⟩
    · rintro h φ t ⟨t₁, h1, hG⟩ t₂ h2
      obtain ⟨t₃, h13, h23⟩ := h t t₁ t₂ h1 h2
      exact ⟨t₃, h23, hG t₃ h13⟩
  · constructor
    · intro h t t₁ t₂ h1 h2
      obtain ⟨t₃, h3, h4⟩ := h (fun s => R s t₁) t ⟨t₁, h1, fun s hs => hs⟩ t₂ h2
      exact ⟨t₃, h4, h3⟩
    · rintro h φ t ⟨t₁, h1, hH⟩ t₂ h2
      obtain ⟨t₃, h31, h32⟩ := h t t₁ t₂ h1 h2
      exact ⟨t₃, h32, hH t₃ h31⟩

end OMA.S_mo_161032

theorem OMA.solution : type_of% @OMA.S_mo_161032.main := fun R => OMA.S_mo_161032.frame_aux R
