import OMAStatements.S_mo_299652
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w2_299

open OMA.S_mo_299652

theorem gen_good {g : Nat} (i j : Fin g) (hij : i ≠ j) (I : Type) (G : Grp I)
    (τ : JohnsonHom G g) (f : I) (hf : τ.toFun f = wedge3 (eX i) (eY i) (eY j)) :
    ∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0 := by
  intro x hx
  induction hx with
  | ker x h =>
    rw [h]
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
  | bp =>
    rw [hf]
    refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
    · simp [wedge3, eX, eY]
    · simp [wedge3, eX, eY]
    · simp [coord, wedge3, eX, eY, Ne.symm hij]
  | prod x y _ _ ihx ihy =>
    rw [τ.map_mul]
    refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
    · show (τ.toFun x).val _ _ _ + (τ.toFun y).val _ _ _ = 0
      rw [(ihx.1 a b c).1, (ihy.1 a b c).1]; rfl
    · show (τ.toFun x).val _ _ _ + (τ.toFun y).val _ _ _ = 0
      rw [(ihx.1 a b c).2, (ihy.1 a b c).2]; rfl
    · show (τ.toFun x).val _ _ _ + (τ.toFun y).val _ _ _ = 0
      have h1 := ihx.2
      have h2 := ihy.2
      unfold coord at h1 h2
      rw [h1, h2]; rfl
  | inv x _ ih =>
    rw [τ.map_inv]
    refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
    · show - (τ.toFun x).val _ _ _ = 0
      rw [(ih.1 a b c).1]; rfl
    · show - (τ.toFun x).val _ _ _ = 0
      rw [(ih.1 a b c).2]; rfl
    · show - (τ.toFun x).val _ _ _ = 0
      have h1 := ih.2
      unfold coord at h1
      rw [h1]; rfl

theorem solve : ∀ (g : Nat) (i j : Fin g), i ≠ j →
    ∀ (I : Type) (G : Grp I) (τ : JohnsonHom G g),
    (∀ t, ∃ x, τ.toFun x = t) →
    ∀ f, τ.toFun f = wedge3 (eX i) (eY i) (eY j) →
    (∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0) ∧
    (∀ m : Int, ∃ x, mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = m) ∧
    (∀ x y, coord i j (τ.toFun x) ≠ coord i j (τ.toFun y) →
       ¬ Generated τ f (G.mul (G.inv x) y)) := by
  intro g i j hij I G τ hsurj f hf
  have H1 := gen_good i j hij I G τ f hf
  refine ⟨H1, ?_, ?_⟩
  · intro m
    obtain ⟨x, hx⟩ := hsurj (ext3Scale m (wedge3 (eX i) (eX j) (eY i)))
    refine ⟨x, ?_, ?_⟩
    · rw [hx]
      intro a b c
      constructor
      · simp [ext3Scale, wedge3, eX, eY]
      · simp [ext3Scale, wedge3, eX, eY]
    · rw [hx]
      simp [coord, ext3Scale, wedge3, eX, eY, hij, Ne.symm hij]
  · intro x y hxy hgen
    have h := (H1 _ hgen).2
    rw [τ.map_mul, τ.map_inv] at h
    have h' : - coord i j (τ.toFun x) + coord i j (τ.toFun y) = 0 := h
    omega

end OMA.X244w2_299

theorem OMA.solution : type_of% @OMA.S_mo_299652.main := OMA.X244w2_299.solve
