import OMAStatements.S_mo_286014
import Mathlib

namespace W264B
open OMA.S_mo_286014

theorem eval_subst {ι κ L : Type} [Lattice L] (σ : ι → Word κ) (v : κ → L) (t : Word ι) :
    (t.substitute σ).eval v = t.eval (fun i => (σ i).eval v) := by
  induction t with
  | var i => rfl
  | meet s t hs ht => simp only [Word.substitute, Word.eval, hs, ht]
  | join s t hs ht => simp only [Word.substitute, Word.eval, hs, ht]

theorem eval_map {ι L M : Type} [Lattice L] [Lattice M] (f : M → L)
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (w : ι → M) (t : Word ι) : t.eval (fun i => f (w i)) = f (t.eval w) := by
  induction t with
  | var i => rfl
  | meet s t hs ht => simp only [Word.eval, hs, ht, hinf]
  | join s t hs ht => simp only [Word.eval, hs, ht, hsup]

end W264B

open OMA.S_mo_286014 W264B in
theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro n rels s t
  constructor
  · intro hB L _ v hrels
    set a := v none ⊓ v (some none)
    set b := v none ⊔ v (some none)
    have : Fact (a ≤ b) := ⟨inf_le_sup⟩
    let w : Fin n → Set.Icc a b := fun i =>
      ⟨a ⊔ (v (some (some i)) ⊓ b), le_sup_left, sup_le inf_le_sup inf_le_right⟩
    have key : ∀ u : Word (BoundedVar n),
        (u.substitute clamp).eval v = ((u.eval (boundedVal w) : Set.Icc a b) : L) := by
      intro u
      rw [eval_subst]
      have hv : (fun i => (clamp i).eval v) = fun i => ((boundedVal w i : Set.Icc a b) : L) := by
        funext i
        rcases i with _ | _ | i
        · rfl
        · rfl
        · rfl
      rw [hv]
      exact eval_map (fun x : Set.Icc a b => (x : L)) (fun _ _ => rfl) (fun _ _ => rfl) _ u
    have := hB (Set.Icc a b) w (fun p hp => by
      apply Subtype.ext
      have := hrels _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [key] at this
      exact this)
    rw [key, key, this]
  · intro hC L _ _ v hrels
    have hv : ∀ u : Word (BoundedVar n),
        (u.substitute clamp).eval (boundedVal v) = u.eval (boundedVal v) := by
      intro u
      rw [eval_subst]
      congr 1
      funext i
      rcases i with _ | _ | i
      · show (⊥ : L) ⊓ ⊤ = ⊥
        simp
      · show (⊥ : L) ⊔ ⊤ = ⊤
        simp
      · show (⊥ : L) ⊓ ⊤ ⊔ (v i ⊓ (⊥ ⊔ ⊤)) = v i
        simp
    have := hC L (boundedVal v) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp only [hv]
      exact hrels q hq)
    rw [hv, hv] at this
    exact this
