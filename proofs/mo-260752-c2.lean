import OMAStatements.S_mo_260752_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_260752_c2

namespace SurfaceLifts

private structure Aff (A : Type) [CommRing A] where
  s : Aˣ
  t : A

variable {A G : Type} [CommRing A] [Group G] {g : ℕ}

private lemma pairEq {x y : Aff A} (hs : x.s = y.s) (ht : x.t = y.t) : x = y := by
  cases x; cases y; congr

private instance : Group (Aff A) where
  mul x y := ⟨x.s * y.s, x.t + (x.s : A) * y.t⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.s⁻¹, -((↑x.s⁻¹ : A) * x.t)⟩
  mul_assoc x y z := pairEq (mul_assoc x.s y.s z.s) (by
    change x.t + (x.s : A) * y.t + (↑(x.s * y.s) : A) * z.t =
      x.t + (x.s : A) * (y.t + (y.s : A) * z.t)
    rw [Units.val_mul, mul_add, mul_assoc, add_assoc])
  one_mul x := pairEq (one_mul x.s) (by
    change (0 : A) + (↑(1 : Aˣ) : A) * x.t = x.t
    simp)
  mul_one x := pairEq (mul_one x.s) (by
    change x.t + (x.s : A) * 0 = x.t
    simp)
  inv_mul_cancel x := pairEq (inv_mul_cancel x.s) (neg_add_cancel _)

private def slope : Aff A →* Aˣ where
  toFun := Aff.s
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma handle (x y : Aff A) :
    x * y * x⁻¹ * y⁻¹ =
      ⟨1, (1 - (y.s : A)) * x.t + ((x.s : A) - 1) * y.t⟩ := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply pairEq
  · change x.s * y.s = 1 * y.s * x.s
    rw [one_mul, mul_comm]
  · change x.t + (x.s : A) * y.t =
      ((1 - (y.s : A)) * x.t + ((x.s : A) - 1) * y.t + (↑(1 : Aˣ) : A) * y.t) +
        (↑(1 * y.s) : A) * x.t
    rw [one_mul, Units.val_one]
    ring

private lemma total (x y : Fin g → Aff A) (L : List (Fin g)) :
    word x y L = ⟨1, (L.map fun i =>
      (1 - ((y i).s : A)) * (x i).t + (((x i).s : A) - 1) * (y i).t).sum⟩ := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold word at *
    rw [List.map_cons, List.prod_cons, handle, ih, List.map_cons, List.sum_cons]
    apply pairEq
    · exact one_mul _
    · change _ + (↑(1 : Aˣ) : A) * _ = _
      rw [Units.val_one, one_mul]

private lemma mapWord {H : Type} [Group H] (f : G →* H) (a b : Fin g → G)
    (L : List (Fin g)) : f (word a b L) = word (f ∘ a) (f ∘ b) L := by
  induction L with
  | nil => exact map_one f
  | cons i L ih =>
    unfold word at *
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons]
    simp

private def liftC (ρ : G →* Aˣ) (c : G → A) (h : Cocycle ρ c) : G →* Aff A where
  toFun x := ⟨ρ x, c x⟩
  map_one' := pairEq (map_one ρ) (by
    have hh := h 1 1
    simp at hh
    exact hh)
  map_mul' x y := pairEq (map_mul ρ x y) (h x y)

end SurfaceLifts

open SurfaceLifts

theorem OMA.solution : type_of% @OMA.S_mo_260752_c2.main := by
  intro G A _ _ g a b hs ρ u v
  let L := List.finRange g
  let X (i) : Aff A := ⟨ρ (a i), u i⟩
  let Y (i) : Aff A := ⟨ρ (b i), v i⟩
  have he (c : G → A) (hc : Cocycle ρ c)
      (h : ∀ i, c (a i) = u i ∧ c (b i) = v i) :
      ∀ i, liftC ρ c hc (a i) = X i ∧ liftC ρ c hc (b i) = Y i :=
    fun i => ⟨pairEq rfl (h i).1, pairEq rfl (h i).2⟩
  constructor
  · rintro ⟨c, ⟨hc, h⟩, _⟩
    have hw := mapWord (liftC ρ c hc) a b L
    have hx : liftC ρ c hc ∘ a = X := funext fun i => (he c hc h i).1
    have hy : liftC ρ c hc ∘ b = Y := funext fun i => (he c hc h i).2
    rw [hx, hy, total, show word a b L = 1 from hs.1, map_one] at hw
    exact congrArg Aff.t hw.symm
  · intro h
    have hw : word X Y L = 1 := by
      rw [total]
      exact pairEq rfl h
    obtain ⟨f, hf, hu⟩ := hs.2 (Aff A) X Y hw
    have hwρ : word (ρ ∘ a) (ρ ∘ b) L = 1 := by
      rw [← mapWord, show word a b L = 1 from hs.1, map_one]
    have hp : slope.comp f = ρ :=
      (hs.2 Aˣ (ρ ∘ a) (ρ ∘ b) hwρ).unique
        (fun i => ⟨congrArg Aff.s (hf i).1, congrArg Aff.s (hf i).2⟩)
        (fun i => ⟨rfl, rfl⟩)
    refine ⟨fun z => (f z).t, ⟨?_, fun i =>
      ⟨congrArg Aff.t (hf i).1, congrArg Aff.t (hf i).2⟩⟩, ?_⟩
    · intro x y
      dsimp
      rw [map_mul, ← hp]
      rfl
    · rintro c ⟨hc, hval⟩
      funext z
      exact congrArg (fun F : G →* Aff A => (F z).t) (hu _ (he c hc hval))
