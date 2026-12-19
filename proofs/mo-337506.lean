import OMAStatements.S_mo_337506
import Mathlib

open OMA.S_mo_337506

universe u

section
variable {X : Type u} [TopologicalSpace X] {S F : Type} [TopologicalSpace S]
  [TopologicalSpace F] [LocallyCompactSpace S]

lemma W45_hom_uncurry {f g : C(X, C(S, F))} (h : f.Homotopic g) :
    f.uncurry.Homotopic g.uncurry := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := (H.toContinuousMap.uncurry).comp
              ⟨_, (Homeomorph.prodAssoc unitInterval X S).symm.continuous⟩
           map_zero_left := fun x => by
            show H (0, x.1) x.2 = f x.1 x.2
            rw [H.apply_zero]
           map_one_left := fun x => by
            show H (1, x.1) x.2 = g x.1 x.2
            rw [H.apply_one] }⟩

lemma W45_hom_curry {f g : C(X × S, F)} (h : f.Homotopic g) :
    f.curry.Homotopic g.curry := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := (H.toContinuousMap.comp
              ⟨_, (Homeomorph.prodAssoc unitInterval X S).continuous⟩).curry
           map_zero_left := fun x => by
            ext s
            show H (0, (x, s)) = f (x, s)
            rw [H.apply_zero]
           map_one_left := fun x => by
            ext s
            show H (1, (x, s)) = g (x, s)
            rw [H.apply_one] }⟩
end

noncomputable def W45U (X : Type u) [TopologicalSpace X] :
    HomotopyClasses X FredholmLoops ≃ HomotopyClasses (X × Circle) Fredholm where
  toFun := Quot.lift (fun f => homotopyClass f.uncurry)
    (fun _ _ h => Quot.sound (W45_hom_uncurry h))
  invFun := Quot.lift (fun F => homotopyClass F.curry)
    (fun _ _ h => Quot.sound (W45_hom_curry h))
  left_inv := by
    intro b
    induction b using Quot.ind with
    | mk f =>
      show homotopyClass f.uncurry.curry = homotopyClass f
      congr 1
  right_inv := by
    intro c
    induction c using Quot.ind with
    | mk F =>
      show homotopyClass F.curry.uncurry = homotopyClass F
      congr 1

theorem OMA.solution : type_of% @OMA.S_mo_337506.main := by
  intro aj X _ _ _
  have hpre : ∀ b : HomotopyClasses X FredholmLoops,
      precompose (circleSlice X) (W45U X b) = postcompose evaluateLoop b := by
    intro b
    induction b using Quot.ind with
    | mk f =>
      show homotopyClass (f.uncurry.comp (circleSlice X)) = homotopyClass (evaluateLoop.comp f)
      congr 1
  have key : ∀ b : HomotopyClasses X FredholmLoops,
      postcompose evaluateLoop b = homotopyClass (ContinuousMap.const X identityOperator) ↔
      PullsBack (circleSlice X) ((W45U X).trans (aj.index (X × Circle)) b) (zeroClass X) := by
    intro b
    rw [Equiv.trans_apply, aj.index_pullback, ← aj.index_identity X, Equiv.apply_eq_iff_eq,
      hpre]
  refine ⟨(Equiv.subtypeEquiv ((W45U X).trans (aj.index (X × Circle))) key :
    FredholmLoopClasses X ≃ KOne X), ?_⟩
  intro f hf
  rfl
