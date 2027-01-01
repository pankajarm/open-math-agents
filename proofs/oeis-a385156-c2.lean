import OMAStatements.S_oeis_a385156_c2
import Mathlib.Init

open OMA.S_oeis_a385156_c2

private theorem flipPrime {V : Type} (G : Rel V) (h : primeGraph G) :
    primeGraph (compl G) := by
  intro S h₂ hx hm
  apply h S h₂ hx
  intro w hw u v hu hv
  have hwu : w ≠ u := fun e => hw (e.symm ▸ hu)
  have hwv : w ≠ v := fun e => hw (e.symm ▸ hv)
  have he := hm w hw u v hu hv
  unfold compl at he
  grind

private theorem flipSplit {V : Type} (G : Rel V) (h : splitGraph G) :
    splitGraph (compl G) := by
  obtain ⟨S,hs⟩ := h
  refine ⟨fun x => ¬S x, ?_⟩
  intro x y hxy
  have h₁ := hs x y hxy
  unfold compl
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a385156_c2.main := by
  intro V G hirr hsymm
  have hd : compl (compl G) = G := by
    funext x y
    apply propext
    unfold compl
    grind
  refine ⟨fun x h => h.1 rfl, ?_, ?_⟩
  · exact fun x y h => ⟨Ne.symm h.1, fun he => h.2 (hsymm _ _ he)⟩
  · unfold good
    rw [hd]
    constructor
    · rintro ⟨hp,hs,ha,hb⟩
      refine ⟨flipPrime _ hp, ?_, hb, ha⟩
      intro h
      apply hs
      rw [← hd]
      exact flipSplit _ h
    · rintro ⟨hp,hs,hb,ha⟩
      refine ⟨?_, fun h => hs (flipSplit _ h), ha, hb⟩
      rw [← hd]
      exact flipPrime _ hp
