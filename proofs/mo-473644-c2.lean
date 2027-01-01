import OMAStatements.S_mo_473644_c2

open OMA.S_mo_473644_c2

namespace PointCorrespondences

private lemma factor {C A B : Type} [AddCommGroup C] [AddCommGroup A] [AddCommGroup B]
    (P : C →+ A) (Q : C →+ B) (surj : Function.Surjective P)
    (kill : ∀ c, P c = 0 → Q c = 0) :
    ∃! f : A →+ B, ∀ c, f (P c) = Q c := by
  choose s hs using surj
  have val (c) : Q (s (P c)) = Q c := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply kill
    rw [map_sub,hs,sub_self]
  let f : A →+ B := {
    toFun := Q ∘ s
    map_zero' := kill _ (hs 0)
    map_add' := by
      intro x y
      simpa [hs] using val (s x + s y) }
  refine ⟨f,val,?_⟩
  intro g h
  apply AddMonoidHom.ext
  intro x
  rw [← hs x,h]
  exact (val _).symm

end PointCorrespondences

theorem OMA.solution : type_of% @OMA.S_mo_473644_c2.main := by
  intro X Y W A B D _ _ _ a b d Z m hm hs
  have degree (c : Cy X) : deg Y (push Z c) = m * deg X c := by
    rw [push,Finsupp.apply_linearCombination]
    have e : deg Y ∘ Z = fun _ : X => m := funext hm
    rw [e,deg,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [zsmul_eq_mul,mul_comm]
  refine ⟨?_,degree,⟨?_,?_⟩,?_⟩
  · intro x y
    simp [push]
  · rintro ⟨f,hf,_⟩ c hc h
    rw [← hf c hc,h,map_zero]
  · intro kill
    let P := (Finsupp.linearCombination ℤ a).toAddMonoidHom.comp
      (deg X).ker.subtype.toAddMonoidHom
    let Q := ((Finsupp.linearCombination ℤ b).comp (push Z)).toAddMonoidHom.comp
      (deg X).ker.subtype.toAddMonoidHom
    obtain ⟨f,hf,uniq⟩ := PointCorrespondences.factor P Q hs
      (fun c => kill c.val c.property)
    exact ⟨f,fun c hc => hf ⟨c,hc⟩,fun g hg => uniq g (fun c => hg c.val c.property)⟩
  · intro T f g hf hg c hc
    have comp : push (fun x => push T (Z x)) = (push T).comp (push Z) :=
      Finsupp.linearCombination_linear_comp ℤ (push T)
    rw [AddMonoidHom.comp_apply,hf c hc,hg _ (by rw [degree,hc,mul_zero]),comp]
    rfl
