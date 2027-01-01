import OMAStatements.S_mo_509820_c2
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_509820_c2

theorem OMA.solution : type_of% @OMA.S_mo_509820_c2.main := by
  intro R D I K _ _ _ S directed cover next d hd
  classical
  let f : D × I × I → R := fun z => d z.1 z.2.1 z.2.2
  have bound (s : Finset (D × I × I)) : ∃ a, ∀ z ∈ s, f z ∈ S a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a,_⟩ := cover 0
      exact ⟨a,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨a,ha⟩ := cover (f x)
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hac,hbc⟩ := directed a b
      refine ⟨c,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hac ha
      · exact hbc (hb y hy)
  obtain ⟨a,ha⟩ := bound Finset.univ
  let e : D → I → I → S a := fun t i j => ⟨d t i j,ha (t,i,j) (Finset.mem_univ _)⟩
  have he : ∀ t i j, (S a).subtype (e t i j) = d t i j := fun _ _ _ => rfl
  refine ⟨a,e,he,?_⟩
  intro b c hbc i j
  apply Subtype.ext
  change (S a).subtype (∑ k, e b i k * e c k j) = (S a).subtype 0
  simpa only [map_sum,map_mul,map_zero,he] using
    (show (∑ k, (S a).subtype (e b i k) * (S a).subtype (e c k j)) = 0 from hd b c hbc i j)
