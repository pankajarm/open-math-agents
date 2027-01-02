import OMAStatements.S_mo_259258_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

open OMA.S_mo_259258_c2

private theorem minusOne (k : Type) [Field k] [Fintype k] :
    ∃ a b : k, a^2 + b^2 = -1 := by
  classical
  let S := {x : k // ∃ t : k, t^2 = x}
  let root (x : S) := Classical.choose x.property
  have hr (x : S) : (root x)^2 = x.val := Classical.choose_spec x.property
  let g : S × Bool → k := fun p => if p.2 then root p.1 else -root p.1
  have onto : Function.Surjective g := by
    intro t
    let u : S := ⟨t^2,t,rfl⟩
    have he : t^2 = (root u)^2 := (hr u).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨(u,true),h.symm⟩
    · exact ⟨(u,false),h.symm⟩
  have bad : ¬ Function.Injective g := by
    let o : S := ⟨0,0,by simp⟩
    have hz : root o = 0 := by
      have hh : (root o)^2 = 0 := hr o
      simpa using hh
    intro h
    have hb : (o,true) = (o,false) := h (by simp [g,hz])
    cases hb
  have hcard := Fintype.card_lt_of_surjective_not_injective g onto bad
  let d : S × Bool → k := fun p => if p.2 then p.1.val else -1 - p.1.val
  by_contra h
  have hd : Function.Injective d := by
    rintro ⟨u,i⟩ ⟨v,j⟩ eq
    cases i <;> cases j <;> simp [d] at eq ⊢
    · exact Subtype.ext eq
    · apply False.elim
      apply h
      exact ⟨root v, root u, by rw [hr, hr, ← eq, sub_add_cancel]⟩
    · apply False.elim
      apply h
      exact ⟨root u, root v, by rw [hr, hr, eq, sub_add_cancel]⟩
    · exact Subtype.ext eq
  exact (not_lt_of_ge (Fintype.card_le_of_injective d hd)) hcard

theorem OMA.solution : type_of% @OMA.S_mo_259258_c2.main := by
  intro K A k fk ra rk finiteK two ι r onto hensel w
  have existsPair : ∃ a b : k, a ≠ 0 ∧ a^2 + b^2 = -1 := by
    obtain ⟨a,b,h⟩ := minusOne k
    by_cases ha : a = 0
    · refine ⟨b,a,?_, by rw [add_comm, h]⟩
      intro hb
      simp [ha,hb] at h
    · exact ⟨a,b,ha,h⟩
  obtain ⟨a,b,ha,hab⟩ := existsPair
  obtain ⟨t,ht⟩ := onto b
  have ha2 : a^2 = r (-1 - t^2) := by
    rw [map_sub, map_neg, map_one, map_pow, ht]
    exact eq_sub_of_add_eq hab
  obtain ⟨s,hs⟩ := hensel _ _ ha ha2
  have hs2 : (ι s)^2 = -1 - (ι t)^2 := by
    rw [← map_pow, hs, map_sub, map_neg, map_one, map_pow]
  let u := (w + 1)/2
  have hu : u*2 = w + 1 := div_mul_cancel₀ _ two
  refine ⟨u, ι s*(u-1), ι t*(u-1), ?_⟩
  rw [mul_pow, mul_pow, hs2]
  calc
    w = u*2 - 1 := by rw [hu, add_sub_cancel_right]
    _ = _ := by ring
