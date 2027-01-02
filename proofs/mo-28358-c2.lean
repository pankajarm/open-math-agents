import OMAStatements.S_mo_28358_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_28358_c2

private theorem mulSign {a b : ℤ} (x : sign a) (y : sign b) : sign (a*b) := by
  rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> simp [sign]

private theorem edge {a b c : ℤ} (x : sign a) (y : sign b) (z : sign c) :
    sign (a-b+c) ↔ ¬ (a = -b ∧ a = c) := by
  unfold sign at *
  omega

private theorem pivot {I : Type} [Fintype I] (A : I → I → ℤ) (u v z : I → ℤ)
    (i : I) : act (reducePair A u v) z i =
      act A z i - u i * dot v z + v i * dot u z := by
  unfold act dot reducePair
  simp only [add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum]

private theorem transfer {I : Type} [Fintype I] (A : I → I → ℤ) (u v : I → ℤ) :
    Function.Surjective (extendPair A u v) ↔
      Function.Surjective (act (reducePair A u v)) := by
  constructor
  · intro h w
    obtain ⟨⟨a,b,z⟩,e⟩ := h (0,0,w)
    simp only [extendPair,Prod.mk.injEq] at e
    obtain ⟨e₁,e₂,e₃⟩ := e
    have ea : a = dot v z := by omega
    have eb : b = -dot u z := by omega
    refine ⟨z,?_⟩
    funext i
    rw [pivot,← e₃]
    simp only [ea,eb]
    ring
  · rintro h ⟨p,q,w⟩
    obtain ⟨z,e⟩ := h (fun i => w i - u i * q + v i * p)
    refine ⟨(dot v z - q,p - dot u z,z),?_⟩
    simp only [extendPair,Prod.mk.injEq]
    refine ⟨by ring,by ring,?_⟩
    funext i
    have eq := congrFun e i
    rw [pivot] at eq
    calc
      _ = (act A z i - u i * dot v z + v i * dot u z) + u i * q - v i * p := by ring
      _ = w i := by rw [eq]; ring

theorem OMA.solution : type_of% @OMA.S_mo_28358_c2.main := by
  intro I _ A u v ha hu hv
  have localTest (i j : I) (e : i ≠ j) :
      sign (reducePair A u v i j) ↔ ¬ (A i j = -(u i * v j) ∧ A i j = v i * u j) :=
    edge (ha.2 i j e) (mulSign (hu i) (hv j)) (mulSign (hv i) (hu j))
  refine ⟨transfer A u v,⟨?_,?_⟩,?_⟩
  · intro h i j e
    exact (localTest i j e).mp (h.2 i j e)
  · intro h
    refine ⟨?_,fun i j e => (localTest i j e).mpr (h i j e)⟩
    intro i j
    unfold reducePair
    rw [ha.1 i j]
    ring
  · intro h
    have e : reducePair A u v = A := by
      funext i j
      rcases h with h | h <;> simp only [h,reducePair,Pi.neg_apply] <;> ring
    rw [transfer,e]
