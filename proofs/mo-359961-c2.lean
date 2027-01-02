import OMAStatements.S_mo_359961_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_359961_c2

private theorem criterion {I : Type} (a b : I → ℤ) :
    liftable a b ↔ (∀ i, b i % 2 = 0) ∨ (∀ i, b i % 2 = a i % 2) := by
  constructor
  · rintro ⟨x,y,hx,hy,hrel⟩
    obtain ⟨u,rfl⟩ : ∃ u, x = 2*u := ⟨x/2,by omega⟩
    have parity (i : I) : (a i % 2 * (u%2) % 2 + b i % 2) % 2 = 0 := by
      have hi := hrel i
      rw [show a i * (2*u) + 2*b i*y = 2*(a i*u+b i*y) by ring] at hi
      have hh : (a i*u + b i*y) % 2 = 0 := by omega
      rw [Int.add_emod, Int.mul_emod, Int.mul_emod (b i), hy,mul_one,
        Int.emod_emod] at hh
      exact hh
    by_cases hu : u % 2 = 0
    · left
      intro i
      specialize parity i
      rw [hu,mul_zero] at parity
      omega
    · right
      intro i
      specialize parity i
      rw [show u%2 = 1 by omega,mul_one] at parity
      omega
  · rintro (h|h)
    · refine ⟨0,1,by decide,by decide,?_⟩
      intro i
      specialize h i
      simp only [mul_zero,zero_add,mul_one]
      omega
    · refine ⟨2,1,by decide,by decide,?_⟩
      intro i
      specialize h i
      rw [mul_one]
      omega

private theorem cyclic (m : ℤ) : ¬ cyclicLift (2*m) ↔ m%2 = 1 := by
  constructor
  · intro h
    by_contra hh
    exact h ⟨1,by decide,by rw [mul_one]; omega⟩
  · rintro hm ⟨y,hy,h⟩
    rw [mul_assoc] at h
    have ht : (m*y)%2 = 0 := by omega
    rw [Int.mul_emod,hm,hy] at ht
    contradiction

theorem OMA.solution : type_of% @OMA.S_mo_359961_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro I a b
    rw [criterion]
    constructor
    · intro hn
      obtain ⟨i,hi⟩ := not_forall.mp (fun h => hn (.inl h) : ¬ ∀ i, b i%2 = 0)
      obtain ⟨j,hj⟩ := not_forall.mp (fun h => hn (.inr h) : ¬ ∀ i, b i%2 = a i%2)
      by_cases h : a i % 2 = 0
      · exact .inl ⟨i,h,by omega⟩
      by_cases k : a j % 2 = 0
      · exact .inl ⟨j,k,by omega⟩
      exact .inr ⟨i,j,by omega,by omega,by omega⟩
    · rintro (⟨i,hi,hb⟩|⟨i,j,hi,hj,hb⟩) (h|h)
      · exact absurd (h i) (by omega)
      · exact absurd (h i) (by omega)
      · exact hb ((h i).trans (h j).symm)
      · exact hb (by rw [h i,h j,hi,hj])
  · intro r s
    refine ⟨⟨1,by decide,by simp⟩,?_⟩
    rw [criterion]
    rintro (h|h) <;> specialize h () <;> omega
  · intro m _
    refine ⟨?_,?_,⟨1,by decide,by rw [mul_one]; omega⟩,
      ⟨1,by decide,by rw [mul_one]; omega⟩, cyclic m⟩
    all_goals
      intro x
      constructor
      · intro h
        exact ⟨x/2,by omega⟩
      · rintro ⟨y,hy⟩
        omega
