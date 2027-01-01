import OMAStatements.S_mo_140252_c2
import Mathlib

namespace W7_140252

theorem idem_val {z : ℂ} (h : z * z = z) : z = 0 ∨ z = 1 := by
  have : z * (z - 1) = 0 := by ring_nf; rw [pow_two, h]; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem part1 (X : Type) [TopologicalSpace X] [ConnectedSpace X] (p : C(X, ℂ)) (hp : p * p = p) :
    p = 0 ∨ p = 1 := by
  have hval : ∀ x, p x = 0 ∨ p x = 1 := fun x => idem_val (by
    have := congrArg (fun q : C(X, ℂ) => q x) hp; simpa using this)
  have hT : IsDiscrete ({0, 1} : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr Finite.instDiscreteTopology
  have hconst : ∀ x y, p x = p y := fun x y =>
    (isPreconnected_univ (α := X)).constant_of_mapsTo hT p.continuous.continuousOn
      (fun z _ => by rcases hval z with h | h <;> simp [h]) (Set.mem_univ x) (Set.mem_univ y)
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  rcases hval x0 with h | h
  · left; ext x; rw [hconst x x0, h]; rfl
  · right; ext x; rw [hconst x x0, h]; rfl

end W7_140252

open OMA.S_mo_140252_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_140252_c2.main := by
  have he0 : e ⟨0, by norm_num, by norm_num⟩ = 1 := by simp [e]
  have he1 : e ⟨1, by norm_num, by norm_num⟩ = 0 := by norm_num [e]
  have hne0 : e ≠ 0 := by
    intro h; have := congrFun h ⟨0, by norm_num, by norm_num⟩; rw [he0] at this; simp at this
  have hne1 : e ≠ 1 := by
    intro h; have := congrFun h ⟨1, by norm_num, by norm_num⟩; rw [he1] at this; simp at this
  refine ⟨W7_140252.part1, ?_, ?_, hne0, hne1, ?_⟩
  · funext t; simp only [Pi.mul_apply, e]; split_ifs <;> simp
  · intro t; simp only [e]; split_ifs <;> simp
  · rintro ⟨p, hp⟩
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (by norm_num))
    rcases W7_140252.part1 _ p (by ext t; simp [hp, e]) with h | h
    · apply hne0; rw [← hp, h]; rfl
    · apply hne1; rw [← hp, h]; rfl
