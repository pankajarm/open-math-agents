import OMAStatements.S_mo_366704_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_366704_c2

theorem OMA.solution : type_of% @OMA.S_mo_366704_c2.main := by
  intro K V A _ _ _ ρ σ _ compose D
  constructor
  · rintro x v ⟨l,h,t⟩
    refine ⟨l,h,?_⟩
    intro n e
    change ρ (σ n x) (v n) = 0
    rw [t n e,map_zero]
  intro s
  have inverse (t : Int) (v : Int → V) :
      translate (-t) (translate t v) = v := by
    funext n
    change v (n + -t + t) = v n
    rw [show n + -t + t = n by omega]
  have shift (t : Int) (v : Int → V) (hv : bounded v) : bounded (translate t v) := by
    obtain ⟨l,h,w⟩ := hv
    exact ⟨l-t,h-t,fun n e => w (n+t) (by omega)⟩
  refine ⟨⟨Function.LeftInverse.injective (inverse s),?_⟩,?_,fun _ _ _ => rfl,?_⟩
  · intro v
    refine ⟨translate (-s) v,?_⟩
    simpa only [neg_neg] using inverse (-s) v
  · intro v
    refine ⟨?_,shift s v⟩
    intro h
    have t := shift (-s) _ h
    rw [inverse] at t
    exact t
  · intro x v
    funext n
    change ρ (σ (n+s) x) (v (n+s)) = ρ (σ n (σ s x)) (v (n+s))
    rw [compose]
