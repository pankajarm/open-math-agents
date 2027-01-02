import OMAStatements.S_arxiv_2511_12584_c2
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic

open OMA.S_arxiv_2511_12584_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_12584_c2.main := by
  intro n p K _ _ _ a support mixed
  have coeff (m : Multi n) :
      ∃ z : K, (joint p m → z = 0) ∧
        (¬joint p m → ∀ i, a i m = (m i : K)*z) := by
    by_cases h : joint p m
    · exact ⟨0, fun _ => rfl, fun e => (e h).elim⟩
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have nz : (m j : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hj
      refine ⟨a j m / m j, fun q => (h q).elim, ?_⟩
      intro _ i
      rw [← mul_div_assoc,eq_div_iff nz,mul_comm]
      exact mixed i j m
  let f := fun m => Classical.choose (coeff m)
  have h0 (m) (h : joint p m) : f m = 0 :=
    (Classical.choose_spec (coeff m)).1 h
  have h1 (i m) (h : ¬joint p m) : a i m = (m i : K) * f m :=
    (Classical.choose_spec (coeff m)).2 h i
  have vanish (m : Multi n) (h : joint p m) (i : Fin n) : (m i : K) = 0 :=
    (CharP.cast_eq_zero_iff K p _).mpr (h i)
  refine ⟨⟨f,h0,h1⟩, ⟨?_,?_⟩, ?_⟩
  · rintro ⟨g,hg⟩ i m h _
    rw [hg,vanish m h,zero_mul]
  · intro ob
    refine ⟨f, fun i m => ?_⟩
    by_cases h : joint p m
    · rw [vanish m h,zero_mul]
      rcases Nat.eq_zero_or_pos (m i) with e|e
      · exact support i m e
      · exact ob i m h e
    exact h1 i m h
  · intro v hv w
    constructor
    · intro hw m hm
      obtain ⟨j,hj⟩ := not_forall.mp hm
      have nz : (m j : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hj
      exact mul_left_cancel₀ nz ((hw j m).symm.trans (hv j m))
    · intro e i m
      rw [hv]
      by_cases h : joint p m
      · rw [vanish m h,zero_mul,zero_mul]
      rw [e m h]
