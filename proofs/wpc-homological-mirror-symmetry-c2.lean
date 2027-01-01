import OMAStatements.S_wpc_homological_mirror_symmetry_c2
import Mathlib.Tactic.Ring

open OMA.S_wpc_homological_mirror_symmetry_c2

private lemma along {u : Vec} {p q : Int} (h : p*u.1 + q*u.2 = 1)
    (s t : Int) (zero : u.1*t - u.2*s = 0) :
    ∃ i : Int, s = i*u.1 ∧ t = i*u.2 := by
  refine ⟨p*s+q*t, ?_, ?_⟩
  · calc
      s = (p*u.1 + q*u.2)*s + q*(u.1*t - u.2*s) := by rw [h,zero]; ring
      _ = _ := by ring
  · calc
      t = (p*u.1 + q*u.2)*t - p*(u.1*t - u.2*s) := by rw [h,zero]; ring
      _ = _ := by ring

private lemma invariant {a b c d : Int} (h : a*d - b*c = 1) (u v : Vec) :
    euler (change a b c d u) (change a b c d v) = euler u v := by
  calc
    _ = (a*d - b*c) * euler u v := by simp only [euler, change]; ring
    _ = _ := by rw [h,one_mul]

theorem OMA.solution : type_of% @OMA.S_wpc_homological_mirror_symmetry_c2.main := by
  intro u v prim pos
  obtain ⟨p,q,h⟩ := prim
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold label
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    constructor
    · rintro ⟨i,j,hx,hy⟩
      refine ⟨j, ?_⟩
      calc
        _ = u.1*(x.2-y.2) - u.2*(x.1-y.1) := by unfold euler; ring
        _ = _ := by rw [hx,hy]; unfold euler; ring
    · rintro ⟨j,hj⟩
      have zero : u.1*(x.2-y.2-j*v.2) - u.2*(x.1-y.1-j*v.1) = 0 := by
        calc
          _ = (euler u x - euler u y) - euler u v * j := by unfold euler; ring
          _ = 0 := by rw [hj,sub_self]
      obtain ⟨i,hi,hj'⟩ := along h _ _ zero
      exact ⟨i,j,by omega,by omega⟩
  · intro k
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt pos),Int.emod_lt_of_pos _ pos⟩
    · rintro ⟨lo,hi⟩
      have eq : euler u (-q*k,p*k) = k := by
        calc
          _ = (p*u.1 + q*u.2)*k := by simp only [euler]; ring
          _ = k := by rw [h,one_mul]
      refine ⟨(-q*k,p*k),?_⟩
      unfold label
      rw [eq]
      exact Int.emod_eq_of_lt lo hi
  · intro a b c d hdet x
    unfold label
    rw [invariant hdet,invariant hdet]
