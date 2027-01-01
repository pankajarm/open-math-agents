import OMAStatements.S_mo_461730_c2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

open OMA.S_mo_461730_c2

theorem OMA.solution : type_of% @OMA.S_mo_461730_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro k
    induction k with
    | zero =>
      intro n L
      cases L <;> cases n <;> simp [rows]
    | succ k ih =>
      intro n L
      cases L with
      | nil => simp [rows]
      | cons x xs =>
        simp only [rows,List.mem_flatMap,List.mem_range,List.mem_map,ih,
          List.cons.injEq,List.length_cons,List.sum_cons]
        constructor
        · rintro ⟨i,hi,t,⟨ht,hs⟩,rfl,rfl⟩
          omega
        · rintro ⟨ht,hs⟩
          exact ⟨x,by omega,xs,⟨by omega,by omega⟩,rfl,rfl⟩
  · intro k
    induction k with
    | zero => intro n; cases n <;> simp [rows]
    | succ k ih =>
      intro n
      rw [rows, List.nodup_flatMap]
      refine ⟨fun i _ => (ih _).map (fun x y h => (List.cons.inj h).2),?_⟩
      apply (List.nodup_range : (List.range (n+1)).Nodup).imp
      intro i j h t ht hu
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨ys,_,e⟩ := List.mem_map.mp hu
      exact h (List.cons.inj e).1.symm
  · decide +kernel
