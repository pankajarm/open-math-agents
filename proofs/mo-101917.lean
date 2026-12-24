import OMAStatements.S_mo_101917

theorem OMA.solution : type_of% @OMA.S_mo_101917.main := by
  intro X f p k hp hf obs N
  have key : (Set.range (fun x : X => fun i : Fin N => obs (f^[i.val] x))) ⊆
      Set.range (fun w : Fin p → Fin k => fun i : Fin N => w ⟨i.val % p, Nat.mod_lt _ hp⟩) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => obs (f^[j.val] x), ?_⟩
    funext i
    simp only
    congr 1
    conv_rhs => rw [← Nat.mod_add_div i.val p]
    rw [Function.iterate_add, Function.iterate_mul, hf, Function.iterate_id]
    rfl
  refine ⟨key, ?_⟩
  calc _ ≤ (Set.range (fun w : Fin p → Fin k => fun i : Fin N => w ⟨i.val % p, Nat.mod_lt _ hp⟩)).ncard :=
        Set.ncard_le_ncard key (Set.finite_range _)
    _ ≤ Nat.card (Fin p → Fin k) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ])
    _ = k^p := by simp
