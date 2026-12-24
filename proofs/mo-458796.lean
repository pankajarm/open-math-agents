import OMAStatements.S_mo_458796

theorem OMA.solution : type_of% @OMA.S_mo_458796.main := by
  intro C f degree hdeg e
  have hit : ∀ n x, degree (f^[n] x) = degree x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', hdeg, ih]
  refine ⟨?_, ?_⟩
  · intro hfin x hx
    obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => f^[n] x) (t := {x | degree x = e})
      (fun n => by simp only [Set.mem_ofPred_eq]; rw [hit, hx]) hfin
    refine ⟨j - i, by omega, ?_⟩
    have hinj : Function.Injective (f^[i]) := f.injective.iterate i
    apply hinj
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · intro s N hN hs hcov
    apply Set.Finite.subset ((s.finite_toSet.prod (Set.finite_Iio N)).image
      (fun p : C × ℕ => f^[p.2] p.1))
    intro x hx
    obtain ⟨y, hy, k, rfl⟩ := hcov x hx
    have hp : Function.IsPeriodicPt f N y := hs y hy
    exact ⟨(y, k % N), ⟨hy, Nat.mod_lt _ hN⟩, hp.iterate_mod_apply k⟩
