import OMAStatements.S_mo_328451_c2
open OMA.S_mo_328451_c2

theorem OMA.solution : type_of% @OMA.S_mo_328451_c2.main := by
  have odd (r : Fin 9) : ∃ v, Q (some r) v = 1 := by
    let v : Fin (r.val+1) → ℤ := fun i => if i = 0 then 1 else 0
    refine ⟨v, ?_⟩
    simp [Q, v, Fin.succ_ne_zero]
  have even (x : Fin (rank none) → ℤ) : ∃ n : ℤ, Q none x = 2 * n := by
    exact ⟨x 0 * x 1, mul_assoc _ _ _⟩
  intro a b
  constructor
  · rintro ⟨e, ε, he, eq⟩
    have dim : rank a = rank b := by
      simpa only [Module.finrank_fin_fun] using e.finrank_eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some r =>
        obtain ⟨v, hv⟩ := odd r
        obtain ⟨x, rfl⟩ := e.surjective v
        obtain ⟨n, hn⟩ := even x
        specialize eq x
        rw [hv, hn, mul_one] at eq
        omega
    | some r =>
      cases b with
      | none =>
        obtain ⟨v, hv⟩ := odd r
        obtain ⟨n, hn⟩ := even (e v)
        specialize eq v
        rw [hv, hn] at eq
        rcases he with rfl | rfl <;> norm_num at eq <;> omega
      | some s =>
        exact congrArg some (Fin.ext (Nat.succ.inj dim))
  · rintro rfl
    exact ⟨LinearEquiv.refl ℤ _, 1, Or.inl rfl, fun x => (one_mul _).symm⟩
