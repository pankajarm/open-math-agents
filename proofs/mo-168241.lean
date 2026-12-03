import OMAStatements.S_mo_168241

open OMA.S_mo_168241 Finset

private theorem equations_zero_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] [DecidableEq K] (s : Finset (K × K)) (f : K → K) :
    equations F K s f = 0 ↔
      ((∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)) ∧
      ∀ p ∈ s, f p.1 = f p.2 := by
  simp [equations, Prod.ext_iff, funext_iff, sub_eq_zero, Prod.forall, and_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := by
  intro F K _ _ _ _ _ _ hd
  classical
  let Good (f : K → K) : Prop :=
    (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ ∀ x, Algebra.trace F K (x * f x) = 0
  let V := {f : K → K // Good f}
  let collisionPairs := (univ : Finset (K × K)).filter (fun p => p.1 ≠ p.2)
  let bad (p : K × K) : Finset V := univ.filter (fun f => f.val p.1 = f.val p.2)
  have havoid (f : V) : f ∈ collisionPairs.inf (fun p => (bad p)ᶜ) ↔
      Function.Bijective f.val := by
    rw [Finset.mem_inf]
    simp only [collisionPairs, bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      apply Finite.injective_iff_bijective.mp
      intro x y hxy
      by_contra hne
      exact h (x, y) hne hxy
    · intro h p hp heq
      exact hp (h.1 heq)
  let egood : {f : K → K // Function.Bijective f ∧ Good f} ≃
      ↥(collisionPairs.inf (fun p => (bad p)ᶜ)) :=
    { toFun := fun f => ⟨⟨f.val, f.property.2⟩, (havoid ⟨f.val, f.property.2⟩).mpr f.property.1⟩
      invFun := fun f => ⟨f.val.val, (havoid f.val).mp f.property, f.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hleft : Nat.card {f : K → K // Function.Bijective f ∧ Good f} =
      (collisionPairs.inf (fun p => (bad p)ᶜ)).card := by
    rw [Nat.card_congr egood, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdimension : Module.finrank F (K → K) = 3 * Fintype.card K := by
    simp [Module.finrank_pi_fintype, hd, Nat.mul_comm]
  have hcount (s : Finset (K × K)) : (s.inf bad).card =
      (Fintype.card F) ^ (3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
    have hmem (f : V) : f ∈ s.inf bad ↔ ∀ p ∈ s, f.val p.1 = f.val p.2 := by
      simp [Finset.mem_inf, bad]
    let e : ↥(s.inf bad) ≃ (equations F K s).ker :=
      { toFun := fun f => ⟨f.val.val, LinearMap.mem_ker.mpr
          ((equations_zero_iff s f.val.val).mpr ⟨f.val.property, (hmem f.val).mp f.property⟩)⟩
        invFun := fun f =>
          let h := (equations_zero_iff s f.val).mp (LinearMap.mem_ker.mp f.property)
          ⟨⟨f.val, h.1⟩, (hmem ⟨f.val, h.1⟩).mpr h.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hdim := (equations F K s).finrank_range_add_finrank_ker
    rw [hdimension] at hdim
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    congr 1
    omega
  change (Nat.card {f : K → K // Function.Bijective f ∧ Good f} : ℤ) = _
  rw [hleft, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro s _
  rw [hcount, Nat.cast_pow]
