import OMAStatements.S_mo_435419_c2

open scoped LinearAlgebra.Projectivization
open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_435419_c2.main := by
  classical
  intro p hp V _ _ dim P
  have hc : Nat.card (ℙ (ZMod p) V) = p + 1 := by
    rw [Projectivization.card_of_finrank_two _ _ dim,Nat.card_eq_fintype_card,ZMod.card]
  have : Finite (ℙ (ZMod p) V) := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  have : Nontrivial (ℙ (ZMod p) V) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hc]
    have := hp.out.pos
    omega
  have swap (x y : ℙ (ZMod p) V) (h : x ≠ y) :
      ∃ g : V ≃ₗ[ZMod p] V, g • x = y ∧ g • y = x :=
    (is_two_pretransitive_iff.mp (Projectivization.linearEquiv_is_two_pretransitive _ _)) h h.symm
  refine ⟨hc,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨g,hg,_⟩ := swap x y hy.symm
    exact ⟨g,fun hx => hy (hg.symm.trans hx)⟩
  intro _ T
  constructor
  · intro inv
    obtain ⟨a⟩ := (inferInstance : Nonempty (ℙ (ZMod p) V))
    let δ := fun (x y : ℙ (ZMod p) V) => if y = x then (1 : ℚ) else 0
    have const (x : ℙ (ZMod p) V) : T (δ x) = T (δ a) := by
      by_cases h : x = a
      · rw [h]
      obtain ⟨g,hg,_⟩ := swap x a h
      have eq : (fun y => δ a (g • y)) = δ x := by
        funext y
        have hiff : g • y = g • x ↔ y = x := (MulAction.toPerm g).injective.eq_iff
        simp only [δ, ← hg,hiff]
      rw [← eq,inv]
    refine ⟨T (δ a),?_,?_⟩
    · intro f
      have decomp : (∑ x, f x • δ x) = f := by
        funext y
        simp [Finset.sum_apply,δ]
      conv_lhs => rw [← decomp]
      simp only [map_sum,map_smul,const,smul_eq_mul,← Finset.sum_mul,mul_comm]
    · intro c eq
      simpa [δ] using (eq (δ a)).symm
  · rintro ⟨c,hc',_⟩ g f
    rw [hc',hc']
    exact congrArg (c * ·) (Equiv.sum_comp (MulAction.toPerm g) f)
