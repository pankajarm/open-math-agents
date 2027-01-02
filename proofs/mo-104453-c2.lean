import OMAStatements.S_mo_104453_c2

theorem OMA.solution : type_of% @OMA.S_mo_104453_c2.main := by
  intro p _ V H I J _ _ _ _ _ _ _ Λ W b c φ sub integral F
  have van (x : V) : (∀ j, F j x = 0) ↔ x ∈ W := by
    have eq : W.mkQ x = 0 ↔ x ∈ W := Submodule.Quotient.mk_eq_zero W
    rw [← eq, ← φ.injective.eq_iff, map_zero]
    constructor
    · intro h
      exact c.ext_elem fun j => by rw [map_zero]; exact h j
    · intro h j
      change c.coord j (φ (W.mkQ x)) = 0
      rw [h, map_zero]
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  let a (i : I) := (b.coord i).comp r
  let U : Set V := ⋂ i, {x | ‖a i x‖ < 1}
  have op : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (a i).continuous_of_finiteDimensional.norm continuous_const
  have zero : 0 ∈ U := by simp [U]
  have small (x : V) (hx : x ∈ U) (hw : x ∈ W) : x ∈ Λ := by
    let y : W := ⟨x, hw⟩
    have ry : r x = y := DFunLike.congr_fun hr y
    have rep : ∑ i, a i x • (b i : V) = x := by
      simpa only [a, LinearMap.comp_apply, ry, Module.Basis.coord_apply,
        map_sum, map_smul, Submodule.subtype_apply] using
          congrArg W.subtype (b.sum_repr y)
    rw [← rep]
    exact Λ.sum_mem fun i _ => integral i _ (Set.mem_iInter.mp hx i).le
  refine ⟨?_, ?_, U, op, zero, ?_⟩
  · intro j x
    let g := (c.coord j).comp (φ.toLinearMap.comp W.mkQ)
    exact (g.toContinuousLinearMap).analyticAt x
  · intro x
    rw [van]
    constructor
    · intro h
      have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul_const x
      rw [zero_smul] at lim
      obtain ⟨n, hn⟩ := (lim.eventually (op.mem_nhds zero)).exists
      exact ⟨n, small _ hn (W.smul_mem _ h)⟩
    · rintro ⟨n, hn⟩
      have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      simpa [inv_smul_smul₀ (pow_ne_zero n hp)] using
        W.smul_mem (((p : ℚ_[p])^n)⁻¹) (sub _ hn)
  · intro x hx
    rw [van]
    exact ⟨small x hx, sub x⟩
