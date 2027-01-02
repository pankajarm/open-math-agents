import OMAStatements.S_mo_239729_c2

open OMA.S_mo_239729_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239729_c2.main := by
  intro n
  have pc (X₀ : Mat n) : IsPathConnected (Z X₀) := by
    refine ⟨1, (base X₀).property, ?_⟩
    rintro A ⟨hA, comm⟩
    let f : ℂ → Mat n := fun t => 1 + t • (A - 1)
    have h0 : f 0 = 1 := by simp [f]
    have h1 : f 1 = A := by simp [f]
    have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    let D : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
      C ((1 : Mat n) i j) + Polynomial.X * C ((A - 1) i j)
    have ev (t : ℂ) : D.det.eval t = (f t).det := by
      rw [← coe_evalRingHom, RingHom.map_det]
      apply congrArg Matrix.det
      ext i j
      change eval t (C _ + Polynomial.X * C _) = (1 : Mat n) i j + t * (A - 1) i j
      simp
    have dn : D.det ≠ 0 := by
      intro hd
      have e := ev 1
      rw [hd, eval_zero, h1] at e
      exact hA e.symm
    let U := {t : ℂ | D.det.IsRoot t}ᶜ
    have conn : IsPathConnected U :=
      (finite_setOf_isRoot dn).countable.isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)
    have u0 : (0 : ℂ) ∈ U := by
      change D.det.eval 0 ≠ 0
      rw [ev, h0, Matrix.det_one]
      exact one_ne_zero
    have u1 : (1 : ℂ) ∈ U := by
      change D.det.eval 1 ≠ 0
      rwa [ev, h1]
    have joins := (conn.joinedIn 0 u0 1 u1).map cont
    rw [h0, h1] at joins
    apply joins.mono
    rintro _ ⟨t, ht, rfl⟩
    change D.det.eval t ≠ 0 at ht
    rw [ev] at ht
    refine ⟨ht, ?_⟩
    simp [f, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, comm]
  refine ⟨pc, ?_⟩
  intro P X₀ S χ ordinary support inj const norm tor p s
  haveI : PreconnectedSpace (Z (X₀ p)) :=
    isPreconnected_iff_preconnectedSpace.mp (pc (X₀ p)).isConnected.isPreconnected
  have eq : s = ordinary p := by
    apply inj p
    funext g
    rw [(const p s).apply_eq_of_preconnectedSpace g (base _),
      (const p (ordinary p)).apply_eq_of_preconnectedSpace g (base _), norm, norm]
  refine ⟨eq, ?_⟩
  intro hn he
  rw [eq, tor] at he
  have e := congrArg List.length he
  simp at e
  omega
