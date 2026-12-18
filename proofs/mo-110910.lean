import OMAStatements.S_mo_110910

open OMA.S_mo_110910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro hmain
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := MonoidAlgebra ℤ_[2] PUnit
  let ε : R →+* ℤ_[2] := (MonoidAlgebra.lift ℤ_[2] ℤ_[2] PUnit (1 : PUnit →* ℤ_[2])).toRingHom
  letI : Module R ℚ_[2] := Module.compHom ℚ_[2] ((algebraMap ℤ_[2] ℚ_[2]).comp ε)
  let M := ℚ_[2] × ℚ_[2]
  have hdec : Decomposable R M := by
    let U : Submodule R M := Submodule.prod ⊤ ⊥
    let V : Submodule R M := Submodule.prod ⊥ ⊤
    refine ⟨U, V, ?_, ?_, ?_⟩
    · intro hU
      have hmem : ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ U := ⟨trivial, rfl⟩
      rw [hU, Submodule.mem_bot] at hmem
      exact one_ne_zero (congr_arg Prod.fst hmem)
    · intro hV
      have hmem : ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ V := ⟨rfl, trivial⟩
      rw [hV, Submodule.mem_bot] at hmem
      exact one_ne_zero (congr_arg Prod.snd hmem)
    · rw [isCompl_iff]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        rintro ⟨x, y⟩ ⟨⟨_, hy⟩, ⟨hx, _⟩⟩
        exact Prod.ext hx hy
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨x, y⟩ _
        have hsum : (x, y) = (x, 0) + (0, y) := by ext <;> simp
        rw [hsum]
        exact Submodule.add_mem_sup ⟨trivial, rfl⟩ ⟨rfl, trivial⟩
  have hiff := (hmain 2 PUnit M).1
  obtain ⟨k, _, U, _, hUne, _, _⟩ := hiff.mp hdec
  have htop : pPowerSubmodule R M 2 k = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have h2ne : ((2 : ℚ_[2]) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    refine ⟨(((2 : ℚ_[2]) ^ k)⁻¹ * x, ((2 : ℚ_[2]) ^ k)⁻¹ * y), ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    ext
    · change (2 ^ k : ℕ) • (((2 : ℚ_[2]) ^ k)⁻¹ * x) = x
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h2ne]
    · change (2 ^ k : ℕ) • (((2 : ℚ_[2]) ^ k)⁻¹ * y) = y
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h2ne]
  apply hUne
  rw [eq_bot_iff]
  intro q _
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, htop]
  trivial
