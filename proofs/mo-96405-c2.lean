import OMAStatements.S_mo_96405_c2
open OMA.S_mo_96405_c2

variable {A : Type} [CommRing A] [Algebra ℝ A] (D : A →ₗ[ℝ] A)

private theorem lax_scalar (u f : A) (l : ℝ) :
    lax D u (l • f) = l • lax D u f := by
  simp only [lax, map_smul]
  simp only [Algebra.smul_def]
  ring

private theorem commutator (hd : ∀ f g, D (f*g) = D f*g + f*D g) (u f : A) :
    lax D u (sch D u f) - sch D u (lax D u f) = drift D u * f := by
  simp only [sch, lax, drift, map_smul, map_add, map_neg, hd]
  simp [Algebra.smul_def, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_96405_c2.main := by
  intro A _ _ D hd
  refine ⟨commutator D hd, ?_⟩
  intro I hi u v ψ χ ε l μ hu hn hp hs ht
  have pair (g : A) : I (ψ * sch D u g) = l * I (ψ * g) := by
    have he : ψ * sch D u g - sch D u ψ * g = D (D ψ * g - ψ * D g) := by
      rw [map_sub, hd, hd]
      unfold sch
      ring
    have h := hi (D ψ * g - ψ * D g)
    rw [← he, map_sub, hs, smul_mul_assoc, map_smul, smul_eq_mul] at h
    exact sub_eq_zero.mp h
  have pot : I (ψ * (u*ψ)) = l - I (D ψ * D ψ) := by
    have h := hi (ψ * D ψ)
    rw [hd, map_add] at h
    have e := pair ψ
    rw [hn, sch, mul_add, mul_neg, map_add, map_neg] at e
    linarith
  have free : I (ψ * (drift D u * ψ)) = 0 := by
    rw [← commutator D hd u ψ, mul_sub, map_sub, pair, hs, lax_scalar,
      mul_smul_comm, map_smul, smul_eq_mul, sub_self]
  have speed : μ = ε * (l - I (D ψ * D ψ)) := by
    have h := congrArg (fun z => I (ψ * z)) ht
    rw [mul_add, map_add, pair, hu, add_mul, mul_add, map_add, free,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, pot,
      mul_add, map_add, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hn] at h
    linarith
  refine ⟨speed, fun hl => ?_⟩
  rw [speed]
  have hlt : l - I (D ψ * D ψ) < 0 := by linarith
  exact ⟨fun h => mul_neg_of_pos_of_neg h hlt, fun h => mul_pos_of_neg_of_neg h hlt⟩
