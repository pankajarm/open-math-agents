import OMAStatements.S_mo_347265

namespace OMA.S_mo_347265.Sol1

open Matrix groupCohomology

theorem eqneg {W : Type*} [AddCommGroup W] [Module ℂ W] (v : W) (h : v = -v) : v = 0 := by
  have h2 : (2:ℂ) • v = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

noncomputable def zz (g : ℕ) : symplecticGroup (Fin g) ℤ :=
  ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩

theorem zz_central (g : ℕ) (h : symplecticGroup (Fin g) ℤ) : zz g * h = h * zz g := by
  apply Subtype.ext
  simp [zz]

theorem rho_zz (g : ℕ) (v : stdRep g) : (stdRep g).ρ (zz g) v = -v := by
  change Matrix.toLinAlgEquiv' (((Int.castRingHom ℂ).mapMatrix :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →+* _) (-1)) v = -v
  rw [map_neg, map_one, map_neg, map_one]
  rfl

end OMA.S_mo_347265.Sol1

open OMA.S_mo_347265.Sol1 groupCohomology

theorem OMA.solution : type_of% @OMA.S_mo_347265.main := by
  intro g
  constructor
  · have key : ∀ a : groupCohomology.H0 (OMA.S_mo_347265.stdRep g), a = 0 := by
      intro a
      induction a using groupCohomology.H0_induction_on with
      | h v =>
        have hv : v = 0 := by
          apply Subtype.ext
          apply eqneg
          have := (Representation.mem_invariants _ _).mp v.2 (zz g)
          rw [rho_zz] at this
          simpa using this.symm
        rw [hv, map_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  · have key : ∀ a : groupCohomology.H1 (OMA.S_mo_347265.stdRep g), a = 0 := by
      intro a
      induction a using groupCohomology.H1_induction_on with
      | h f =>
        rw [H1π_eq_zero_iff]
        refine ⟨-(1/2 : ℂ) • f (zz g), ?_⟩
        funext h
        have H := (mem_cocycles₁_iff (f : _ → _)).mp f.2
        have H1 := H (zz g) h
        have H2 := H h (zz g)
        rw [zz_central, H2, rho_zz] at H1
        rw [d₀₁_hom_apply, map_smul]
        linear_combination (norm := module) (-(1/2 : ℂ)) • H1
    exact ⟨fun a b => by rw [key a, key b]⟩
