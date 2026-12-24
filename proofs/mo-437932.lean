import OMAStatements.S_mo_437932
import Mathlib

namespace OMA.P_mo_437932

private abbrev Poly (G : Type) := MvPolynomial (G × Fin 2 × Fin 2) ℤ

private noncomputable def genMat {G : Type} (g : G) : Matrix (Fin 2) (Fin 2) (Poly G) :=
  fun i j => MvPolynomial.X (g, i, j)

private noncomputable def relSet (G : Type) [Group G] : Set (Poly G) :=
  { p | (∃ g : G, p = (genMat g).det - 1) ∨
        (∃ i j : Fin 2, p = genMat (1 : G) i j - (1 : Matrix (Fin 2) (Fin 2) (Poly G)) i j) ∨
        (∃ (g h : G) (i j : Fin 2), p = genMat (g * h) i j - (genMat g * genMat h) i j) }

private noncomputable def relIdeal (G : Type) [Group G] : Ideal (Poly G) :=
  Ideal.span (relSet G)

private abbrev RepRing (G : Type) [Group G] : Type :=
  Poly G ⧸ relIdeal G

private noncomputable def toRep {G A : Type} [Group G] [CommRing A]
    (φ : RepRing G →+* A) : G →* Matrix.SpecialLinearGroup (Fin 2) A :=
  let π : Poly G →+* A := φ.comp (Ideal.Quotient.mk (relIdeal G))
  have hπ : ∀ p ∈ relSet G, π p = 0 := by
    intro p hp
    have hmem : p ∈ relIdeal G := Ideal.subset_span hp
    change φ (Ideal.Quotient.mk (relIdeal G) p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  let M : G → Matrix (Fin 2) (Fin 2) A := fun g => (genMat g).map π
  have hdet : ∀ g : G, (M g).det = 1 := by
    intro g
    have h0 := hπ ((genMat g).det - 1) (Or.inl ⟨g, rfl⟩)
    rw [map_sub, map_one, sub_eq_zero] at h0
    rw [← h0]
    exact (RingHom.map_det π (genMat g)).symm
  { toFun := fun g => ⟨M g, hdet g⟩
    map_one' := by
      ext i j
      change π (genMat (1 : G) i j) = (1 : Matrix (Fin 2) (Fin 2) A) i j
      have h0 := hπ _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
      rw [map_sub, sub_eq_zero] at h0
      rw [h0]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    map_mul' := fun g h => by
      ext i j
      change π (genMat (g * h) i j) = (M g * M h) i j
      have h0 := hπ _ (Or.inr (Or.inr ⟨g, h, i, j, rfl⟩))
      rw [map_sub, sub_eq_zero] at h0
      rw [h0]
      simp [M, Matrix.mul_apply, map_mul] }

private noncomputable def ofRep {G A : Type} [Group G] [CommRing A]
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) A) : RepRing G →+* A :=
  let ev : Poly G →+* A :=
    MvPolynomial.eval₂Hom (Int.castRingHom A) (fun ⟨g, i, j⟩ => (ρ g : Matrix (Fin 2) (Fin 2) A) i j)
  have hev_gen : ∀ g : G, (genMat g).map ev = (ρ g : Matrix (Fin 2) (Fin 2) A) := by
    intro g
    ext i j
    simp [genMat, ev]
  Ideal.Quotient.lift (relIdeal G) ev <| by
    intro p hp
    have hker : relIdeal G ≤ RingHom.ker ev := by
      rw [relIdeal, Ideal.span_le]
      intro q hq
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hq with ⟨g, rfl⟩ | ⟨i, j, rfl⟩ | ⟨g, h, i, j, rfl⟩
      · rw [map_sub, map_one, RingHom.map_det]
        change ((genMat g).map ev).det - 1 = 0
        rw [hev_gen g, (ρ g).prop, sub_self]
      · rw [map_sub]
        have h1 : ev (genMat (1 : G) i j) = (1 : Matrix (Fin 2) (Fin 2) A) i j := by
          have := congrFun (congrFun (hev_gen 1) i) j
          simpa [map_one] using this
        rw [h1]
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      · rw [map_sub]
        have hgh : ev (genMat (g * h) i j) = ((ρ g : Matrix (Fin 2) (Fin 2) A) * (ρ h : Matrix (Fin 2) (Fin 2) A)) i j := by
          have := congrFun (congrFun (hev_gen (g * h)) i) j
          simpa [map_mul] using this
        rw [hgh]
        simp [Matrix.mul_apply, genMat, ev]
    exact hker hp

private lemma ofRep_mk_X {G A : Type} [Group G] [CommRing A]
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) A) (g : G) (i j : Fin 2) :
    ofRep ρ (Ideal.Quotient.mk (relIdeal G) (MvPolynomial.X (g, i, j))) =
      (ρ g : Matrix (Fin 2) (Fin 2) A) i j :=
  (Ideal.Quotient.lift_mk (relIdeal G) _ _).trans (MvPolynomial.eval₂Hom_X' _ _ (g, i, j))

private noncomputable def repEquiv (G A : Type) [Group G] [CommRing A] :
    (RepRing G →+* A) ≃ (G →* Matrix.SpecialLinearGroup (Fin 2) A) where
  toFun := toRep
  invFun := ofRep
  left_inv φ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [ofRep, toRep]
    · rintro ⟨g, i, j⟩
      exact ofRep_mk_X (toRep φ) g i j
  right_inv ρ := by
    ext g i j
    exact ofRep_mk_X ρ g i j

end OMA.P_mo_437932

theorem OMA.solution : type_of% @OMA.S_mo_437932.main := by
  intro G _
  refine ⟨OMA.P_mo_437932.RepRing G, inferInstance, fun A _ => OMA.P_mo_437932.repEquiv G A, ?_⟩
  intro A B _ _ f φ g
  ext i j
  rfl
