import OMAStatements.S_mo_191940

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_191940.main := by
  intro G X _ _
  have hs : ∀ (Y : Type) [MulAction G Y] (f : Y →[G] X), Function.Surjective (OMA.S_mo_191940.unit f) := by
    intro Y _ f p
    obtain ⟨⟨x, qy⟩, hp⟩ := p
    induction qy using Quotient.inductionOn' with
    | h y =>
    have h1 : (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' (f y) := hp
    obtain ⟨g, hg⟩ := Quotient.exact' h1
    refine ⟨g • y, ?_⟩
    apply Subtype.ext
    simp only [OMA.S_mo_191940.unit]
    refine Prod.ext ?_ ?_
    · simp only [map_smul]
      exact hg
    · apply Quotient.sound'
      exact ⟨g, rfl⟩
  refine ⟨hs, ⟨?_, ?_⟩, ?_⟩
  · intro h g x hgx
    by_contra hne
    have hb := (h G (MulActionHom.mk (fun k : G => k • x) (fun (m : G) (k : G) => by simp only [id, smul_eq_mul, mul_smul]))).1
    have : OMA.S_mo_191940.unit (MulActionHom.mk (fun k : G => k • x) (fun (m : G) (k : G) => by simp only [id, smul_eq_mul, mul_smul])) (1 : G) =
        OMA.S_mo_191940.unit (MulActionHom.mk (fun k : G => k • x) (fun (m : G) (k : G) => by simp only [id, smul_eq_mul, mul_smul])) g := by
      apply Subtype.ext
      simp only [OMA.S_mo_191940.unit]
      refine Prod.ext ?_ ?_
      · show (1 : G) • x = g • x
        rw [one_smul, hgx]
      · apply Quotient.sound'
        exact ⟨g⁻¹, by simp⟩
    exact hne (hb this).symm
  · intro h Y _ f
    refine ⟨?_, ?_⟩
    · intro y y' hyy
      have h1 := congrArg (fun p => p.1.1) hyy
      have h2 := congrArg (fun p => p.1.2) hyy
      simp only [OMA.S_mo_191940.unit] at h1 h2
      obtain ⟨g, hg⟩ := Quotient.exact' h2
      have hg' : g • y' = y := hg
      have : g • f y' = f y' := by rw [← map_smul, hg', h1]
      have := h g _ this
      subst this
      exact (by simpa using hg' : y' = y).symm
    · exact hs Y f
  · intro Z q
    refine ⟨fun z => ?_, fun z x x' hx hx' => ?_⟩
    · induction q z using Quotient.inductionOn' with
      | h a => exact ⟨a, rfl⟩
    · have : (Quotient.mk'' x : orbitRel.Quotient G X) = Quotient.mk'' x' := hx.trans hx'.symm
      obtain ⟨g, hg⟩ := Quotient.exact' this.symm
      exact ⟨g, hg⟩
