import OMAStatements.S_mo_109916

open CategoryTheory OMA.S_mo_109916

private noncomputable def scaledBool (r : ℝ) (hr : 0 < r) : MBool where
  carrier := Bool
  μ b := if b then r else 0
  additive x y hxy := by
    cases x <;> cases y
    · simp
    · simp
    · simp
    · simp at hxy
  pos x hx := by
    cases x
    · exact absurd rfl hx
    · simpa using hr

private lemma no_hom_to_larger_bool (B : MBool) :
    IsEmpty (B ⟶ scaledBool (max 1 (B.μ ⊤ + 1)) (by positivity)) := by
  refine ⟨fun g => ?_⟩
  let r : ℝ := max 1 (B.μ ⊤ + 1)
  have hr : 0 < r := by positivity
  have hnonexp := g.nonexp ⊤ ⊥
  have htop : g.toHom ⊤ = true := g.toHom.map_top'
  have hbot : g.toHom ⊥ = false := g.toHom.map_bot'
  have h1 : (scaledBool r hr).d (g.toHom ⊤) (g.toHom ⊥) = r := by
    rw [htop, hbot]
    have hsd : symmDiff true false = true := by decide
    change (if symmDiff true false then r else 0) = r
    rw [hsd]; simp
  have h2 : B.d ⊤ ⊥ = B.μ ⊤ := by
    change B.μ (symmDiff ⊤ ⊥) = B.μ ⊤
    simp [symmDiff]
  rw [h1, h2] at hnonexp
  have hlt : B.μ ⊤ < r := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  linarith

private def unitMetSp : MetSp where
  carrier := PUnit
  str := inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_109916.main := by
  constructor
  · rintro ⟨F, ⟨adj⟩⟩
    let X : BoolAlg.{0} := BoolAlg.of Bool
    let B : MBool := F.obj X
    let r : ℝ := max 1 (B.μ ⊤ + 1)
    have hr : 0 < r := by positivity
    let C : MBool := scaledBool r hr
    let idHom : X ⟶ forgetToBool.obj C := BoolAlg.ofHom (BoundedLatticeHom.id Bool)
    have g : B ⟶ C := (adj.homEquiv X C).symm idHom
    exact (no_hom_to_larger_bool B).false g
  · rintro ⟨F, ⟨adj⟩⟩
    let B : MBool := F.obj unitMetSp
    let r : ℝ := max 1 (B.μ ⊤ + 1)
    have hr : 0 < r := by positivity
    let C : MBool := scaledBool r hr
    let f : unitMetSp ⟶ forgetToMet.obj C :=
      ⟨fun _ => false, LipschitzWith.of_dist_le_mul fun _ _ => by simp only [NNReal.coe_one, one_mul, dist_self]; exact dist_nonneg⟩
    have g : B ⟶ C := (adj.homEquiv unitMetSp C).symm f
    exact (no_hom_to_larger_bool B).false g
