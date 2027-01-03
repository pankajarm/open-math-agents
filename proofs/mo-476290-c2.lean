import OMAStatements.S_mo_476290_c2

/-!
# Proof of `mo-476290-c2` (Left adjoint functor between categories of polygons?)

Source: https://mathoverflow.net/questions/476290 (by Claus, with comments by Qiaochu Yuan and
Alec Rhea).
Parent statement (`statements/mo-476290.lean`, blob `0a69fea913f0`, PR #137392): @yhay81.
First parent proof (`proofs/mo-476290.lean`, blob `40af292bdf12`, PR #203158): @DanielZagaynov.
Shortened parent proof on `main` (`proofs/mo-476290.lean`, blob `c1bb4ed8fa62`, PR #305312):
@markbentzjr.
Corrected edition and proof: @pankajarm.
Live review status: `mo-476290` is absent from both `open_review.json` and `community_review.json`.
-/

namespace OMA.S_mo_476290_c2.Proof

open CategoryTheory OMA.S_mo_476290_c2

/-- A 3-colouring of the vertices of a square (`ZMod 4`) with unique vertex `1` of colour `1`. -/
def sqColor : ZMod 4 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0

/-- The 3-coloured square as an object of `LabeledPolygon`. -/
def sqPoly : LabeledPolygon where
  n := 4
  hn := by decide
  color := sqColor

/-- The single-component `Poly` object consisting of the 3-coloured square. -/
def sqObj : Poly where
  numComponents := 1
  comp _ := sqPoly

/-- The diagonal `{0, 2}` triangulation of the square. -/
def tri02 : Triangulation 4 where
  diags := {s((0 : ZMod 4), (2 : ZMod 4))}
  is_diag := by
    intro e he a b hab
    rw [Finset.mem_singleton] at he
    rw [he] at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  noncrossing := by
    intro e₁ he₁ e₂ he₂ a b c d h₁ h₂
    rw [Finset.mem_singleton] at he₁ he₂
    rw [he₁] at h₁
    rw [he₂] at h₂
    rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Crosses, CyclicBetween]
  card_eq := by decide

/-- The diagonal `{1, 3}` triangulation of the square. -/
def tri13 : Triangulation 4 where
  diags := {s((1 : ZMod 4), (3 : ZMod 4))}
  is_diag := by
    intro e he a b hab
    rw [Finset.mem_singleton] at he
    rw [he] at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  noncrossing := by
    intro e₁ he₁ e₂ he₂ a b c d h₁ h₂
    rw [Finset.mem_singleton] at he₁ he₂
    rw [he₁] at h₁
    rw [he₂] at h₂
    rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Crosses, CyclicBetween]
  card_eq := by decide

/-- The 3-coloured square triangulated along `{0, 2}`. -/
def sqTri02 : TPoly where
  base := sqObj
  tri _ := tri02

/-- The 3-coloured square triangulated along `{1, 3}`. -/
def sqTri13 : TPoly where
  base := sqObj
  tri _ := tri13

lemma sqColor_eq_one_iff (v : ZMod 4) (h : sqColor v = 1) : v = 1 := by
  fin_cases v <;> first | rfl | (exfalso; revert h; decide)

lemma no_hom_sqTri02_sqTri13 : IsEmpty (sqTri02 ⟶ sqTri13) := by
  refine ⟨fun f => ?_⟩
  let g : ZMod 4 → ZMod 4 := fun v => (f.toPolyHom.vmap ⟨(0 : Fin 1), v⟩).2
  have hg_eq : ∀ v : ZMod 4, f.toPolyHom.vmap ⟨(0 : Fin 1), v⟩ = ⟨(0 : Fin 1), g v⟩ := by
    intro v
    rcases h : f.toPolyHom.vmap ⟨(0 : Fin 1), v⟩ with ⟨j, w⟩
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j (0 : Fin 1)
    subst hj
    show (⟨(0 : Fin 1), w⟩ : Σ i : Fin 1, ZMod 4) = ⟨(0 : Fin 1), (f.toPolyHom.vmap ⟨(0 : Fin 1), v⟩).2⟩
    rw [h]
  have hsucc : ∀ v : ZMod 4, g (v + 1) = g v + 1 := by
    intro v
    have h := f.toPolyHom.succ_eq (0 : Fin 1) v
    exact congrArg (fun p : Σ j : Fin sqTri13.base.numComponents, ZMod (sqTri13.base.comp j).n =>
      (p.2 : ZMod 4)) h
  have hcol1 : sqColor (g 1) = 1 := by
    have h := f.toPolyHom.color_eq ⟨(0 : Fin 1), (1 : ZMod 4)⟩
    exact h
  have hg1 : g 1 = 1 := sqColor_eq_one_iff (g 1) hcol1
  have hg0 : g 0 = 0 := by
    have h := hsucc 0
    rw [zero_add, hg1] at h
    have h' : g 0 + 1 - 1 = 1 - 1 := congrArg (· - 1) h.symm
    simpa using h'
  have hg2 : g 2 = 2 := by
    have h := hsucc 1
    rw [hg1] at h
    have h11 : (1 : ZMod 4) + 1 = 2 := by decide
    rwa [h11] at h
  have h0 : f.toPolyHom.vmap ⟨(0 : Fin 1), (0 : ZMod 4)⟩ = ⟨(0 : Fin 1), (0 : ZMod 4)⟩ := by
    rw [hg_eq 0, hg0]
  have h2 : f.toPolyHom.vmap ⟨(0 : Fin 1), (2 : ZMod 4)⟩ = ⟨(0 : Fin 1), (2 : ZMod 4)⟩ := by
    rw [hg_eq 2, hg2]
  have htri := (f.tri_eq (0 : Fin 1) 0 2 (0 : Fin 1) 0 2 h0 h2).mp (Finset.mem_singleton_self _)
  change s((0 : ZMod 4), (2 : ZMod 4)) ∈
    ({s((1 : ZMod 4), (3 : ZMod 4))} : Finset (Sym2 (ZMod 4))) at htri
  exact absurd htri (by decide)

lemma not_isEquivalence_forgetTriangulation : ¬ forgetTriangulation.IsEquivalence := by
  intro heq
  have : forgetTriangulation.IsEquivalence := heq
  have f : sqTri02 ⟶ sqTri13 := forgetTriangulation.preimage (𝟙 sqObj)
  exact no_hom_sqTri02_sqTri13.false f

end OMA.S_mo_476290_c2.Proof

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476290_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ D _ F
    refine ⟨⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩⟩⟩,
            ⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.toAdjunction⟩⟩⟩⟩
    · exact (adj.toEquivalence.symm).isEquivalence_functor
    · exact adj.toEquivalence.isEquivalence_functor
  · exact OMA.S_mo_476290_c2.Proof.not_isEquivalence_forgetTriangulation
  · rintro ⟨G, ⟨adj⟩⟩
    exact OMA.S_mo_476290_c2.Proof.not_isEquivalence_forgetTriangulation
      (adj.toEquivalence.symm).isEquivalence_functor
  · rintro ⟨G, ⟨adj⟩⟩
    exact OMA.S_mo_476290_c2.Proof.not_isEquivalence_forgetTriangulation
      adj.toEquivalence.isEquivalence_functor
