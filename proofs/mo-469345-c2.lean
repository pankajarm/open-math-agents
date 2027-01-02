import OMAStatements.S_mo_469345_c2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

open OMA.S_mo_469345_c2 Matrix
variable {G : Type} [CommGroup G]

private lemma tested (F : ZG G →+* ZG (G × G)) (x : G) (n : ℕ) :
    (GeneralLinearGroup.det (GeneralLinearGroup.map F (entry n x))).val =
      F (MonoidAlgebra.of ℤ G x) := by
  let a := MonoidAlgebra.of ℤ G x
  have eq : (GeneralLinearGroup.map F (entry n x)).val =
      diagonal (fun i : Fin (n+1) => if i = 0 then F a else 1) := by
    apply Matrix.ext
    intro i j
    rw [GeneralLinearGroup.map_apply]
    change F ((diagonal (fun i : Fin (n+1) => if i = 0 then a else 1)) i j) = _
    by_cases e : i = j
    · subst j
      by_cases h : i = 0 <;> simp [h]
    · simp [e]
  change Matrix.det _ = _
  rw [eq, det_diagonal]
  simp [a]

private lemma compUnit (f : G →* G) (x : G) :
    graph f (MonoidAlgebra.of ℤ G x) = MonoidAlgebra.of ℤ (G × G) (x,f x) := by
  simp [graph, MonoidAlgebra.of_apply]

private lemma compareImages (f g : G →* G) (x : G) (n : ℕ) :
    image (graph f) x n = image (graph g) x n ↔ f x = g x := by
  constructor
  · intro h
    have e := congrArg (Abelianization.lift
      (GeneralLinearGroup.det (n := Fin (n+1)) (R := ZG (G × G)))) h
    simp only [image, Abelianization.lift_apply_of] at e
    have a := congrArg Units.val e
    rw [tested, tested, compUnit, compUnit] at a
    exact congrArg Prod.snd (MonoidAlgebra.of_injective a)
  · intro h
    unfold image
    congr 1
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply]
    change graph f ((diagonal (fun i : Fin (n+1) => if i = 0 then
      MonoidAlgebra.of ℤ G x else 1)) i j) =
        graph g ((diagonal (fun i : Fin (n+1) => if i = 0 then
          MonoidAlgebra.of ℤ G x else 1)) i j)
    by_cases e : i = j
    · subst j
      by_cases h0 : i = 0 <;> simp [h0, graph, h]
    · simp [e]

private def twist (f : G →* G) : G × G ≃* G × G where
  toFun v := (v.1, v.2 * (v.1⁻¹ * f v.1))
  invFun v := (v.1, v.2 * (v.1⁻¹ * f v.1)⁻¹)
  left_inv v := by apply Prod.ext <;> first | rfl | (dsimp only; group)
  right_inv v := by apply Prod.ext <;> first | rfl | (dsimp only; group)
  map_mul' v w := by
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_mul, Prod.fst_mul, map_mul, mul_inv]
      ac_rfl

private lemma transport (f : G →* G) :
    (MonoidAlgebra.mapDomainRingEquiv ℤ (twist f)).toRingHom.comp
      (graph (MonoidHom.id G)) = graph f := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp [graph, twist]
  · intro x
    simp [graph, twist]

theorem OMA.solution : type_of% @OMA.S_mo_469345_c2.main := by
  constructor
  · intro A _ H f hf
    refine ⟨MonoidAlgebra.mapDomainRingEquiv ℤ (twist f), ?_, ?_, transport f, ?_⟩
    · intro x y
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingEquiv_single]
      rfl
    · intro h hh
      simp [MonoidAlgebra.of_apply, twist, hf h hh]
    · intro g x n
      rw [transport f]
      exact compareImages _ _ _ _
  · intro A B _ _ _
    obtain ⟨b, hb⟩ := exists_ne (1 : B)
    let f : A × B →* A × B := (1 : A × B →* A).prod (MonoidHom.snd A B)
    refine ⟨f, (1, b), fun _ => rfl, fun n h => ?_⟩
    have e := (compareImages f 1 (1, b) n).mp h
    exact hb (congrArg Prod.snd e)
