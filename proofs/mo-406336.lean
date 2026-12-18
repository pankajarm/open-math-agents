import OMAStatements.S_mo_406336

namespace OMA.S_mo_406336_Proof

open OMA.S_mo_406336

private lemma eulerPoly_append {R : Type} [CommRing R] (l₁ l₂ : List R) (T : R) :
    eulerPoly (l₁ ++ l₂) T = eulerPoly l₁ T * eulerPoly l₂ T := by
  induction l₁ with
  | nil => simp [eulerPoly]
  | cons a as ih =>
    simp only [List.cons_append, eulerPoly, ih]
    ring

private lemma twistParams_one {R : Type} [CommRing R] (α : List R) :
    twistParams (1 : R) α = α := by
  simp [twistParams]

private lemma eulerPoly_sq_eq {R : Type} [CommRing R] (α : List R) (T : R) :
    eulerPoly (α.map (fun a => a * a)) (T * T) =
      eulerPoly α T * eulerPoly (twistParams (-1) α) T := by
  induction α with
  | nil => simp [eulerPoly, twistParams]
  | cons a as ih =>
    simp only [List.map_cons, twistParams, eulerPoly] at ih ⊢
    rw [ih]
    ring

private lemma map_sq_twist_neg_one {R : Type} [CommRing R] (α : List R) :
    (twistParams (-1) α).map (fun a => a * a) = α.map (fun a => a * a) := by
  induction α with
  | nil => rfl
  | cons a as ih =>
    simp only [twistParams, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    ring

end OMA.S_mo_406336_Proof

theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  open OMA.S_mo_406336 OMA.S_mo_406336_Proof in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ s α T
    cases s
    · simp only [baseChangeEuler, quadSign, twistParams_one]
    · simp only [baseChangeEuler, quadSign, eulerPoly_sq_eq]
  · intro R _ s α T
    cases s
    · simp only [baseChangeEuler, quadSign, twistParams_one]
    · simp only [baseChangeEuler, quadSign, map_sq_twist_neg_one]
  · intro R _ β₁ β₂ T
    simp only [automorphicIndEuler, eulerPoly_append]
    exact ⟨trivial, mul_comm _ _⟩
  · intro R _ β₁ β₂ γ T
    constructor
    · simp only [automorphicIndEuler, neg_mul_neg]
    · rintro rfl
      simp only [automorphicIndEuler, eulerPoly_append, eulerPoly_sq_eq]
  · intro R _ s α T
    rw [eulerPoly_append]
    cases s
    · simp only [baseChangeEuler, quadSign, twistParams_one]
    · simp only [baseChangeEuler, quadSign, eulerPoly_sq_eq]
