import OMAStatements.S_arxiv_2401_00066_c2

open OMA.S_arxiv_2401_00066_c2

private def back {R : Type} [CommRing R] (q z m r : R) : V R → V R
  | (a,b,c,d) => (a+2*q*z*d, b, r*(c+m*b), r*r*d)

private theorem invert {R : Type} [CommRing R] (q z m t r : R) (h : t*r = 1) :
    (∀ u, back q z m r (phi q z m t u) = u) ∧
    (∀ v, phi q z m t (back q z m r v) = v) := by
  constructor <;> rintro ⟨a,b,c,d⟩ <;> simp [phi, back] <;> grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066_c2.main := by
  intro R _ q z m t ht hz
  have unit : t*(t*(1-4*z)) = 1 := by grind
  dsimp only
  refine ⟨⟨_, invert q z m t _ unit⟩, ?_, ?_, ?_⟩
  · rintro k ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    simp [phi, mix]
    grind
  · rintro ⟨a,b,c,d⟩
    constructor <;> simp [phi, X, Y, A, B] <;> grind
  · rintro ⟨a,b,c,d⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [X, Y, mix] <;> grind
