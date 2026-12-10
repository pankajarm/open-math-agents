import OMAStatements.S_mo_439908
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, h⟩
    have := hf (h 1)
    norm_num at this
  intro K V E _ src dst n m
  refine ⟨?_, ?_, ?_⟩
  · intro M M' h
    funext e
    have := congrFun h e
    simp only [OMA.S_mo_439908.pad] at this
    exact (Matrix.fromBlocks_inj.mp this).1
  · intro M g
    funext e
    simp [OMA.S_mo_439908.pad, OMA.S_mo_439908.padBase, Matrix.fromBlocks_multiply]
  · intro S
    let ι : OMA.S_mo_439908.Coords src dst (fun v => Fin (n v)) →
        OMA.S_mo_439908.Coords src dst (fun v => Fin (n v) ⊕ Fin (m v)) :=
      fun x => ⟨x.1, (Sum.inl x.2.1, Sum.inl x.2.2)⟩
    refine ⟨(MvPolynomial.rename ι '' S) ∪
      {q | ∃ x : OMA.S_mo_439908.Coords src dst (fun v => Fin (n v) ⊕ Fin (m v)),
        (x.2.1.isRight ∨ x.2.2.isRight) ∧ q = MvPolynomial.X x}, ?_⟩
    ext N
    constructor
    · rintro ⟨M, hM, rfl⟩ q hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [MvPolynomial.eval_rename]
        have : (OMA.S_mo_439908.point (OMA.S_mo_439908.pad M) ∘ ι) =
            OMA.S_mo_439908.point M := by
          funext y
          simp [ι, OMA.S_mo_439908.point, OMA.S_mo_439908.pad]
        rw [this]
        exact hM p hp
      · obtain ⟨e, a, b⟩ := x
        simp only [MvPolynomial.eval_X, OMA.S_mo_439908.point, OMA.S_mo_439908.pad]
        rcases a with a | a <;> rcases b with b | b <;> simp_all
    · intro hN
      refine ⟨fun e i j => N e (Sum.inl i) (Sum.inl j), ?_, ?_⟩
      · intro p hp
        have := hN (MvPolynomial.rename ι p) (Or.inl ⟨p, hp, rfl⟩)
        rw [MvPolynomial.eval_rename] at this
        exact this
      · funext e
        ext a b
        have hz : ∀ (a : Fin (n (dst e)) ⊕ Fin (m (dst e))) (b : Fin (n (src e)) ⊕ Fin (m (src e))),
            (a.isRight ∨ b.isRight) → N e a b = 0 := by
          intro a b hab
          have := hN (MvPolynomial.X ⟨e, (a, b)⟩) (Or.inr ⟨⟨e, (a, b)⟩, hab, rfl⟩)
          simpa [OMA.S_mo_439908.point] using this
        rcases a with a | a <;> rcases b with b | b
        · rfl
        · exact (hz _ _ (by simp)).symm
        · exact (hz _ _ (by simp)).symm
        · exact (hz _ _ (by simp)).symm
