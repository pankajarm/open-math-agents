import OMAStatements.S_mo_431902

open OMA.S_mo_431902

private def isoRefl (A : Type) : Iso A A where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl

private def isoTrans {A B C : Type} (e1 : Iso A B) (e2 : Iso B C) : Iso A C where
  toFun a := e2.toFun (e1.toFun a)
  invFun c := e1.invFun (e2.invFun c)
  left_inv a := by rw [e2.left_inv, e1.left_inv]
  right_inv c := by rw [e1.right_inv, e2.right_inv]

private lemma diff_vanish_of_rowConc (SS : SpectralSequence) (r : Nat) (q₀ : Int)
    (hr : 2 ≤ r) (hrc : RowConcentrated SS r q₀) (p q : Int) (x : SS.E r p q) :
    SS.d r p q x = SS.zero r (p + (r : Int)) (q + 1 - (r : Int)) := by
  by_cases hq : q = q₀
  · apply hrc
    omega
  · rw [hrc p q hq x, SS.d_zero]

theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Leray E_2 degeneration
    intro n SS hrc2 r hr
    induction r with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk
        exact ⟨hrc2, diff_vanish_of_rowConc SS 2 (2 * (n : Int)) (by omega) hrc2,
          fun p q => ⟨isoRefl _⟩⟩
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨hrc_k, hd_k, hiso_k⟩ := ih hk2
        have hstep : ∀ p q : Int, Iso (SS.E k p q) (SS.E (k + 1) p q) := fun p q =>
          SS.pageStep k p q (p - (k : Int)) (q + (k : Int) - 1) hk2 (by omega) (by omega)
            (hd_k p q) (hd_k (p - (k : Int)) (q + (k : Int) - 1))
        have hrc_succ : RowConcentrated SS (k + 1) (2 * (n : Int)) := by
          intro p q hq x
          let e := hstep p q
          have h1 : e.invFun x = SS.zero k p q := hrc_k p q hq (e.invFun x)
          have h2 : e.invFun (SS.zero (k + 1) p q) = SS.zero k p q :=
            hrc_k p q hq (e.invFun (SS.zero (k + 1) p q))
          have h3 : e.invFun x = e.invFun (SS.zero (k + 1) p q) := h1.trans h2.symm
          have h4 := congrArg e.toFun h3
          rwa [e.right_inv, e.right_inv] at h4
        refine ⟨hrc_succ,
          diff_vanish_of_rowConc SS (k + 1) (2 * (n : Int)) (by omega) hrc_succ, ?_⟩
        intro p q
        rcases hiso_k p q with ⟨e2k⟩
        exact ⟨isoTrans e2k (hstep p q)⟩
  · -- Part 2: Borel-Moore duality system
    intro n D p
    constructor
    · intro c
      apply D.pairB_inj p
      intro β
      rw [← D.adj_s p β (D.fUpper p c), ← D.adj_f p (D.sStar p β) c, D.fShriek_sStar]
    · intro γ
      apply D.pairE_inj (p + 2 * (n : Int))
      intro α
      rw [← D.adj_f p α (D.sUpper p γ), ← D.adj_s p (D.fShriek p α) γ, D.sStar_fShriek]
  · -- Part 3: Obstruction to degree-preserving projection for n ≥ 1
    intro n hn
    have hne : 2 * (n : Int) ≠ 0 := by omega
    have hBMC : BMCn n (2 * (n : Int)) = Int := by simp [BMCn]
    have hBMP : BMPoint (2 * (n : Int)) = Unit := by simp [BMPoint, hne]
    have hBMP0 : BMPoint 0 = Int := by simp [BMPoint]
    constructor
    · intro g
      let x : BMCn n (2 * (n : Int)) := cast hBMC.symm (0 : Int)
      let y : BMCn n (2 * (n : Int)) := cast hBMC.symm (1 : Int)
      refine ⟨x, y, ?_, ?_⟩
      · intro heq
        have h01 : (0 : Int) = 1 := by
          have := congrArg (cast hBMC) heq
          simpa [x, y] using this
        omega
      · have hgx : cast hBMP (g x) = () := rfl
        have hgy : cast hBMP (g y) = () := rfl
        have h1 : cast hBMP (g x) = cast hBMP (g y) := hgx.trans hgy.symm
        have h2 := congrArg (cast hBMP.symm) h1
        simpa using h2
    · exact ⟨{
        toFun := fun a => cast hBMC.symm (cast hBMP0 a)
        invFun := fun b => cast hBMP0.symm (cast hBMC b)
        left_inv := fun a => by simp
        right_inv := fun b => by simp
      }⟩
