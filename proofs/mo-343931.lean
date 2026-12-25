import OMAStatements.S_mo_343931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343931.main := by
  refine ⟨?_, ?_⟩
  · intro I _ _ hcof F pull hpull_id hpull_comp R hR_refl hR_symm hR_trans hR_pull rel
    have heq : Equivalence rel := by
      constructor
      · rintro ⟨i, x⟩; exact ⟨i, le_refl i, le_refl i, hR_refl i _⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩; exact ⟨k, h2, h1, hR_symm k h⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k1, h1i, h1j, hr1⟩ ⟨k2, h2j, h2l, hr2⟩
        rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
        refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
        have ha := hR_pull hk1 hr1
        have hb := hR_pull hk2 hr2
        rw [hpull_comp hk1 h1i, hpull_comp hk1 h1j] at ha
        rw [hpull_comp hk2 h2j, hpull_comp hk2 h2l] at hb
        exact hR_trans k ha hb
    refine ⟨heq, ?_, ?_⟩
    · intro Y g hg hgp
      refine ⟨Quotient.lift (fun p : Σ i, F i => g p.1 p.2) ?_, fun i x => rfl, ?_⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩
        show g i x = g j y
        rw [← hgp h1 x, ← hgp h2 y]
        exact hg k h
      · intro f hf
        funext q
        induction q using Quotient.ind with
        | _ p =>
          obtain ⟨i, x⟩ := p
          exact hf i x
    · intro hrefl i x y
      constructor
      · rintro ⟨k, h1, h2, h⟩
        exact hrefl h1 h
      · intro h
        exact ⟨i, le_refl i, le_refl i, by
          show R i (pull (le_refl i) x) (pull (le_refl i) y)
          rw [hpull_id, hpull_id]; exact h⟩
  · intro G A _ _ I K _ hcof charRel
    constructor
    · rintro ⟨i, x⟩; exact ⟨i, le_refl _, le_refl _, rfl⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩; exact ⟨k, h2, h1, h.symm⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k1, h1i, h1j, hr1⟩ ⟨k2, h2j, h2l, hr2⟩
      rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
      refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
      ext g
      have a := DFunLike.congr_fun hr1 ⟨g.1, hk1 g.2⟩
      have b := DFunLike.congr_fun hr2 ⟨g.1, hk2 g.2⟩
      exact a.trans b
