import OMAStatements.S_mo_347110
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_347110.main := by
  intro G A B T H M P U V R cup apply m rest zero add addR one cl tr a b t h act point back tw untw
    hsep hm htw hact hcup happ hzero hadd hcl hgen htradd htrcl
  have part1 : ∀ s z, tr (h s z) = tr z := by
    intro s z
    obtain ⟨ps, rfl⟩ := hgen z
    induction ps with
    | nil => simp [hzero]
    | cons p ps ih =>
      simp only [List.foldr_cons]
      rw [hadd, htradd, htradd, hcl, htrcl, htrcl, ih]
  refine ⟨part1, ?_⟩
  intro s x y
  have hfix : act s m = m := by
    apply hsep
    intro x' l
    obtain ⟨fw, hfw, hrest⟩ := hact s
    simp only [hrest, hm, hfw, htw]
  rw [hcup, ← part1 s (apply m (cup x y)), happ, hfix]
