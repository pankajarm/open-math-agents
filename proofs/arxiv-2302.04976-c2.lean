import OMAStatements.S_arxiv_2302_04976_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2302_04976_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976_c2.main := by
  intro F _ σ O m p c δ hp hσ hc hd h0 h1 hδ hi hm hq
  let g : Mat F := ⟨1, c / p, 0, 1⟩
  let l : Mat F := ⟨δ, 0, p, δ⁻¹⟩
  let r : Mat F := ⟨1, 0, p / δ, 1⟩
  refine ⟨g, l, r, ?_, ?_, ?_, ?_⟩
  · simp [det, g]
  · refine ⟨?_, hδ, h0, hm, hi⟩
    simp [det, l, hd]
  · refine ⟨?_, h1, h0, hq, h1⟩
    simp [det, r]
  · let u : Mat F := ⟨1, δ / p, 0, 1⟩
    have lang : mul (adj g) (twist σ g) = u := by
      simp [g, u, mul, adj, twist, map_div₀, hσ, hc]
      field_simp
      ring
    rw [lang]
    simp [u, mul, l, r]
    repeat' first | constructor
    all_goals field_simp <;> ring
