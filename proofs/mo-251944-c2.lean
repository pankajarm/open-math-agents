import OMAStatements.S_mo_251944_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_251944_c2

theorem OMA.solution : type_of% @OMA.S_mo_251944_c2.main := by
  intro k inst
  constructor
  · rintro t ⟨ha, hs⟩
    let a : B k := ⟨0,0,1,0⟩
    let b : B k := ⟨0,0,0,1⟩
    have rad : ∃ u : B k, u ≠ z ∧ u.x = 0 ∧ u.y = 0 ∧ t u = 0 := by
      by_cases h : t a = 0
      · exact ⟨a, by simp [a, z], rfl, rfl, h⟩
      · refine ⟨plus (scale (t b) a) (scale (-t a) b), ?_, ?_, ?_, ?_⟩
        · intro he
          have := congrArg B.b he
          simp [plus, scale, a, b, z, h] at this
        · simp [plus, scale, a, b]
        · simp [plus, scale, a, b]
        · rw [ha, hs, hs]
          ring
    obtain ⟨u, hn, hx, hy, ht⟩ := rad
    refine ⟨u, hn, ?_⟩
    intro v
    have eq : prodB u v = scale v.y u := by
      simp [prodB, scale, hx, hy, mul_comm]
    rw [eq, hs, ht, mul_zero]
  rintro ⟨m, t, ht, natural, unit, kill⟩
  let f : B k → B k := fun v => ⟨v.x,v.x,0,0⟩
  let g : B k → B k := fun v => ⟨v.y,v.y,0,0⟩
  have hf : AlgebraEnd f := by simp [AlgebraEnd, f, prodB, plus, scale, e]
  have hg : AlgebraEnd g := by simp [AlgebraEnd, g, prodB, plus, scale, e]
  have tz : t z = 0 := by
    have := ht.1.2 0 z
    simpa [scale, z] using this
  have eq : t = fun _ => 0 := by
    funext u
    change t u = 0
    let v : B k := ⟨u.x,0,0,0⟩
    calc
      t u = t (f u) := (natural f hf u).symm
      _ = t v := natural f hf v
      _ = t (g v) := (natural g hg v).symm
      _ = 0 := tz
  have hc : HCzero (B.x (K := k)) := by
    simp [HCzero, LinearForm, plus, scale, prodB, mul_comm]
  have hu := unit _ hc
  rw [eq, kill _ hc] at hu
  exact zero_ne_one (congrFun hu e)
