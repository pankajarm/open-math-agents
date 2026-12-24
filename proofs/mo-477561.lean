import OMAStatements.S_mo_477561
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

namespace OMA.S_mo_477561.Sol4

theorem key (K : Type) [Field K] (O : Subring K)
    (hO : ∀ x y : K, (∃ t ∈ O, y = x*t) ∨ (∃ t ∈ O, x = y*t))
    (S : K →+* K) (hS : ∀ t ∈ O, S t ∈ O)
    (a b c d : K) (hA : OMA.S_mo_477561.IntegralGL O a b c d) :
    ((∃ x y l : K, (x ≠ 0 ∨ y ≠ 0) ∧
        a*S x + b*S y = l*x ∧ c*S x + d*S y = l*y) ↔
       ∃ x y z w l m n : K, OMA.S_mo_477561.IntegralGL O x z y w ∧
        OMA.S_mo_477561.IntegralGL O l m 0 n ∧
        a*S x + b*S y = l*x ∧ c*S x + d*S y = l*y ∧
        a*S z + b*S w = m*x + n*z ∧ c*S z + d*S w = m*y + n*w) := by
  obtain ⟨ha, hb, hc, hd, u, hu, hdet⟩ := hA
  constructor
  · rintro ⟨x, y, l, hne, e1, e2⟩
    rcases hO x y with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hx : x ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0; apply h; rw [h0, zero_mul]
      have hSx : S x ≠ 0 := (map_ne_zero S).mpr hx
      rw [map_mul] at e1 e2
      have f1 : a + b * S t = l * x / S x := by
        field_simp; linear_combination e1
      have f2 : c + d * S t = (a + b * S t) * t := by
        rw [f1]; field_simp; linear_combination e2
      refine ⟨1, t, 0, 1, a + b * S t, b, d - b * t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨O.one_mem, O.zero_mem, ht, O.one_mem, 1, O.one_mem, by ring⟩
      · refine ⟨O.add_mem ha (O.mul_mem hb (hS t ht)), hb, O.zero_mem,
          O.sub_mem hd (O.mul_mem hb ht), u, hu, ?_⟩
        linear_combination (b * u) * f2 + hdet
      · simp
      · simp; linear_combination f2
      · simp
      · simp
    · have hy : y ≠ 0 := by
        rcases hne with h | h
        · intro h0; apply h; rw [h0, zero_mul]
        · exact h
      have hSy : S y ≠ 0 := (map_ne_zero S).mpr hy
      rw [map_mul] at e1 e2
      have f1 : c * S t + d = l * y / S y := by
        field_simp; linear_combination e2
      have f2 : a * S t + b = (c * S t + d) * t := by
        rw [f1]; field_simp; linear_combination e1
      refine ⟨t, 1, 1, 0, c * S t + d, c, a - c * t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨ht, O.one_mem, O.one_mem, O.zero_mem, -1, O.neg_mem O.one_mem, by ring⟩
      · refine ⟨O.add_mem (O.mul_mem hc (hS t ht)) hd, hc, O.zero_mem,
          O.sub_mem ha (O.mul_mem hc ht), u, hu, ?_⟩
        linear_combination (c * u) * f2 + hdet
      · simp; linear_combination f2
      · simp
      · simp
      · simp
  · rintro ⟨x, y, z, w, l, m, n, ⟨-, -, -, -, v, -, hv⟩, -, e1, e2, -, -⟩
    refine ⟨x, y, l, ?_, e1, e2⟩
    by_contra h
    push Not at h
    rw [h.1, h.2] at hv
    simp at hv

end OMA.S_mo_477561.Sol4

open OMA.S_mo_477561.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_477561.main := by
  intro K _ O hO S hS a b c d hA
  exact key K O hO S hS a b c d hA
