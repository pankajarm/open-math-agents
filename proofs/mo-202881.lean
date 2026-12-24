import OMAStatements.S_mo_202881

namespace OMA.S_mo_202881.Sol2

theorem idem {K : Type} [Field K] (a : K) (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.mp h1)

end OMA.S_mo_202881.Sol2

open OMA.S_mo_202881.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_202881.main := by
  intro K _ e
  have hu : e (1,0) * e (1,0) = e (1,0) := by
    rw [← map_mul]; simp
  have hv : e (0,1) = 1 - e (1,0) := by
    rw [← map_one e, ← map_sub]; congr 1; ext <;> simp
  have hne0 : e (1,0) ≠ 0 := by
    intro h
    have := e.injective (h.trans (map_zero e).symm)
    simp [Prod.ext_iff] at this
  have hne1 : e (1,0) ≠ 1 := by
    intro h
    have := e.injective (h.trans (map_one e).symm)
    simp [Prod.ext_iff] at this
  have hx : ∀ x : K × K, e x = x.1 • e (1,0) + x.2 • (1 - e (1,0)) := by
    intro x
    rw [← hv, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  set u := e (1,0) with hudef
  obtain ⟨a, b⟩ := u
  have ha : a * a = a := congrArg Prod.fst hu
  have hb : b * b = b := congrArg Prod.snd hu
  rcases idem a ha with rfl | rfl <;> rcases idem b hb with rfl | rfl
  · exact absurd rfl hne0
  · right; intro x; rw [hx x]; ext <;> simp
  · left; intro x; rw [hx x]; ext <;> simp
  · exact absurd rfl hne1
