import OMAStatements.S_mo_290014
import Mathlib
-- Credit: @pankajarm

namespace OMA.P290014

open OMA.S_mo_290014

theorem len_inj {n m : ℕ} (h : n ^ 3 + n = m ^ 3 + m) : n = m := by
  rcases lt_trichotomy n m with hl | he | hl
  · have := Nat.pow_lt_pow_left hl (by decide : (3:ℕ) ≠ 0); omega
  · exact he
  · have := Nat.pow_lt_pow_left hl (by decide : (3:ℕ) ≠ 0); omega

theorem pad_unique {b b' : Bool} {x x' : List Bool}
    (h : List.replicate (x.length ^ 3) b ++ x = List.replicate (x'.length ^ 3) b' ++ x') :
    x = x' := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hl
  have hn := len_inj hl
  have := congrArg (List.drop (x.length ^ 3)) h
  rw [hn] at this
  simpa [List.drop_append] using this

theorem choose_eq {b b' : Bool} {z x : List Bool} (h0 : IsCubicPad b z)
    (hz : z = List.replicate (x.length ^ 3) b' ++ x) : Classical.choose h0 = x := by
  obtain ⟨_, hc⟩ := Classical.choose_spec h0
  exact pad_unique (hc.symm.trans hz)

theorem head_rep {b : Bool} {x : List Bool} (hx : 1 ≤ x.length) :
    (List.replicate (x.length ^ 3) b ++ x).head? = some b := by
  have : x.length ^ 3 = (x.length ^ 3 - 1) + 1 := by
    have := Nat.one_le_pow 3 x.length hx; omega
  rw [this, List.replicate_succ]; rfl

theorem not_both {z : List Bool} (h0 : IsCubicPad false z) (h1 : IsCubicPad true z) : False := by
  obtain ⟨x, hx, rfl⟩ := h0
  obtain ⟨y, hy, hxy⟩ := h1
  have := congrArg List.head? hxy
  rw [head_rep hx, head_rep hy] at this
  simp at this

theorem F_false (g : List Bool → Bool) {x : List Bool} (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) false ++ x) =
      (if g x then [true, true] else [false, false]) ++ x := by
  have h0 : IsCubicPad false (List.replicate (x.length ^ 3) false ++ x) := ⟨x, hx, rfl⟩
  simp only [milovanovF, dif_pos h0]
  rw [choose_eq h0 rfl]

theorem F_true (g : List Bool → Bool) {x : List Bool} (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) true ++ x) =
      (if g x then [false, false] else [true, true]) ++ x := by
  have h1 : IsCubicPad true (List.replicate (x.length ^ 3) true ++ x) := ⟨x, hx, rfl⟩
  have h0 : ¬ IsCubicPad false (List.replicate (x.length ^ 3) true ++ x) :=
    fun h => not_both h h1
  simp only [milovanovF, dif_neg h0, dif_pos h1]
  rw [choose_eq h1 rfl]

theorem F_other (g : List Bool → Bool) {z : List Bool} (h0 : ¬ IsCubicPad false z)
    (h1 : ¬ IsCubicPad true z) : milovanovF g z = [false, true] ++ z := by
  simp only [milovanovF, dif_neg h0, dif_neg h1]

theorem classify (g : List Bool → Bool) (z : List Bool) :
    (∃ x : List Bool, 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) false ++ x ∧
        milovanovF g z = (if g x then [true, true] else [false, false]) ++ x) ∨
    (∃ x : List Bool, 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) true ++ x ∧
        milovanovF g z = (if g x then [false, false] else [true, true]) ++ x) ∨
    milovanovF g z = [false, true] ++ z := by
  by_cases h0 : IsCubicPad false z
  · obtain ⟨x, hx, rfl⟩ := h0
    exact Or.inl ⟨x, hx, rfl, F_false g hx⟩
  · by_cases h1 : IsCubicPad true z
    · obtain ⟨x, hx, rfl⟩ := h1
      exact Or.inr (Or.inl ⟨x, hx, rfl, F_true g hx⟩)
    · exact Or.inr (Or.inr (F_other g h0 h1))

theorem inj (g : List Bool → Bool) : Function.Injective (milovanovF g) := by
  intro z z' h
  rcases classify g z with ⟨x, hx, rfl, e⟩ | ⟨x, hx, rfl, e⟩ | e <;>
  rcases classify g z' with ⟨y, hy, rfl, e'⟩ | ⟨y, hy, rfl, e'⟩ | e' <;>
  rw [e, e'] at h <;>
  (try (cases hgx : g x <;> simp [hgx] at h)) <;>
  (try (cases hgy : g y <;> simp [hgy] at h)) <;>
  (try (cases hgx : g x <;> cases hgy : g y <;> simp [hgx, hgy] at h)) <;>
  (try (subst h; simp_all)) <;>
  (try simpa using h)

end OMA.P290014

open OMA.S_mo_290014 OMA.P290014 in
theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  refine ⟨inj g, ?_, ?_⟩
  · intro z
    rcases classify g z with ⟨x, hx, rfl, e⟩ | ⟨x, hx, rfl, e⟩ | e <;> rw [e]
    · have h2 : ((if g x then [true, true] else [false, false]) ++ x).length = x.length + 2 := by
        split_ifs <;> simp
      rw [h2]; simp only [List.length_append, List.length_replicate]
      have := Nat.pow_le_pow_left (Nat.le_add_right x.length 2) 3
      omega
    · have h2 : ((if g x then [false, false] else [true, true]) ++ x).length = x.length + 2 := by
        split_ifs <;> simp
      rw [h2]; simp only [List.length_append, List.length_replicate]
      have := Nat.pow_le_pow_left (Nat.le_add_right x.length 2) 3
      omega
    · simp only [List.length_append]
      omega
  · intro x hx
    have key : milovanovF g (List.replicate (x.length ^ 3) (!g x) ++ x) = [true, true] ++ x := by
      cases hg : g x
      · rw [Bool.not_false, F_true g hx, hg]; rfl
      · rw [Bool.not_true, F_false g hx, hg]; rfl
    refine ⟨_, ⟨key, head_rep hx⟩, fun z' hz' => inj g (hz'.trans key.symm)⟩
