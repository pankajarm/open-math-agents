import OMAStatements.S_mo_280014_c2
import Mathlib

open Cardinal OMA.S_mo_280014_c2

namespace W4b280014

theorem general (S : Type) (L : Set (Set S))
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Subsingleton)
    (big : ∀ A ∈ L, #L ≤ #A) : ∃ M : Set S, IsMinimalTransversal L M := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq L
  have small (a : L) : #{b : L // r b a} < #L := by
    exact Cardinal.card_typein_lt a hr
  -- a point of `a` avoiding all earlier members of `L`
  have pick (a : L) : ∃ p ∈ a.1, ∀ b : L, r b a → p ∉ b.1 := by
    by_contra h
    push_neg at h
    choose g hg1 hg2 using h
    have : #a.1 ≤ #{b : L // r b a} := by
      apply Cardinal.mk_le_of_injective (f := fun p : a.1 => ⟨g p.1 p.2, hg1 p.1 p.2⟩)
      intro p q hpq
      have e : g p.1 p.2 = g q.1 q.2 := congrArg Subtype.val hpq
      have ne : a.1 ≠ (g p.1 p.2).1 := by
        intro h
        have h' : a = g p.1 p.2 := Subtype.ext h
        have := hg1 p.1 p.2
        rw [← h'] at this
        exact irrefl _ this
      exact Subtype.ext (lin _ a.2 _ (g p.1 p.2).2 ne ⟨p.2, hg2 p.1 p.2⟩
        ⟨q.2, by rw [e]; exact hg2 q.1 q.2⟩)
    exact absurd ((big _ a.2).trans this) (not_le.mpr (small a))
  choose p hp hav using pick
  -- recursively: `a` is active if no earlier active `b` has its point on `a`
  let act : L → Prop := wo.wf.fix fun a ih => ∀ b (h : r b a), ih b h → p b ∉ a.1
  have act_eq (a : L) : act a ↔ ∀ b, r b a → act b → p b ∉ a.1 := by
    have := wo.wf.fix_eq (fun a (ih : ∀ b, r b a → Prop) => ∀ b (h : r b a), ih b h → p b ∉ a.1) a
    exact iff_of_eq this
  refine ⟨{x | ∃ a, act a ∧ p a = x}, ?_, ?_⟩
  · intro A hA
    by_cases h : act ⟨A, hA⟩
    · exact ⟨_, hp ⟨A, hA⟩, _, h, rfl⟩
    · rw [act_eq] at h
      push_neg at h
      obtain ⟨b, _, hb, hm⟩ := h
      exact ⟨_, hm, b, hb, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    have key : a.1 ∩ {x | ∃ a, act a ∧ p a = x} = {p a} := by
      ext x
      constructor
      · rintro ⟨hx, b, hb, rfl⟩
        rcases trichotomous_of r b a with h | h | h
        · exact absurd hx ((act_eq a).mp ha b h hb)
        · rw [h]; rfl
        · exact absurd hx (hav b a h)
      · rintro rfl
        exact ⟨hp a, a, ha, rfl⟩
    refine ⟨a.1, a.2, key, ?_⟩
    rw [← Set.inter_diff_assoc, key, Set.diff_self]

theorem lin_lines (n : ℕ) : ∀ A ∈ lines n, ∀ B ∈ lines n, A ≠ B → (A ∩ B).Subsingleton := by
  have aux (p v q w x y : Fin n → ℝ) (hxy : x ≠ y)
      (hx : x ∈ Set.range fun t : ℝ => p + t • v) (hy : y ∈ Set.range fun t : ℝ => p + t • v) :
      (Set.range fun t : ℝ => p + t • v) = Set.range fun t : ℝ => x + t • (y - x) := by
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    have hst : t - s ≠ 0 := by
      intro h
      exact hxy (by rw [sub_eq_zero.mp h])
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u - s) / (t - s), ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    · rintro ⟨u, rfl⟩
      refine ⟨s + u * (t - s), ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  rintro _ ⟨p, v, _, rfl⟩ _ ⟨q, w, _, rfl⟩ hne x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  by_contra hxy
  exact hne ((aux p v q w x y hxy hx1 hy1).trans (aux q w p v x y hxy hx2 hy2).symm)

theorem big_lines (n : ℕ) : ∀ A ∈ lines n, #(lines n) ≤ #A := by
  rintro _ ⟨p, v, hv, rfl⟩
  have h1 : #(Set.range fun t : ℝ => p + t • v) = 𝔠 := by
    rw [Cardinal.mk_range_eq _ ?_, Cardinal.mk_real]
    intro s t h
    have h : p + s • v = p + t • v := h
    exact smul_left_injective ℝ hv (add_left_cancel h)
  rw [h1]
  have h2 : lines n ⊆ Set.range fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
      Set.range fun t : ℝ => x.1 + t • x.2 := by
    rintro _ ⟨p, v, _, rfl⟩
    exact ⟨(p, v), rfl⟩
  have h3 : #(Fin n → ℝ) ≤ 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_real]
    calc 𝔠 ^ #(Fin n) ≤ 𝔠 ^ ℵ₀ :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero (Cardinal.mk_le_aleph0)
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  calc #(lines n) ≤ _ := Cardinal.mk_le_mk_of_subset h2
    _ ≤ #((Fin n → ℝ) × (Fin n → ℝ)) := Cardinal.mk_range_le
    _ ≤ 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, ← Cardinal.continuum_mul_self]
      exact mul_le_mul' h3 h3

end W4b280014

theorem OMA.solution : type_of% @OMA.S_mo_280014_c2.main :=
  ⟨W4b280014.general, fun n => W4b280014.general _ _ (W4b280014.lin_lines n) (W4b280014.big_lines n)⟩
