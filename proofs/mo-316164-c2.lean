import OMAStatements.S_mo_316164_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_316164_c2

private theorem semicircle {I : Type} (u : I → ℝ) (h : positive u) :
    clears u ↔ ∀ i, u i < 2 := by
  constructor
  · intro c i
    have l := h i
    have mid := c i (u i / 2) (by linarith) (by linarith)
    nlinarith [sq_nonneg (u i - 2)]
  · intro bound i x _ _
    have l := h i
    have r := bound i
    nlinarith [sq_nonneg (2*x - u i)]

theorem OMA.solution : type_of% @OMA.S_mo_316164_c2.main := by
  intro I _ _ s
  constructor
  · intro u p
    exact ⟨fun _ => 1, u, fun _ => zero_lt_one, p, by funext i; simp [gap]⟩
  intro r b hr hb
  have pos : positive (gap s r b) := fun i => div_pos (hb i) (mul_pos (hr i) (hr (s i)))
  refine ⟨Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty, ?_, ?_⟩
  · intro R B hR _
    constructor
    · rintro ⟨u,hu,e⟩
      funext i
      unfold gap
      rw [(e i).1, (e (s i)).1, (e i).2]
      have a := hu i
      have d := hu (s i)
      have x := hr i
      have y := hr (s i)
      field_simp
    · intro eq
      refine ⟨fun i => R i / r i, fun i => div_pos (hR i) (hr i), ?_⟩
      intro i
      have x := hr i
      have y := hr (s i)
      have a := hR i
      have d := hR (s i)
      have q := congrFun eq i
      unfold gap at q
      constructor
      · exact (div_mul_cancel₀ _ x.ne').symm
      · field_simp at q ⊢
        nlinarith
  · intro t ht
    have scale : gap s (fun i => t * r i) b = (fun i => gap s r b i / t^2) := by
      funext i
      unfold gap
      have x := hr i
      have y := hr (s i)
      field_simp
    rw [scale, semicircle _ (fun i => div_pos (pos i) (pow_pos ht 2))]
    exact forall_congr' (fun _ => div_lt_iff₀ (pow_pos ht 2))
