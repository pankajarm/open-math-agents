import OMAStatements.S_mo_464562
import Mathlib
-- Credit: @pankajarm

/-- Monomial matrix of the evaluation map. -/
def evMat464562 {k : Type} [Field k] (a b m : ℕ) (pts : Fin m → (k × k) × (k × k)) :
    Matrix (Fin m) (Fin (a + 1) × Fin (b + 1)) k :=
  fun r p => (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
    (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val

theorem evMat464562_eq {k : Type} [Field k] (a b m : ℕ) (pts : Fin m → (k × k) × (k × k))
    (c : Fin (a + 1) × Fin (b + 1) → k) :
    (fun r => ∑ p : Fin (a + 1) × Fin (b + 1),
          c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val) =
      (evMat464562 a b m pts).mulVecLin c := by
  funext r
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evMat464562]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_464562.main := by
  intro k _ a b
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro pts
    have hf : (fun (c : Fin (a + 1) × Fin (b + 1) → k) r => ∑ p : Fin (a + 1) × Fin (b + 1),
          c p * (pts r).1.1 ^ (a - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (b - p.2.val) * (pts r).2.2 ^ p.2.val) =
        ⇑(evMat464562 a b _ pts).mulVecLin := funext fun c => evMat464562_eq a b _ pts c
    rw [hf]
    have hdim : Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) =
        Module.finrank k (Fin ((a + 1) * (b + 1)) → k) := by
      simp [Module.finrank_fintype_fun_eq_card]
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim,
      injective_iff_map_eq_zero]
    simp only [evMat464562_eq]
  · intro m hm pts
    have hlt : Module.finrank k (Fin m → k) <
        Module.finrank k (Fin (a + 1) × Fin (b + 1) → k) := by
      simp [Module.finrank_fintype_fun_eq_card]; exact hm
    have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := (evMat464562 a b m pts).mulVecLin) hlt
    obtain ⟨c, hc, hne⟩ := (Submodule.ne_bot_iff _).mp hk
    refine ⟨c, hne, ?_⟩
    rw [evMat464562_eq]; exact hc
  · rintro rfl rfl pts
    have key : ∀ (c : Fin (1 + 1) × Fin (0 + 1) → k) (r : Fin 2),
        ∑ p : Fin (1 + 1) × Fin (0 + 1),
          c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val =
        c (0, 0) * (pts r).1.1 + c (1, 0) * (pts r).1.2 := by
      intro c r
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hz : ∀ c : Fin (1 + 1) × Fin (0 + 1) → k, c = 0 ↔ c (0, 0) = 0 ∧ c (1, 0) = 0 := by
      intro c
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1⟩
        funext p
        obtain ⟨i, j⟩ := p
        fin_cases i <;> fin_cases j <;> simpa
    set x0 := (pts 0).1.1
    set x1 := (pts 0).1.2
    set y0 := (pts 1).1.1
    set y1 := (pts 1).1.2
    have hev : ∀ c : Fin (1 + 1) × Fin (0 + 1) → k,
        ((fun r => ∑ p : Fin (1 + 1) × Fin (0 + 1),
          c p * (pts r).1.1 ^ (1 - p.1.val) * (pts r).1.2 ^ p.1.val *
            (pts r).2.1 ^ (0 - p.2.val) * (pts r).2.2 ^ p.2.val) = 0) ↔
          (c (0, 0) * x0 + c (1, 0) * x1 = 0 ∧ c (0, 0) * y0 + c (1, 0) * y1 = 0) := by
      intro c
      rw [funext_iff, Fin.forall_fin_two]
      simp only [key, Pi.zero_apply]
      rfl
    simp only [hev, hz]
    constructor
    · intro h hD
      by_cases hx : x0 = 0 ∧ x1 = 0
      · by_cases hy : y0 = 0 ∧ y1 = 0
        · have := h (fun _ => 1) (by simp [hx.1, hx.2, hy.1, hy.2])
          simp at this
        · have := h (fun p => if p.1 = 0 then y1 else -y0)
            (by simp [hx.1, hx.2]; ring)
          simp at this
          tauto
      · have := h (fun p => if p.1 = 0 then x1 else -x0)
          (by simp; constructor <;> first | linear_combination | linear_combination (-1 : k) * hD)
        simp at this
        tauto
    · intro hD c ⟨e1, e2⟩
      constructor
      · have : c (0, 0) * (x0 * y1 - x1 * y0) = 0 := by
          linear_combination y1 * e1 - x1 * e2
        simpa [hD] using this
      · have : c (1, 0) * (x0 * y1 - x1 * y0) = 0 := by
          linear_combination -y0 * e1 + x0 * e2
        simpa [hD] using this
