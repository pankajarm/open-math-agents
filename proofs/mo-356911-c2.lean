import OMAStatements.S_mo_356911_c2
import Mathlib

namespace W4fMo356911

open OMA.S_mo_356911_c2 Matrix

theorem lagr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Cot n × Cot m) :
    p ∈ L A ↔ ∀ q ∈ L A, omega p.1 q.1 - omega p.2 q.2 = 0 := by
  obtain ⟨⟨x, ξ⟩, ⟨y, η⟩⟩ := p
  have adj : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ), a ⬝ᵥ Aᵀ *ᵥ b = A *ᵥ a ⬝ᵥ b := by
    intro a b
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  constructor
  · rintro ⟨h1, h2⟩ ⟨⟨x', ξ'⟩, ⟨y', η'⟩⟩ ⟨h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    simp only [omega, adj]; ring
  · intro h
    have key : ∀ (x' : Fin n → ℝ) (η' : Fin m → ℝ),
        A *ᵥ x ⬝ᵥ η' - x' ⬝ᵥ ξ - (y ⬝ᵥ η' - x' ⬝ᵥ Aᵀ *ᵥ η) = 0 := by
      intro x' η'
      have := h ((x', Aᵀ *ᵥ η'), (A *ᵥ x', η')) ⟨rfl, rfl⟩
      simp only [omega, adj] at this
      rw [adj]; exact this
    constructor
    · refine dotProduct_eq _ _ fun w => ?_
      have := key 0 w
      simp only [zero_dotProduct] at this
      change y ⬝ᵥ w = A *ᵥ x ⬝ᵥ w
      linarith
    · refine dotProduct_eq _ _ fun w => ?_
      have := key w 0
      simp only [dotProduct_zero] at this
      change ξ ⬝ᵥ w = Aᵀ *ᵥ η ⬝ᵥ w
      rw [dotProduct_comm, dotProduct_comm _ w]
      linarith

theorem integral_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ i j, ∃ a : ℤ, A i j = a) ↔ ∃ N : Matrix (Fin m) (Fin n) ℤ, A = N.map (fun a : ℤ => (a : ℝ)) := by
  constructor
  · intro h
    choose N hN using h
    exact ⟨of N, by ext i j; exact hN i j⟩
  · rintro ⟨N, rfl⟩ i j
    exact ⟨N i j, rfl⟩

end W4fMo356911

open W4fMo356911 OMA.S_mo_356911_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_356911_c2.main := by
  refine ⟨fun n m A p => lagr A p, fun n => ?_, fun n m k A B => ⟨?_, ?_⟩, fun n m A A' h => ?_,
    fun n m A => ⟨?_, ?_⟩⟩
  · ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
    simp only [L, transpose_one, one_mulVec, Set.mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  · funext z
    have : (B * A).map (fun a : ℝ => (a : ℂ)) =
        B.map (fun a : ℝ => (a : ℂ)) * A.map (fun a : ℝ => (a : ℂ)) := by
      ext i j; simp [Matrix.mul_apply]
    simp only [cx, Function.comp, this, mulVec_mulVec]
  · ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
    simp only [L, transpose_mul, Set.mem_ofPred_eq, ← mulVec_mulVec]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(A *ᵥ x, Bᵀ *ᵥ η), ⟨rfl, h2⟩, h1, rfl⟩
    · rintro ⟨⟨b, β⟩, ⟨h1, h2⟩, h3, h4⟩
      simp only at h1 h2 h3 h4
      subst h1 h4
      exact ⟨h3, h2⟩
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    have : (((Pi.single j 1, 0), (A *ᵥ Pi.single j 1, 0)) : Cot n × Cot m) ∈ L A :=
      ⟨rfl, by simp⟩
    rw [h] at this
    exact this.1
  · rw [← integral_iff]
    constructor
    · intro h i j
      obtain ⟨w, hw⟩ := h (Pi.single j 1)
      refine ⟨w i, ?_⟩
      have := congrFun hw i
      simp only [cx, mulVec, dotProduct, map_apply] at this
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at this
      rw [Pi.single_eq_same, Int.cast_one, mul_one, mul_comm] at this
      have := mul_left_cancel₀ Complex.I_ne_zero this
      exact_mod_cast this
    · intro h u
      choose N hN using h
      refine ⟨fun i => ∑ j, N i j * u j, ?_⟩
      funext i
      simp only [cx, mulVec, dotProduct, map_apply, hN]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← integral_iff]
    constructor
    · intro h i j
      obtain ⟨u, -, hu⟩ := h (Pi.single i 1)
      refine ⟨u j, ?_⟩
      have := congrFun hu j
      simp only [mulVec, dotProduct, transpose_apply] at this
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)] at this
      rw [Pi.single_eq_same, Int.cast_one, mul_one] at this
      exact this.symm
    · intro h w
      choose N hN using h
      refine ⟨fun j => ∑ i, N i j * w i, by simp, ?_⟩
      funext j
      simp only [mulVec, dotProduct, transpose_apply, hN]
      push_cast
      rfl
