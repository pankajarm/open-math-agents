import OMAStatements.S_mo_244041
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_244041

theorem det_ok (k : ℤ) : ∀ i, det2 (ray k i) (ray k (i+1)) = 1 := by
  intro i
  fin_cases i <;> simp [det2, ray]

theorem cover_ok (k : ℤ) : ∀ x y : ℝ, ∃ (i : Fin 4) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧
    x = u * (ray k i).1 + v * (ray k (i+1)).1 ∧
    y = u * (ray k i).2 + v * (ray k (i+1)).2 := by
  intro x y
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · exact ⟨0, x, y, hx, hy, by simp [ray], by simp [ray]⟩
    · refine ⟨3, -y, x, by linarith, hx, ?_, ?_⟩
      · have : (3 : Fin 4) + 1 = 0 := rfl
        rw [this]; simp [ray]
      · have : (3 : Fin 4) + 1 = 0 := rfl
        rw [this]; simp [ray]
  · rcases le_total 0 (y + x * k) with h | h
    · refine ⟨1, y + x * k, -x, h, by linarith, ?_, ?_⟩
      · have : (1 : Fin 4) + 1 = 2 := rfl
        rw [this]; simp [ray]
      · have : (1 : Fin 4) + 1 = 2 := rfl
        rw [this]; simp [ray]
    · refine ⟨2, -x, -(x * k) - y, by linarith, by linarith, ?_, ?_⟩
      · have : (2 : Fin 4) + 1 = 3 := rfl
        rw [this]; simp [ray]
      · have : (2 : Fin 4) + 1 = 3 := rfl
        rw [this]; simp [ray]

theorem weak_ok (k : ℤ) : weakData k = ({(0,0)},1) := by
  unfold weakData
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h3 := h 3 (by decide)
    simp [pair, ray] at h0 h3
    exact ⟨h0, h3⟩
  · rintro ⟨rfl, rfl⟩ i _
    simp [pair]

theorem inter_iff (k : ℤ) (J : Fin 4 → ℤ) : intersects k J ↔ J = ![1,-k,1,0] := by
  constructor
  · rintro ⟨h0, h2, h3, hm⟩
    have h := hm (0,1)
    simp [Fin.sum_univ_four, pair, ray, h2, h3] at h
    funext i
    fin_cases i
    · simpa using h0
    · simp; linarith
    · simpa using h2
    · simpa using h3
  · rintro rfl
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro m
    simp [Fin.sum_univ_four, pair, ray]
    ring

theorem nonneg_sum (n : ℕ) (m : Fin n → ℕ) : 0 ≤ (∑ i, (m i : ℤ)) :=
  Finset.sum_nonneg (fun i _ => by positivity)

theorem final_ok : ¬ ∃ rule : (Set L × ℤ) → ℤ,
    ∀ (k : ℤ), 0 < k → ∀ J, intersects k J → rule (weakData k) = J 1 := by
  rintro ⟨rule, h⟩
  have h1 := h 1 one_pos _ ((inter_iff 1 _).2 rfl)
  have h2 := h 2 two_pos _ ((inter_iff 2 _).2 rfl)
  rw [weak_ok] at h1 h2
  simp at h1 h2
  omega

end OMA.S_mo_244041

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  refine ⟨fun k => ⟨OMA.S_mo_244041.det_ok k, OMA.S_mo_244041.cover_ok k,
    OMA.S_mo_244041.weak_ok k, OMA.S_mo_244041.inter_iff k, ?_⟩, OMA.S_mo_244041.final_ok⟩
  intro J hJ hk n m heq
  rw [(OMA.S_mo_244041.inter_iff k J).1 hJ] at heq
  have := OMA.S_mo_244041.nonneg_sum n m
  simp at heq
  omega
