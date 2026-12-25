import OMAStatements.S_mo_407338
import Mathlib

namespace OMA_H_S
open OMA.S_mo_407338

lemma ut (p q : Fin 3 → ℝ) (hp : onSphere p) (hq : onSphere q) (h : (dot3 p q)^2 < 1) :
    isUnitTangent p (outwardTangent p q) := by
  have s0 : 0 < Real.sqrt (1 - (dot3 p q)^2) := Real.sqrt_pos.mpr (by linarith)
  have s2 : Real.sqrt (1 - (dot3 p q)^2)^2 = 1 - (dot3 p q)^2 := Real.sq_sqrt (by linarith)
  unfold onSphere at hp hq
  unfold isUnitTangent outwardTangent
  dsimp only
  generalize hs : Real.sqrt (1 - (dot3 p q)^2) = s at *
  generalize hc : dot3 p q = c at *
  simp only [dot3, Fin.sum_univ_three] at hp hq hc ⊢
  constructor
  · field_simp
    linear_combination hc - c * hp
  · field_simp
    linear_combination hq - 2 * c * hc + c^2 * hp - s2

lemma r3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma r30 : Real.sqrt 3 ≠ 0 := by positivity

lemma tetS (a : Fin 4) : onSphere (tetVert a) := by
  have h := r3
  have h0 := r30
  fin_cases a <;> simp [onSphere, dot3, tetVert, Fin.sum_univ_three] <;> field_simp <;> linarith

lemma tetD (a b : Fin 4) (hab : a ≠ b) : dot3 (tetVert a) (tetVert b) = -1/3 := by
  have h := r3
  have h0 := r30
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | (simp [dot3, tetVert, Fin.sum_univ_three] <;> field_simp <;> linarith)

lemma cubeS (v : Fin 3 → Bool) : onSphere (cubeVert v) := by
  have h : ∀ k, cubeVert v k * cubeVert v k = 1/3 := by
    intro k
    unfold cubeVert
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    split <;> norm_num
  unfold onSphere dot3
  simp only [h, Fin.sum_univ_three]; norm_num

lemma cubeD (v : Fin 3 → Bool) (c : Fin 3) :
    dot3 (cubeVert v) (cubeVert (cubeNeighbor v c)) = 1/3 := by
  have h : ∀ k, cubeVert v k * cubeVert (cubeNeighbor v c) k = if k = c then -(1/3) else 1/3 := by
    intro k
    unfold cubeVert cubeNeighbor
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    by_cases hk : k = c
    · simp only [hk, if_true]
      cases v c <;> norm_num
    · simp only [hk, if_false]
      cases v k <;> norm_num
  unfold dot3
  simp only [h, Fin.sum_univ_three]
  fin_cases c <;> simp <;> norm_num

end OMA_H_S

open OMA.S_mo_407338 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_407338.main := by
  have h3 := r3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p u ⟨_, h, hs⟩
    rw [Fin.sum_univ_one] at hs
    have := (h 0).2
    rw [hs] at this
    simp [dot3] at this
  · rintro p u ⟨_, h, hs⟩
    rw [Fin.sum_univ_two] at hs
    have e : u 1 = -u 0 := eq_neg_of_add_eq_zero_right hs
    have := (h 0).2
    rw [e]
    simp only [dot3, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at this ⊢
    rw [this]
  · rintro p u ⟨_, h, hs⟩
    rw [Fin.sum_univ_three] at hs
    have a := (h 0).2
    have b := (h 1).2
    have c := (h 2).2
    have e : ∀ k, u 2 k = -(u 0 k) - u 1 k := by
      intro k
      have := congrFun hs k
      simp at this
      linarith
    simp only [dot3, Fin.sum_univ_three, e] at a b c ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2 : ℝ) * c - (1/2 : ℝ) * a - (1/2 : ℝ) * b
    · linear_combination (1/2 : ℝ) * a - (1/2 : ℝ) * b - (1/2 : ℝ) * c
    · linear_combination (1/2 : ℝ) * b - (1/2 : ℝ) * a - (1/2 : ℝ) * c
  · have d : geoDist northPole southPole = Real.pi := by
      simp [geoDist, dot3, northPole, southPole, Fin.sum_univ_three]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by rw [d]⟩
    all_goals first
      | (simp [onSphere, dot3, northPole, southPole, Fin.sum_univ_three]; done)
      | (intro i; fin_cases i <;> simp [isUnitTangent, eqTangents, dot3, northPole, southPole, Fin.sum_univ_three])
      | (funext k; fin_cases k <;> simp [eqTangents, Fin.sum_univ_two])
  · have d : geoDist northPole southPole = Real.pi := by
      simp [geoDist, dot3, northPole, southPole, Fin.sum_univ_three]
    have t : ∀ p : Fin 3 → ℝ, p 0 = 0 → p 1 = 0 → ∀ i, isUnitTangent p (thetaTangents i) := by
      intro p p0 p1 i
      fin_cases i <;> simp [isUnitTangent, thetaTangents, dot3, Fin.sum_univ_three, p0, p1] <;> nlinarith
    have s : ∑ i, thetaTangents i = 0 := by
      funext k
      fin_cases k <;> simp [thetaTangents, Fin.sum_univ_three] <;> ring
    refine ⟨⟨?_, t _ (by simp [northPole]) (by simp [northPole]), s⟩,
      ⟨?_, t _ (by simp [southPole]) (by simp [southPole]), s⟩, by rw [d]⟩
    all_goals simp [onSphere, dot3, northPole, southPole, Fin.sum_univ_three]
  · have l1 : Real.pi / 2 < Real.arccos (-1/3) := by
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
    have l2 : Real.arccos (-1/3) < 2 * Real.pi / 3 := by
      have e : Real.arccos (-(1/2)) = 2 * Real.pi / 3 := by
        rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
          (by linarith [Real.pi_pos])]
        ring
      rw [← e]
      exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
    refine ⟨tetS, ?_, ?_, by linarith, by linarith⟩
    · intro a b h
      unfold geoDist
      rw [tetD a b h]
    · intro a
      refine ⟨fun b hb => ut _ _ (tetS a) (tetS b) (by rw [tetD a b hb.symm]; norm_num), ?_⟩
      have z : ∀ k, ∑ b, tetVert b k = 0 := by
        intro k
        fin_cases k <;> simp [tetVert, Fin.sum_univ_four] <;> ring
      funext k
      rw [Finset.sum_apply]
      have e : ∀ b ∈ Finset.univ.erase a, outwardTangent (tetVert a) (tetVert b) k =
          (tetVert b k - (-1/3) * tetVert a k) / Real.sqrt (1 - (-1/3 : ℝ)^2) := by
        intro b hb
        unfold outwardTangent
        rw [tetD a b (Finset.ne_of_mem_erase hb).symm]
      rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_erase_eq_sub (Finset.mem_univ a), z, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
      left
      ring
  · have l1 : Real.arccos (1/3) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
    have l2 : Real.pi / 3 < Real.arccos (1/3) := by
      have e : Real.arccos (1/2) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [← e]
      exact Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
    have n : Real.arccos (-1/3) = Real.pi - Real.arccos (1/3) := by
      rw [neg_div, Real.arccos_neg]
    refine ⟨cubeS, ?_, ?_, by linarith, by linarith, by rw [n]; ring⟩
    · intro v c
      unfold geoDist
      rw [cubeD]
    · intro v
      refine ⟨cubeS v, fun c => ut _ _ (cubeS _) (cubeS _) (by rw [cubeD]; norm_num), ?_⟩
      funext k
      rw [Finset.sum_apply]
      unfold outwardTangent
      simp only [cubeD, Pi.zero_apply]
      rw [← Finset.sum_div]
      have : ∑ c : Fin 3, (cubeVert (cubeNeighbor v c) k - 1/3 * cubeVert v k) = 0 := by
        have e : ∀ c, cubeVert (cubeNeighbor v c) k = if k = c then -(cubeVert v k) else cubeVert v k := by
          intro c
          unfold cubeVert cubeNeighbor
          by_cases hk : k = c
          · simp only [hk, if_true]
            cases v c <;> simp [neg_div]
          · simp only [hk, if_false]
        simp only [Fin.sum_univ_three, e]
        fin_cases k <;> simp <;> ring
      rw [this, zero_div]
  · intro V E F₂ F₃ F₄ F₅ F h1 h2 h4
    have h1' : V + (F₂ + F₃ + F₄ + F₅) = E + 2 := h1
    have k : 4 * F₂ + 3 * F₃ + 2 * F₄ + F₅ = 12 := by omega
    refine ⟨k, ?_, ?_, ?_, ?_⟩
    · have : (4:ℝ) * F₂ + 3 * F₃ + 2 * F₄ + F₅ = 12 := by exact_mod_cast k
      linear_combination (Real.pi / 3) * this
    · show F₂ + F₃ + F₄ + F₅ ≤ 12
      omega
    · omega
    · omega
