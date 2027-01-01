import OMAStatements.S_mo_135339_c2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_135339_c2

private lemma singularUnique {k : ℕ} {a : V k} (ha : Function.Injective a)
    {x z : ℂ} (h : x ≠ 0 ∨ z ≠ 0) (j : Fin k) (hj : x - a j * z = 0) :
    z ≠ 0 ∧ ∀ i, i ≠ j → x - a i * z ≠ 0 := by
  have hz : z ≠ 0 := by
    intro e
    rw [e, mul_zero, sub_zero] at hj
    exact h.elim (fun hx => hx hj) (fun hn => hn e)
  refine ⟨hz, ?_⟩
  intro i hi he
  exact hi (ha (mul_right_cancel₀ hz ((sub_eq_zero.mp he).symm.trans (sub_eq_zero.mp hj))))

private lemma injLeft {k : ℕ} {a : V k} (ha : Function.Injective a)
    (x y z : ℂ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    Function.Injective (left a x y z) := by
  intro c d he
  have h₁ : (fun i => -y * c i) = (fun i => -y * d i) := congrArg Prod.fst he
  have h₂ : (fun i => (x - a i * z) * c i) = (fun i => (x - a i * z) * d i) :=
    congrArg (fun w : W k => w.2.1) he
  have h₃ : z * ∑ i, c i = z * ∑ i, d i := congrArg (fun w : W k => w.2.2.2) he
  funext j
  by_cases hy : y = 0
  · by_cases hj : x - a j * z = 0
    · have hxz : x ≠ 0 ∨ z ≠ 0 := by
        rcases h with h | h | h
        · exact Or.inl h
        · exact False.elim (h hy)
        · exact Or.inr h
      obtain ⟨hz, uniq⟩ := singularUnique ha hxz j hj
      have hzsum : (∑ i, (c i - d i)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact mul_left_cancel₀ hz h₃
      rw [Finset.sum_eq_single j] at hzsum
      · exact sub_eq_zero.mp hzsum
      · intro i _ hi
        exact sub_eq_zero.mpr (mul_left_cancel₀ (uniq i hi) (congrFun h₂ i))
      · simp
    · exact mul_left_cancel₀ hj (congrFun h₂ j)
  · exact mul_left_cancel₀ (neg_ne_zero.mpr hy) (congrFun h₁ j)

private lemma surjRight {k : ℕ} {a : V k} (ha : Function.Injective a)
    (x y z : ℂ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    Function.Surjective (right a x y z) := by
  intro t
  by_cases hy : y = 0
  · by_cases hd : ∃ j, x - a j * z = 0
    · obtain ⟨j,hj⟩ := hd
      have hxz : x ≠ 0 ∨ z ≠ 0 := by
        rcases h with h | h | h
        · exact Or.inl h
        · exact False.elim (h hy)
        · exact Or.inr h
      obtain ⟨hz, uniq⟩ := singularUnique ha hxz j hj
      refine ⟨((fun i => (t i - t j) / (x - a i * z)), 0, t j / z, 0), ?_⟩
      funext i
      by_cases hi : i = j
      · subst i
        simp [right, mul_div_cancel₀ _ hz]
      · simp [right, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ (uniq i hi)]
    · refine ⟨((fun i => t i / (x - a i * z)), 0, 0, 0), ?_⟩
      funext i
      have hn : x - a i * z ≠ 0 := fun he => hd ⟨i, he⟩
      simp [right, mul_div_cancel₀ _ hn]
  · refine ⟨(0, (fun i => t i / y), 0, 0), ?_⟩
    funext i
    simp [right, mul_div_cancel₀ _ hy]

theorem OMA.solution : type_of% @OMA.S_mo_135339_c2.main := by
  intro k
  constructor
  · intro B h
    have hb := LinearMap.finrank_le_finrank_of_injective h
    simp [W, V, Module.finrank_prod, Module.finrank_pi] at hb
    omega
  · intro a ha hk
    constructor
    · intro x y z h
      refine ⟨?_, injLeft ha x y z h, surjRight ha x y z h⟩
      intro c
      funext i
      simp only [left, right, Pi.zero_apply]
      ring
    · rintro ⟨u, v, b, c⟩ h
      have hv (i : Fin k) : v i = 0 := by
        simpa [right] using congrFun (h 0 1 0) i
      have hu (i : Fin k) : u i + c = 0 := by
        simpa [right] using congrFun (h 1 0 0) i
      have hb (i : Fin k) : a i * c + b = 0 := by
        have ht : -(a i) * u i + b = 0 := by
          simpa [right] using congrFun (h 0 0 1) i
        linear_combination ht + a i * hu i
      let i : Fin k := ⟨0, by omega⟩
      let j : Fin k := ⟨1, by omega⟩
      have hij : a i ≠ a j := fun he => (by simpa [i, j] using congrArg Fin.val (ha he))
      have he : (a i - a j) * c = 0 := by linear_combination hb i - hb j
      have hc := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hij)
      have hb0 : b = 0 := by simpa [hc] using hb i
      have hu0 : u = 0 := by
        funext l
        simpa [hc] using hu l
      have hv0 : v = 0 := funext hv
      rw [hc, hb0, hu0, hv0]
      rfl
