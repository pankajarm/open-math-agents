import OMAStatements.S_mo_332406
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_332406

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

def ee (n : ℕ) (i : Fin n) : Space n := fun j => if i = j then 1 else 0

noncomputable def cv (n : ℕ) (p : Fin n × Bool) : Space n := sg p.2 • ee n p.1

def L1 (n : ℕ) : Set (Space n) := {x | ∑ k, |x k| ≤ 1}

theorem L1_convex (n : ℕ) : Convex ℝ (L1 n) := by
  intro x hx y hy a b ha hb hab
  simp only [L1, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  calc ∑ k, |a * x k + b * y k| ≤ ∑ k, (a * |x k| + b * |y k|) := Finset.sum_le_sum (fun k _ => by
        calc _ ≤ |a * x k| + |b * y k| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ = a * ∑ k, |x k| + b * ∑ k, |y k| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

theorem cv_apply (n : ℕ) (i : Fin n) (b : Bool) (k : Fin n) :
    cv n (i, b) k = if i = k then sg b else 0 := by
  simp [cv, ee]

theorem cv_mem (n : ℕ) (p : Fin n × Bool) : cv n p ∈ L1 n := by
  obtain ⟨i, b⟩ := p
  have h : ∀ k, |cv n (i, b) k| = if i = k then 1 else 0 := by
    intro k; rw [cv_apply]; split_ifs <;> cases b <;> simp [sg]
  simp only [L1, Set.mem_ofPred_eq, h, Finset.sum_ite_eq, Finset.mem_univ, if_true, le_refl]

theorem sg_le_abs (b : Bool) (t : ℝ) : sg b * t ≤ |t| := by
  cases b <;> simp [sg] <;> [exact neg_le_abs t; exact le_abs_self t]

theorem bound (n : ℕ) (y : Space n) (hy : y ∈ L1 n) (i : Fin n) (b : Bool) : sg b * y i ≤ 1 := by
  have h1 := sg_le_abs b (y i)
  have h2 : |y i| ≤ ∑ k, |y k| :=
    Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  simp only [L1, Set.mem_ofPred_eq] at hy
  linarith

theorem key (n : ℕ) (y : Space n) (hy : y ∈ L1 n) (i : Fin n) (b : Bool)
    (h : 1 ≤ sg b * y i) : y = cv n (i, b) := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun k => |y k|) (Finset.mem_univ i)
  have habs := sg_le_abs b (y i)
  have hnn : ∀ k ∈ Finset.univ.erase i, 0 ≤ |y k| := fun _ _ => abs_nonneg _
  simp only [L1, Set.mem_ofPred_eq] at hy
  have hz : ∑ k ∈ Finset.univ.erase i, |y k| = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn)
  have hle : |y i| ≤ 1 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
  funext k
  rw [cv_apply]
  by_cases hk : i = k
  · subst hk
    simp only [if_true]
    have := abs_le.mp hle
    cases b <;> simp [sg] at h ⊢ <;> linarith
  · rw [if_neg hk]
    exact abs_eq_zero.mp (hz k (by simp [Ne.symm hk]))

theorem hull_sub (n : ℕ) : convexHull ℝ (Set.range (cv n)) ⊆ L1 n :=
  convexHull_min (by rintro _ ⟨q, rfl⟩; exact cv_mem n q) (L1_convex n)

theorem cv_ext (n : ℕ) (p : Fin n × Bool) :
    cv n p ∈ (convexHull ℝ (Set.range (cv n))).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull _ _ ⟨p, rfl⟩, ?_⟩
  rintro x₁ h₁ x₂ h₂ ⟨a, c, ha, hc, hac, hx⟩
  obtain ⟨i, b⟩ := p
  have hi := congrFun hx i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cv_apply, if_true] at hi
  have hs2 : sg b * sg b = 1 := by cases b <;> simp [sg]
  have e : a * (sg b * x₁ i) + c * (sg b * x₂ i) = 1 := by
    linear_combination (sg b) * hi + hs2
  have b1 := bound n x₁ (hull_sub n h₁) i b
  have b2 := bound n x₂ (hull_sub n h₂) i b
  have k1 : 1 ≤ sg b * x₁ i := by nlinarith
  have k2 : 1 ≤ sg b * x₂ i := by nlinarith
  exact ⟨key n x₁ (hull_sub n h₁) i b k1, key n x₂ (hull_sub n h₂) i b k2⟩

end OMA.S_mo_332406

open OMA.S_mo_332406 in
theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro n hn
  refine ⟨cv n, cv n, ?_⟩
  intro P₁ P₂ E
  have hEsub : ∀ p, cv n p ∈ E := fun p => ⟨cv_ext n p, cv_ext n p⟩
  refine ⟨subset_rfl, ⟨_, hEsub (⟨0, by omega⟩, true)⟩, ?_⟩
  intro k a b hE
  have hvE : ∀ p, cv n p ∈ convexHull ℝ E := fun p => subset_convexHull _ _ (hEsub p)
  have hEL : convexHull ℝ E ⊆ L1 n :=
    convexHull_min (fun x hx => hull_sub n (extremePoints_subset hx.1)) (L1_convex n)
  rw [hE] at hvE hEL
  have hav : ∀ j i bb, sg bb * a j (ee n i) ≤ b j := by
    intro j i bb
    have := hvE (i, bb) j
    simpa [cv, map_smul] using this
  let g : Fin k → (Fin n → Bool) := fun j i => decide (0 < a j (ee n i))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : Function.Surjective g := by
    intro σ
    let pσ : Space n := fun i => sg (σ i) / ((n : ℝ) - 1)
    have hout : pσ ∉ L1 n := by
      have habs : ∀ i, |pσ i| = 1 / ((n : ℝ) - 1) := by
        intro i
        have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        simp only [pσ, abs_div, abs_of_pos hpos]
        cases σ i <;> simp [sg]
      simp only [L1, Set.mem_ofPred_eq, habs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, not_le]
      rw [mul_one_div, lt_div_iff₀ (by linarith)]
      linarith
    have hnot : ¬ ∀ j, a j pσ ≤ b j := fun h => hout (hEL h)
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine ⟨j, ?_⟩
    have hexp : a j pσ = (∑ i, sg (σ i) * a j (ee n i)) / ((n : ℝ) - 1) := by
      rw [LinearMap.pi_apply_eq_sum_univ (a j) pσ, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [pσ, smul_eq_mul]
      unfold ee
      ring
    funext i
    by_contra hne
    have hfail : sg (σ i) * a j (ee n i) ≤ 0 := by
      cases hσ : σ i <;> simp [g, hσ, sg] at hne ⊢ <;> linarith
    have hsum : ∑ k', sg (σ k') * a j (ee n k') ≤ ((n : ℝ) - 1) * b j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hh : ∑ k' ∈ Finset.univ.erase i, sg (σ k') * a j (ee n k') ≤
          ∑ k' ∈ Finset.univ.erase i, b j :=
        Finset.sum_le_sum (fun k' _ => hav j k' (σ k'))
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hh
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc] at hh
      linarith
    have : a j pσ ≤ b j := by
      rw [hexp, div_le_iff₀ (by linarith)]
      linarith
    linarith
  have := Fintype.card_le_of_surjective g hg
  simpa [Fintype.card_fun, Fintype.card_bool] using this
