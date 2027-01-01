import OMAStatements.S_mo_153595_c2
import Mathlib

namespace PA153595
open OMA.S_mo_153595_c2

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

lemma out_law {p : I → ℝ} {K : I → J → ℝ} (hp : IsLaw p) (hK : ∀ i, IsLaw (K i)) : IsLaw (out p K) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hK i).1 j), ?_⟩
  unfold out
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hK _).2, mul_one]
  exact hp.2

lemma le_out {p : I → ℝ} {K : I → J → ℝ} (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) (i : I) (j : J) :
    p i * K i j ≤ out p K j :=
  Finset.single_le_sum (f := fun i => p i * K i j) (fun i _ => mul_nonneg (hp i) (hK i j)) (Finset.mem_univ i)

lemma mi_eq {p : I → ℝ} {K : I → J → ℝ} (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) :
    mutualInfo p K = entropy (out p K) - condEntropy p K := by
  have h : ∀ i j, p i * (K i j * Real.log (K i j / out p K j)) =
      p i * (K i j * Real.log (K i j)) - p i * K i j * Real.log (out p K j) := by
    intro i j
    rcases (mul_nonneg (hp i) (hK i j)).eq_or_lt with h0 | h0
    · rw [← mul_assoc, ← mul_assoc, ← h0]; simp
    · have h1 : K i j ≠ 0 := fun h => by simp [h] at h0
      have h2 : out p K j ≠ 0 := (h0.trans_le (le_out hp hK i j)).ne'
      rw [Real.log_div h1 h2]; ring
  unfold mutualInfo condEntropy entropy
  simp_rw [Finset.mul_sum, h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => p i * K i j * Real.log (out p K j))]
  simp_rw [← Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  change _ - ∑ j, out p K j * _ = _
  ring

/-- Entropy of a mixture is at most the mean entropy plus the entropy of the weights. -/
lemma ent_mix {w : I → ℝ} {K : I → J → ℝ} (hw : IsLaw w) (hK : ∀ i, IsLaw (K i)) :
    entropy (out w K) ≤ entropy w + condEntropy w K := by
  have h : ∀ i j, w i * K i j * Real.log (w i) + w i * (K i j * Real.log (K i j)) ≤
      w i * K i j * Real.log (out w K j) := by
    intro i j
    rcases (mul_nonneg (hw.1 i) ((hK i).1 j)).eq_or_lt with h0 | h0
    · rw [← mul_assoc, ← h0]; simp
    · have h1 : K i j ≠ 0 := fun h => by simp [h] at h0
      have h2 : w i ≠ 0 := fun h => by simp [h] at h0
      have h3 := Real.log_le_log h0 (le_out hw.1 (fun i => (hK i).1) i j)
      rw [Real.log_mul h2 h1] at h3
      nlinarith [mul_le_mul_of_nonneg_left h3 h0.le]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h i j
  rw [Finset.sum_comm (f := fun i j => w i * K i j * Real.log (out w K j))] at hs
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (hK _).2, mul_one] at hs
  unfold condEntropy entropy
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  change _ ≤ ∑ j, out w K j * _ at hs
  linarith

lemma out_comp (p : I → ℝ) (W : I → J → ℝ) (K : J → L → ℝ) : out p (comp W K) = out (out p W) K := by
  ext l
  unfold comp out
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

lemma condEnt_out (p : I → ℝ) (W : I → J → ℝ) (K : J → L → ℝ) :
    condEntropy (out p W) K = ∑ i, p i * condEntropy (W i) K := by
  unfold condEntropy out
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- The erased version of a vector. -/
def er (l : ℝ) (p : I → ℝ) : Option I → ℝ := fun o => o.elim (1 - l) fun i => l * p i

lemma er_law {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) {p : I → ℝ} (hp : IsLaw p) : IsLaw (er l p) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i)
    · simpa [er] using h1
    · exact mul_nonneg h0 (hp.1 i)
  · rw [Fintype.sum_option]
    simp [er, ← Finset.mul_sum, hp.2]

lemma er_ent (l : ℝ) {p : I → ℝ} (hp : IsLaw p) :
    entropy (er l p) = (-((1 - l) * Real.log (1 - l)) - l * Real.log l) + l * entropy p := by
  have h : ∀ i, l * p i * Real.log (l * p i) = p i * (l * Real.log l) + l * (p i * Real.log (p i)) := by
    intro i
    by_cases h1 : l = 0
    · simp [h1]
    by_cases h2 : p i = 0
    · simp [h2]
    rw [Real.log_mul h1 h2]; ring
  unfold entropy
  rw [Fintype.sum_option]
  simp only [er, Option.elim]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2]
  ring

lemma out_er [DecidableEq I] (l : ℝ) {p : I → ℝ} (hp : IsLaw p) :
    out p (fun i => er l (Pi.single i 1)) = er l p := by
  ext o
  rcases o with _ | j
  · simp [out, er, ← Finset.sum_mul, hp.2]
  · simp [out, er, Pi.single_apply, mul_comm]

lemma single_law [DecidableEq I] (i : I) : IsLaw (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i <;> simp [h]

lemma single_ent [DecidableEq I] (i : I) : entropy (Pi.single i (1 : ℝ)) = 0 := by
  unfold entropy
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i <;> simp [h]

end PA153595

open OMA.S_mo_153595_c2 PA153595 in
theorem OMA.solution : type_of% @OMA.S_mo_153595_c2.main := by
  classical
  intro V X _ _ pV W hp hW
  have hX := out_law hp hW
  have c1 : ∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), (∀ x, IsLaw (K x)) →
      mutualInfo (out pV W) K ≤ mutualInfo pV (comp W K) + condEntropy pV W := by
    intro Z _ K hK
    rw [mi_eq hX.1 fun x => (hK x).1, mi_eq (K := comp W _) hp.1 fun v => (out_law (hW v) hK).1, out_comp, condEnt_out]
    have : condEntropy pV (comp W K) ≤ condEntropy pV W + ∑ v, pV v * condEntropy (W v) K := by
      unfold condEntropy
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ent_mix (hW v) hK) (hp.1 v)
    linarith
  have c2 : entropy (out pV W) = mutualInfo pV W + condEntropy pV W := by
    rw [mi_eq hp.1 fun v => (hW v).1]; ring
  have c3 : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∃ K : X → Option X → ℝ, (∀ x, IsLaw (K x)) ∧
      mutualInfo pV (comp W K) = l * mutualInfo pV W ∧
      mutualInfo (out pV W) K = l * entropy (out pV W) := by
    intro l h0 h1
    have hK : ∀ x : X, IsLaw (er l (Pi.single x (1 : ℝ))) := fun x => er_law h0 h1 (single_law x)
    refine ⟨fun x => er l (Pi.single x 1), hK, ?_, ?_⟩
    · have e : comp W (fun x => er l (Pi.single x 1)) = fun v => er l (W v) := by
        ext v o
        exact congrFun (out_er l (hW v)) o
      rw [mi_eq (K := comp W _) hp.1 fun v => (out_law (hW v) hK).1, out_comp, out_er l hX, er_ent l hX, e,
        mi_eq hp.1 fun v => (hW v).1]
      unfold condEntropy
      simp_rw [er_ent l (hW _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, mul_sub,
        Finset.mul_sum, mul_left_comm l]
      ring
    · rw [mi_eq hX.1 fun x => (hK x).1, out_er l hX, er_ent l hX]
      unfold condEntropy
      simp_rw [er_ent l (single_law _), single_ent, ← Finset.sum_mul, hX.2]
      ring
  refine ⟨c1, c2, c3, fun h0 e he0 he1 => ⟨?_, ?_⟩⟩
  · have hI : 0 ≤ mutualInfo pV W := he0.trans he1
    have hl : e / mutualInfo pV W * mutualInfo pV W = e := by
      rcases hI.eq_or_lt with h | h
      · rw [← h] at he1 ⊢; simp; exact le_antisymm he0 he1
      · exact div_mul_cancel₀ _ h.ne'
    obtain ⟨K, hK, h1, h2⟩ := c3 (e / mutualInfo pV W) (div_nonneg he0 hI) (div_le_one_of_le₀ he1 hI)
    refine ⟨Option X, inferInstance, K, hK, ?_, ?_⟩
    · rw [h1, hl]
    · rw [h2, c2, h0, add_zero, hl]
  · rintro r ⟨Z, _, K, hK, h1, rfl⟩
    have := c1 Z K hK
    linarith
