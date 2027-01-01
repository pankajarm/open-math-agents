import OMAStatements.S_mo_490872_c2
import Mathlib

namespace P3_mo_490872

open OMA.S_mo_490872_c2

lemma mem_sumZero {m : ℕ} (v : Fin m → ℚ) : v ∈ sumZero m ↔ ∑ i, v i = 0 := by
  simp [sumZero, LinearMap.sum_apply]

lemma sum_ext {n : ℕ} (w : Fin n → ℚ) : ∑ i, ext w i = ∑ i, w i := by
  rw [Fin.sum_univ_castSucc]
  simp [ext]

lemma ext_last {n : ℕ} (w : Fin n → ℚ) : ext w (Fin.last n) = 0 := by
  simp [ext]

lemma ext_castSucc {n : ℕ} (w : Fin n → ℚ) (a : Fin n) : ext w a.castSucc = w a := by
  simp [ext]

lemma gen_stable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) (τ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ℚ) (hv : v ∈ gen W) : (fun k => v (τ k)) ∈ gen W := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨τ.trans σ, w, hw, rfl⟩
  | zero => exact (gen W).zero_mem
  | add x y _ _ hx hy => exact (gen W).add_mem hx hy
  | smul c x _ hx => exact (gen W).smul_mem c hx

lemma diff {n : ℕ} (v : Fin (n + 1) → ℚ) (hv : v (Fin.last n) = 0) (i : Fin (n + 1))
    (hi : i ≠ Fin.last n) :
    v - (fun k => v (Equiv.swap i (Fin.last n) k)) =
      v i • (Pi.single i 1 - Pi.single (Fin.last n) 1) := by
  funext k
  by_cases h1 : k = i
  · subst h1; simp [Equiv.swap_apply_left, hv, hi]
  · by_cases h2 : k = Fin.last n
    · subst h2; simp [Equiv.swap_apply_right, hv, Ne.symm hi]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

lemma basis_mem {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) (hW : W ≠ ⊥) (i : Fin (n + 1)) :
    (Pi.single i 1 - Pi.single (Fin.last n) 1 : Fin (n + 1) → ℚ) ∈ gen W := by
  by_cases hi : i = Fin.last n
  · subst hi; simp
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra h; exact hw0 (funext fun k => by by_contra hk; exact h ⟨k, hk⟩)
  set a' : Fin (n + 1) := a.castSucc
  have ha' : a' ≠ Fin.last n := Fin.castSucc_ne_last a
  set v : Fin (n + 1) → ℚ := fun k => ext w (Equiv.swap i a' k) with hvdef
  have hv : v ∈ gen W := Submodule.subset_span ⟨Equiv.swap i a', w, hw, rfl⟩
  have hvl : v (Fin.last n) = 0 := by
    simp only [hvdef]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm ha'), ext_last]
  have hvi : v i = w a := by
    simp only [hvdef]; rw [Equiv.swap_apply_left, ext_castSucc]
  have hmem : v - (fun k => v (Equiv.swap i (Fin.last n) k)) ∈ gen W :=
    (gen W).sub_mem hv (gen_stable W _ v hv)
  rw [diff v hvl i hi, hvi] at hmem
  have := (gen W).smul_mem (w a)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

lemma sumZero_le {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) (hW : W ≠ ⊥) :
    sumZero (n + 1) ≤ gen W := by
  intro v hv
  rw [mem_sumZero] at hv
  have hrepr : v = ∑ i, v i • (Pi.single i 1 - Pi.single (Fin.last n) 1 : Fin (n + 1) → ℚ) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    simp [Pi.single_apply, hv]
  rw [hrepr]
  exact Submodule.sum_mem _ fun i _ => (gen W).smul_mem _ (basis_mem W hW i)

end P3_mo_490872

open OMA.S_mo_490872_c2 P3_mo_490872 in
theorem OMA.solution : type_of% @OMA.S_mo_490872_c2.main := by
  intro n W _
  refine ⟨?_, sumZero_le W, ?_⟩
  · intro hle
    rw [gen, Submodule.span_le]
    rintro v ⟨σ, w, hw, rfl⟩
    have h0 := hle hw
    rw [SetLike.mem_coe, mem_sumZero]
    rw [mem_sumZero] at h0
    rw [Equiv.sum_comp σ (fun i => ext w i), sum_ext, h0]
  · rintro ⟨w, hw, hs⟩
    have hW : W ≠ ⊥ := by
      intro h; rw [h, Submodule.mem_bot] at hw; subst hw; simp at hs
    have hu : ext w ∈ gen W := Submodule.subset_span ⟨1, w, hw, rfl⟩
    rw [eq_top_iff]
    intro v _
    set s := ∑ i, w i
    set t := ∑ i, v i
    have hz : v - (t / s) • ext w ∈ sumZero (n + 1) := by
      rw [mem_sumZero]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_ext]
      field_simp
      ring
    have := (gen W).add_mem (sumZero_le W hW hz) ((gen W).smul_mem (t / s) hu)
    simpa using this
