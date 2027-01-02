import OMAStatements.S_mo_364028_c2
import Mathlib

namespace M4mo364028

open IntermediateField Polynomial

theorem conj_mem {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {z : ℂ} (hz : z ∈ ℚ⟮ζ⟯) : starRingEnd ℂ z ∈ ℚ⟮ζ⟯ := by
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.pos_iff_ne_zero.mp hn)
  have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hζK : ζ ∈ ℚ⟮ζ⟯ := mem_adjoin_simple_self ℚ ζ
  have hcζ : starRingEnd ℂ ζ ∈ ℚ⟮ζ⟯ := by
    rw [hconj]; exact inv_mem hζK
  let f : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom).restrictScalars ℚ
  have hf : ∀ x, f x = starRingEnd ℂ x := fun x => rfl
  have hmap : (ℚ⟮ζ⟯).map f ≤ ℚ⟮ζ⟯ := by
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff, hf]
    exact hcζ
  have : f z ∈ (ℚ⟮ζ⟯).map f := ⟨z, hz, rfl⟩
  rw [← hf]; exact hmap this

theorem sq_norm (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

end M4mo364028

open IntermediateField Polynomial M4mo364028 in
theorem OMA.solution : type_of% @OMA.S_mo_364028_c2.main := by
  intro n ζ hn hζ z hz
  set K := ℚ⟮ζ⟯ with hK
  set x : ℂ := ((‖z‖ : ℝ) : ℂ) with hx
  have hc : z * starRingEnd ℂ z ∈ K := mul_mem hz (conj_mem hn hζ hz)
  set c : K := ⟨z * starRingEnd ℂ z, hc⟩
  let p : K[X] := X ^ 2 - C c
  have hpm : p.Monic := by
    simpa [p] using (monic_X_pow_sub_C c (by norm_num : (2:ℕ) ≠ 0))
  have hpdeg : p.natDegree = 2 := by
    simp [p]
  have hpx : aeval x p = 0 := by
    simp [p, c, hx, sq_norm]
  have hint : IsIntegral K x := ⟨p, hpm, by simpa [aeval_def] using hpx⟩
  have hle : (minpoly K x).natDegree ≤ 2 := by
    have h1 := minpoly.degree_le_of_ne_zero K x hpm.ne_zero hpx
    have h2 := natDegree_le_natDegree h1
    omega
  have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  have hone : (minpoly K x).natDegree = 1 ↔ x ∈ K := by
    rw [minpoly.natDegree_eq_one_iff]
    constructor
    · rintro ⟨y, hy⟩; rw [← hy]; exact y.2
    · intro h; exact ⟨⟨x, h⟩, rfl⟩
  refine ⟨hc, hint, by omega, ?_⟩
  rw [hone]
  constructor
  · intro h; exact ⟨x, h, sq_norm z⟩
  · rintro ⟨w, hw, hw2⟩
    rw [← sq_norm z] at hw2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with h | h
    · rw [hx, ← h]; exact hw
    · have : x = -w := by rw [h, hx]; ring
      rw [this]; exact neg_mem hw
