import OMAStatements.S_mo_452203_c2
import Mathlib

namespace W452203
open OMA.S_mo_452203_c2

variable {k : Type} [Field k]

/-- The three minors. -/
def mn (z : Fin 4 → k) : Fin 3 → k :=
  ![z 1 * z 3 - z 2 ^ 2, z 1 * z 2 - z 0 * z 3, z 0 * z 2 - z 1 ^ 2]

theorem cone_iff (z : Fin 4 → k) : z ∈ cubicCone k ↔ mn z = 0 := by
  constructor
  · rintro ⟨c, s, t, rfl⟩
    ext i; fin_cases i <;> simp [mn, cubic] <;> ring
  · intro h
    have h0 : z 1 * z 3 - z 2 ^ 2 = 0 := congrFun h 0
    have h1 : z 1 * z 2 - z 0 * z 3 = 0 := congrFun h 1
    have h2 : z 0 * z 2 - z 1 ^ 2 = 0 := congrFun h 2
    by_cases hz : z 0 = 0
    · have e1 : z 1 = 0 := by rw [hz] at h2; simpa using h2
      have e2 : z 2 = 0 := by rw [e1] at h0; simpa using h0
      refine ⟨z 3, 0, 1, ?_⟩
      ext i; fin_cases i <;> simp [cubic, hz, e1, e2]
    · refine ⟨z 0, 1, z 1 / z 0, ?_⟩
      have e2 : z 2 = z 1 ^ 2 / z 0 := by field_simp; linear_combination h2
      have e3 : z 3 = z 1 * z 2 / z 0 := by field_simp; linear_combination -h1
      ext i; fin_cases i
      · simp [cubic]
      · simp [cubic]; field_simp
      · simp [cubic]; rw [e2]; field_simp
      · simp [cubic]; rw [e3, e2]; field_simp

/-- A quadratic form that vanishes on the twisted cubic is a combination of the minors. -/
theorem quad_comb [Infinite k] (b : Fin 4 → Fin 4 → k)
    (h : ∀ t : k, ∑ i, ∑ l, cubic 1 t i * b i l * cubic 1 t l = 0) :
    ∃ w : Fin 3 → k, ∀ z : Fin 4 → k, ∑ i, ∑ l, z i * b i l * z l = w ⬝ᵥ mn z := by
  have hp : (Polynomial.C (b 0 0) + Polynomial.C (b 0 1 + b 1 0) * Polynomial.X
      + Polynomial.C (b 0 2 + b 2 0 + b 1 1) * Polynomial.X ^ 2
      + Polynomial.C (b 0 3 + b 3 0 + b 1 2 + b 2 1) * Polynomial.X ^ 3
      + Polynomial.C (b 1 3 + b 3 1 + b 2 2) * Polynomial.X ^ 4
      + Polynomial.C (b 2 3 + b 3 2) * Polynomial.X ^ 5
      + Polynomial.C (b 3 3) * Polynomial.X ^ 6 : Polynomial k) = 0 := by
    apply Polynomial.funext
    intro t
    have := h t
    simp [Fin.sum_univ_four, cubic] at this
    simp
    linear_combination this
  have c := fun n => congrArg (fun q : Polynomial k => q.coeff n) hp
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  have c6 := c 6
  simp [-map_add, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_X_pow] at c0 c1 c2 c3 c4 c5 c6
  refine ⟨![b 1 3 + b 3 1, -(b 0 3 + b 3 0), b 0 2 + b 2 0], fun z => ?_⟩
  simp [Fin.sum_univ_four, mn, dotProduct, Fin.sum_univ_three]
  linear_combination z 0 ^ 2 * c0 + z 0 * z 1 * c1 + z 1 ^ 2 * c2 + z 1 * z 2 * c3 +
    z 2 ^ 2 * c4 + z 2 * z 3 * c5 + z 3 ^ 2 * c6

theorem trich (S : Submodule k (Fin 3 → k)) (Z : Set (Fin 4 → k))
    (hZ : ∀ z, z ∈ Z ↔ ∀ w ∈ S, w ⬝ᵥ mn z = 0) :
    (Z = cubicCone k ∨
          (∃ u v w : k, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
            Z = cubicCone k ∪
              {z | u * z 0 + v * z 1 + w * z 2 = 0 ∧ u * z 1 + v * z 2 + w * z 3 = 0}) ∨
          (∃ u v w : k, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
            Z = {z | u * (z 1 * z 3 - z 2 ^ 2) + v * (z 1 * z 2 - z 0 * z 3) +
              w * (z 0 * z 2 - z 1 ^ 2) = 0}) ∨
          Z = Set.univ) := by
  have nz3 : ∀ u : Fin 3 → k, u ≠ 0 → (u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) := by
    intro u hu
    by_contra hc
    push Not at hc
    apply hu; ext i; fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  have hle : Module.finrank k S ≤ 3 := by simpa using S.finrank_le
  by_cases h3 : S = ⊤
  · left
    ext z
    rw [hZ, cone_iff]
    constructor
    · intro h
      ext i
      have := h (Pi.single i 1) (by rw [h3]; trivial)
      simpa using this
    · intro h w _
      rw [h, dotProduct_zero]
  -- a vector orthogonal to `S`
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 h3)
  let u : Fin 3 → k := fun i => φ (Pi.single i 1)
  have hu : ∀ w, φ w = u ⬝ᵥ w := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (w i) = w i • (Pi.single i 1 : Fin 3 → k) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hu0 : u ≠ 0 := by
    intro h
    apply hφ0
    refine LinearMap.ext fun w => ?_
    rw [hu, h, zero_dotProduct, LinearMap.zero_apply]
  by_cases h2 : S = LinearMap.ker φ
  · right; left
    refine ⟨u 0, u 1, u 2, nz3 u hu0, ?_⟩
    ext z
    rw [hZ, Set.mem_union, cone_iff]
    have hS : ∀ w, w ∈ S ↔ u ⬝ᵥ w = 0 := by
      intro w; rw [h2, LinearMap.mem_ker, hu]
    constructor
    · intro h
      by_cases hm : mn z = 0
      · exact Or.inl hm
      right
      -- the vector of minors is a multiple of `u`
      have cr : ∀ a b : Fin 3, u a * mn z b = u b * mn z a := by
        intro a b
        by_cases hab : a = b
        · rw [hab]
        have := h (u a • Pi.single b 1 - u b • Pi.single a 1) (by
          rw [hS, dotProduct_sub, dotProduct_smul, dotProduct_smul]
          simp; ring)
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct] at this
        simp at this
        linear_combination this
      have hex : ∃ b, mn z b ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hm (funext hc)
      obtain ⟨b, hb⟩ := hex
      have r0 : mn z 0 * z 0 + mn z 1 * z 1 + mn z 2 * z 2 = 0 := by simp [mn]; ring
      have r1 : mn z 0 * z 1 + mn z 1 * z 2 + mn z 2 * z 3 = 0 := by simp [mn]; ring
      constructor
      · apply (mul_eq_zero.1 (?_ : mn z b * (u 0 * z 0 + u 1 * z 1 + u 2 * z 2) = 0)).resolve_left hb
        linear_combination z 0 * cr 0 b + z 1 * cr 1 b + z 2 * cr 2 b + u b * r0
      · apply (mul_eq_zero.1 (?_ : mn z b * (u 0 * z 1 + u 1 * z 2 + u 2 * z 3) = 0)).resolve_left hb
        linear_combination z 1 * cr 0 b + z 2 * cr 1 b + z 3 * cr 2 b + u b * r1
    · rintro (h | ⟨h0, h1⟩) w hw
      · rw [h, dotProduct_zero]
      · rw [hS] at hw
        have hd : (Matrix.of ![![z 0, z 1, z 2], ![z 1, z 2, z 3], w]).det = 0 := by
          rw [← Matrix.exists_mulVec_eq_zero_iff]
          refine ⟨u, hu0, ?_⟩
          simp [dotProduct, Fin.sum_univ_three] at hw
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h0
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h1
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination hw
        rw [Matrix.det_fin_three] at hd
        simp at hd
        simp [dotProduct, Fin.sum_univ_three, mn]
        linear_combination hd
  · -- rank at most one
    have hlt : S < LinearMap.ker φ := lt_of_le_of_ne hφ h2
    have hk : Module.finrank k (LinearMap.ker φ) < 3 := by
      have : LinearMap.ker φ < ⊤ := lt_top_iff_ne_top.2 fun h => hφ0 (LinearMap.ker_eq_top.1 h)
      simpa using Submodule.finrank_lt_finrank_of_lt this
    have h1 : Module.finrank k S ≤ 1 := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
    have hZ' : ∀ z, z ∈ Z ↔ (v : Fin 3 → k) ⬝ᵥ mn z = 0 := by
      intro z
      rw [hZ]
      refine ⟨fun h => h v v.2, fun h w hw => ?_⟩
      obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      have : w = c • (v : Fin 3 → k) := (congrArg Subtype.val hc).symm
      rw [this, smul_dotProduct, h, smul_zero]
    by_cases hv0 : (v : Fin 3 → k) = 0
    · right; right; right
      ext z
      rw [hZ', hv0, zero_dotProduct]
      simp
    · right; right; left
      refine ⟨_, _, _, nz3 _ hv0, ?_⟩
      ext z
      rw [hZ']
      simp [dotProduct, Fin.sum_univ_three, mn]

theorem quad_sum (a : Matrix (Fin 9) (Fin 9) k) (j : (Fin 4 → k) →ₗ[k] (Fin 9 → k)) :
    ∃ b : Fin 4 → Fin 4 → k, ∀ z, j z ⬝ᵥ a.mulVec (j z) = ∑ i, ∑ l, z i * b i l * z l := by
  let e : Fin 4 → Fin 9 → k := fun i => j (Pi.single i 1)
  have hj : ∀ z, j z = ∑ i, z i • e i := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (z i) = z i • (Pi.single i 1 : Fin 4 → k) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul]
  refine ⟨fun i l => e i ⬝ᵥ a.mulVec (e l), fun z => ?_⟩
  rw [hj, Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem span_cubic [Infinite k] (L : (Fin 4 → k) →ₗ[k] k) (h : ∀ s t : k, L (cubic s t) = 0) :
    L = 0 := by
  have hL : ∀ z, L z = ∑ i, z i * L (Pi.single i 1) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (z i) = z i • (Pi.single i 1 : Fin 4 → k) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  have hp : (Polynomial.C (L (Pi.single 0 1)) + Polynomial.C (L (Pi.single 1 1)) * Polynomial.X
      + Polynomial.C (L (Pi.single 2 1)) * Polynomial.X ^ 2
      + Polynomial.C (L (Pi.single 3 1)) * Polynomial.X ^ 3 : Polynomial k) = 0 := by
    apply Polynomial.funext
    intro t
    have := h 1 t
    rw [hL] at this
    simp [Fin.sum_univ_four, cubic] at this
    simp
    linear_combination this
  have c := fun n => congrArg (fun q : Polynomial k => q.coeff n) hp
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2 c3
  refine LinearMap.ext fun z => ?_
  rw [hL, Fin.sum_univ_four, c0, c1, c2, c3]
  simp

end W452203

theorem OMA.solution : type_of% @OMA.S_mo_452203_c2.main := by
  intro k _ _ F j hj hC
  have part1 : OMA.S_mo_452203_c2.baseLocus (OMA.S_mo_452203_c2.cutOut F) j =
      OMA.S_mo_452203_c2.cutOut F ∩ Set.range j := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      by_contra hn
      have hn' : z ∉ LinearMap.range j := hn
      obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_notMem hn'
      exact hL0 (h L fun s t => hL ⟨_, rfl⟩)
    · rintro ⟨hz, y, rfl⟩
      refine ⟨hz, fun L hL => ?_⟩
      have := W452203.span_cubic (L.comp j) hL
      exact LinearMap.congr_fun this y
  refine ⟨part1, j ⁻¹' OMA.S_mo_452203_c2.cutOut F, ?_, ?_⟩
  · rw [part1, Set.image_preimage_eq_inter_range]
  · have hw : ∀ a : Matrix (Fin 9) (Fin 9) k, a ∈ F → ∃ w : Fin 3 → k,
        ∀ z, j z ⬝ᵥ a.mulVec (j z) = w ⬝ᵥ W452203.mn z := by
      intro a ha
      obtain ⟨b, hb⟩ := W452203.quad_sum a j
      obtain ⟨w, hw⟩ := W452203.quad_comb b (fun t => by rw [← hb]; exact hC 1 t a ha)
      exact ⟨w, fun z => by rw [hb, hw]⟩
    choose! W hW using hw
    refine W452203.trich (Submodule.span k (W '' F)) _ fun z => ?_
    constructor
    · intro hz w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        rw [← hW a ha]; exact hz a ha
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    · intro h a ha
      rw [hW a ha]
      exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
