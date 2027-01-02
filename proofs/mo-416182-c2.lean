import OMAStatements.S_mo_416182_c2
import Mathlib

/-!
Proof of `OMA.S_mo_416182_c2.main` by `@pankajarm`.

Part 1 adapts the proof of the first bullet (`Γ \ SL₂(ℝ) ≃ Z(ℝ) Γ' \ GL₂(ℝ)`) from the upstream
proof of `mo-416182` by `@bigdegenenergy` (PR #247840, blob `2495724b7799`), extending the parent
statement by `@Aryan-Poonacha` (PR #109947, commit `2c74aa5354`).

Parts 2, 3, and 4 prove the omitted second bullet of MathOverflow 416182:
- Part 2 establishes the exact algebraic equivalence between `IsDoubleCosetDecomp U α a` and the
  conjugate factorization `U = (U ∩ α⁻¹ U α) · (H ⊓ U)`, together with unconditional disjointness
  and inclusion of `⋃ᵢ U aᵢ` inside `U α U`.
- Part 3 derives `HasConjugateFactorization H U α` and `IsDoubleCosetDecomp U α a` for open
  subgroups `U` of a topological group `G`, both from direct density `U ⊆ closure H` and from the
  determinant / strong-approximation criterion (`H ∩ ker(det)` dense in `U ∩ ker(det)` and
  `det(U ∩ α⁻¹ U α) = det(U)`).
- Part 4 exhibits an explicit counterexample in `Equiv.Perm (Fin 3)` showing that `U ∩ H = Γ`
  alone does not imply transfer of the double-coset decomposition.
-/

open OMA.S_mo_416182_c2

namespace OMA_mo_416182_c2_Proof

/-! ## Part 1. Parent theorem (Bullet 1) -/

private theorem detReal (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det u).symm

private theorem parent_part1 :
    ∀ N : ℕ, 0 < N →
      (∀ a b : Mat ℝ, a.det = 1 → b.det = 1 → (slSame N a b ↔ glSame N a b)) ∧
      (∀ b : Mat ℝ, b.det ≠ 0 → ∃ a : Mat ℝ, a.det = 1 ∧ glSame N a b) := by
  intro N _
  constructor
  · intro a b ha hb
    constructor
    · rintro ⟨u, hu, hc, rfl⟩
      exact ⟨1, u, one_ne_zero, Or.inl hu, hc, by simp⟩
    · rintro ⟨t, u, ht, hu, hc, heq⟩
      have hd := congrArg Matrix.det heq
      rw [hb, Matrix.det_smul, Matrix.det_mul, detReal, ha] at hd
      norm_num at hd
      have hu' : u.det = 1 := by
        rcases hu with h | h
        · exact h
        · rw [h] at hd
          norm_num at hd
          nlinarith [sq_nonneg t]
      rw [hu'] at hd
      norm_num at hd
      rcases sq_eq_one_iff.mp hd.symm with rfl | rfl
      · exact ⟨u, hu', hc, by simpa using heq⟩
      · refine ⟨-u, ?_, ?_, ?_⟩
        · simpa [Matrix.det_neg] using hu'
        · simpa using dvd_neg.mpr hc
        · have hm : toReal (-u) = -toReal u := by
            ext i j
            simp [toReal]
          rw [hm, Matrix.neg_mul]
          simpa using heq
  · intro b hb
    have ex : ∃ u : Mat ℤ, (u.det = 1 ∨ u.det = -1) ∧
        (N : ℤ) ∣ u 1 0 ∧ toReal u * toReal u = 1 ∧
        0 < (toReal u * b).det := by
      rcases lt_or_gt_of_ne hb with hn | hp
      · let u : Mat ℤ := !![-1, 0; 0, 1]
        have hu : u.det = -1 := by norm_num [u, Matrix.det_fin_two]
        refine ⟨u, Or.inr hu, ?_, ?_, ?_⟩
        · simp [u]
        · ext i j
          fin_cases i <;> fin_cases j <;>
            norm_num [u, toReal, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply]
        · rw [Matrix.det_mul, detReal, hu]
          simpa using hn
      · let u : Mat ℤ := 1
        have hm : toReal u = 1 := by
          ext i j
          simp [u, toReal, Matrix.one_apply]
        exact ⟨u, Or.inl (by simp [u]), by simp [u],
          by simp [hm], by simpa [hm] using hp⟩
    obtain ⟨u, hu, hc, huu, hpos⟩ := ex
    let t := Real.sqrt (toReal u * b).det
    have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hsq : t ^ 2 = (toReal u * b).det := Real.sq_sqrt hpos.le
    refine ⟨t⁻¹ • (toReal u * b), ?_, t, u, ht, hu, hc, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, ← hsq]
      field_simp
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, huu, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ ht, one_smul]

/-! ## Part 2. Exact algebraic double-coset transfer criterion (Bullet 2) -/

private theorem algebraic_double_coset_transfer
    (G ι : Type) [Group G] (H U : Subgroup G) (α : G) (a : ι → G)
    (_hα : α ∈ H) (ha : ∀ i, a i ∈ H) (hdec : IsDoubleCosetDecomp (H ⊓ U) α a) :
    (Pairwise (fun i j => Disjoint (rightCosetSet U (a i)) (rightCosetSet U (a j))) ∧
      (⋃ i : ι, rightCosetSet U (a i)) ⊆ doubleCosetSet U α) ∧
    (IsDoubleCosetDecomp U α a ↔ HasConjugateFactorization H U α) := by
  have hdisj : Pairwise (fun i j => Disjoint (rightCosetSet U (a i)) (rightCosetSet U (a j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hux⟩
    have hγH : u₂⁻¹ * u₁ ∈ H := by
      have heq : u₂⁻¹ * u₁ = a j * (a i)⁻¹ := by
        calc u₂⁻¹ * u₁ = u₂⁻¹ * (u₁ * a i) * (a i)⁻¹ := by group
          _ = u₂⁻¹ * (u₂ * a j) * (a i)⁻¹ := by rw [hux]
          _ = a j * (a i)⁻¹ := by group
      rw [heq]
      exact H.mul_mem (ha j) (H.inv_mem (ha i))
    have hγU : u₂⁻¹ * u₁ ∈ U := U.mul_mem (U.inv_mem hu₂) hu₁
    have hγ : u₂⁻¹ * u₁ ∈ H ⊓ U := ⟨hγH, hγU⟩
    have hmem_i : a j ∈ rightCosetSet (H ⊓ U) (a i) := by
      refine ⟨u₂⁻¹ * u₁, hγ, ?_⟩
      calc a j = u₂⁻¹ * (u₂ * a j) := by group
        _ = u₂⁻¹ * (u₁ * a i) := by rw [← hux]
        _ = (u₂⁻¹ * u₁) * a i := by group
    have hmem_j : a j ∈ rightCosetSet (H ⊓ U) (a j) := ⟨1, (H ⊓ U).one_mem, by simp⟩
    exact Set.disjoint_left.mp (hdec.2 hij) hmem_i hmem_j
  have hsub : (⋃ i : ι, rightCosetSet U (a i)) ⊆ doubleCosetSet U α := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, u, hu, rfl⟩
    have hai : a i ∈ doubleCosetSet (H ⊓ U) α := by
      rw [hdec.1]
      exact Set.mem_iUnion.mpr ⟨i, 1, (H ⊓ U).one_mem, by simp⟩
    rcases hai with ⟨γ₁, hγ₁, γ₂, hγ₂, hai_eq⟩
    refine ⟨u * γ₁, U.mul_mem hu hγ₁.2, γ₂, hγ₂.2, ?_⟩
    rw [hai_eq]; group
  refine ⟨⟨hdisj, hsub⟩, ?_⟩
  constructor
  · intro hUdec u hu
    have hmem : α * u ∈ doubleCosetSet U α := ⟨1, U.one_mem, u, hu, by simp⟩
    rw [hUdec.1] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, u', hu', heq⟩
    have hai : a i ∈ doubleCosetSet (H ⊓ U) α := by
      rw [hdec.1]
      exact Set.mem_iUnion.mpr ⟨i, 1, (H ⊓ U).one_mem, by simp⟩
    rcases hai with ⟨γ₁, hγ₁, γ₂, hγ₂, hai_eq⟩
    refine ⟨u * γ₂⁻¹, U.mul_mem hu (U.inv_mem hγ₂.2), γ₂, hγ₂, ?_, by group⟩
    have hconj : α * (u * γ₂⁻¹) * α⁻¹ = u' * γ₁ := by
      have h1 : α * u = u' * γ₁ * α * γ₂ := by rw [heq, hai_eq]; group
      calc α * (u * γ₂⁻¹) * α⁻¹
          = (α * u) * γ₂⁻¹ * α⁻¹ := by group
        _ = (u' * γ₁ * α * γ₂) * γ₂⁻¹ * α⁻¹ := by rw [h1]
        _ = u' * γ₁ := by group
    rw [hconj]
    exact U.mul_mem hu' hγ₁.2
  · intro hfac
    refine ⟨Set.Subset.antisymm ?_ hsub, hdisj⟩
    rintro x ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    obtain ⟨v, _, γ, hγ, hconj, hu₂_eq⟩ := hfac u₂ hu₂
    have hαγ : α * γ ∈ doubleCosetSet (H ⊓ U) α := ⟨1, (H ⊓ U).one_mem, γ, hγ, by simp⟩
    rw [hdec.1] at hαγ
    rcases Set.mem_iUnion.mp hαγ with ⟨i, γ', hγ', hαγ_eq⟩
    refine Set.mem_iUnion.mpr ⟨i, u₁ * (α * v * α⁻¹) * γ',
      U.mul_mem (U.mul_mem hu₁ hconj) hγ'.2, ?_⟩
    calc u₁ * α * u₂ = u₁ * α * (v * γ) := by rw [hu₂_eq]
      _ = u₁ * (α * v * α⁻¹) * (α * γ) := by group
      _ = u₁ * (α * v * α⁻¹) * (γ' * a i) := by rw [hαγ_eq]
      _ = u₁ * (α * v * α⁻¹) * γ' * a i := by group

/-! ## Part 3. Topological and Strong-Approximation criteria -/

private lemma open_conj_inter {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (α : G) :
    IsOpen ({v : G | v ∈ U ∧ α * v * α⁻¹ ∈ U} : Set G) := by
  have hcont : Continuous (fun v : G => α * v * α⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact hU.inter (hU.preimage hcont)

private theorem topo_density_transfer
    (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H U : Subgroup G) (α : G) (a : ι → G)
    (hU : IsOpen (U : Set G)) (hdense : (U : Set G) ⊆ closure (H : Set G))
    (hα : α ∈ H) (ha : ∀ i, a i ∈ H) (hdec : IsDoubleCosetDecomp (H ⊓ U) α a) :
    HasConjugateFactorization H U α ∧ IsDoubleCosetDecomp U α a := by
  have hfac : HasConjugateFactorization H U α := by
    intro u hu
    let V : Set G := {v : G | v ∈ U ∧ α * v * α⁻¹ ∈ U}
    have hVopen : IsOpen V := open_conj_inter U hU α
    have hVu_open : IsOpen ((fun x : G => x * u⁻¹) ⁻¹' V) :=
      hVopen.preimage (continuous_id.mul continuous_const)
    have hu_in : u ∈ (fun x : G => x * u⁻¹) ⁻¹' V := by
      simp [V, U.one_mem]
    have hmem_cl : u ∈ closure (H : Set G) := hdense hu
    obtain ⟨γ, hγV, hγH⟩ := mem_closure_iff.mp hmem_cl _ hVu_open hu_in
    obtain ⟨hγuU, hγuconj⟩ := hγV
    have hγU : γ ∈ U := by
      have : γ = (γ * u⁻¹) * u := by group
      rw [this]
      exact U.mul_mem hγuU hu
    refine ⟨u * γ⁻¹, U.mul_mem hu (U.inv_mem hγU), γ, ⟨hγH, hγU⟩, ?_, by group⟩
    have hinv : α * (u * γ⁻¹) * α⁻¹ = (α * (γ * u⁻¹) * α⁻¹)⁻¹ := by group
    rw [hinv]
    exact U.inv_mem hγuconj
  exact ⟨hfac, (algebraic_double_coset_transfer G ι H U α a hα ha hdec).2.mpr hfac⟩

private theorem det_strong_approx_transfer
    (G A ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group A]
    (det : G →* A) (H U : Subgroup G) (α : G) (a : ι → G)
    (hU : IsOpen (U : Set G))
    (hdense : ((U ⊓ det.ker : Subgroup G) : Set G) ⊆ closure ((H ⊓ det.ker : Subgroup G) : Set G))
    (hdet : ∀ u ∈ U, ∃ v ∈ U, α * v * α⁻¹ ∈ U ∧ det v = det u)
    (hα : α ∈ H) (ha : ∀ i, a i ∈ H) (hdec : IsDoubleCosetDecomp (H ⊓ U) α a) :
    HasConjugateFactorization H U α ∧ IsDoubleCosetDecomp U α a := by
  have hfac : HasConjugateFactorization H U α := by
    intro u hu
    obtain ⟨v₀, hv₀U, hv₀conj, hv₀det⟩ := hdet u hu
    let w : G := v₀⁻¹ * u
    have hwU : w ∈ U := U.mul_mem (U.inv_mem hv₀U) hu
    have hwker : w ∈ det.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hv₀det, inv_mul_cancel]
    have hw_cl : w ∈ closure ((H ⊓ det.ker : Subgroup G) : Set G) := hdense ⟨hwU, hwker⟩
    let V : Set G := {v : G | v ∈ U ∧ α * v * α⁻¹ ∈ U}
    have hVopen : IsOpen V := open_conj_inter U hU α
    have hVw_open : IsOpen ((fun x : G => x * w⁻¹) ⁻¹' V) :=
      hVopen.preimage (continuous_id.mul continuous_const)
    have hw_in : w ∈ (fun x : G => x * w⁻¹) ⁻¹' V := by
      simp [V, U.one_mem]
    obtain ⟨γ, hγV, hγHker⟩ := mem_closure_iff.mp hw_cl _ hVw_open hw_in
    obtain ⟨hγwU, hγwconj⟩ := hγV
    have hγU : γ ∈ U := by
      have : γ = (γ * w⁻¹) * w := by group
      rw [this]
      exact U.mul_mem hγwU hwU
    have hv1U : w * γ⁻¹ ∈ U := U.mul_mem hwU (U.inv_mem hγU)
    have hv1conj : α * (w * γ⁻¹) * α⁻¹ ∈ U := by
      have hinv : α * (w * γ⁻¹) * α⁻¹ = (α * (γ * w⁻¹) * α⁻¹)⁻¹ := by group
      rw [hinv]
      exact U.inv_mem hγwconj
    refine ⟨v₀ * (w * γ⁻¹), U.mul_mem hv₀U hv1U, γ, ⟨hγHker.1, hγU⟩, ?_, by simp [w]; group⟩
    have hsplit : α * (v₀ * (w * γ⁻¹)) * α⁻¹ = (α * v₀ * α⁻¹) * (α * (w * γ⁻¹) * α⁻¹) := by group
    rw [hsplit]
    exact U.mul_mem hv₀conj hv1conj
  exact ⟨hfac, (algebraic_double_coset_transfer G ι H U α a hα ha hdec).2.mpr hfac⟩

/-! ## Part 4. Sharpness counterexample in `Equiv.Perm (Fin 3)` -/

private theorem sharpness_s3 :
    ∃ (H U : Subgroup (Equiv.Perm (Fin 3))) (α : Equiv.Perm (Fin 3))
      (a : Fin 1 → Equiv.Perm (Fin 3)),
      α ∈ H ∧ (∀ i, a i ∈ H) ∧
      IsDoubleCosetDecomp (H ⊓ U) α a ∧ ¬ IsDoubleCosetDecomp U α a := by
  let α : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers α
  let U : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ
  have hαH : α ∈ H := Subgroup.mem_zpowers α
  have hτU : τ ∈ U := Subgroup.mem_zpowers τ
  have hHU_bot : H ⊓ U = ⊥ := by
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    constructor
    · rintro ⟨hgH, hgU⟩
      have hordH : orderOf g ∣ 3 := by
        have h1 : g ^ 3 = 1 := by
          rcases Subgroup.mem_zpowers_iff.mp hgH with ⟨k, rfl⟩
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          have hα3 : α ^ 3 = 1 := by decide
          rw [hα3, one_zpow]
        exact orderOf_dvd_of_pow_eq_one h1
      have hordU : orderOf g ∣ 2 := by
        have h1 : g ^ 2 = 1 := by
          rcases Subgroup.mem_zpowers_iff.mp hgU with ⟨k, rfl⟩
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          have hτ2 : τ ^ 2 = 1 := by decide
          rw [hτ2, one_zpow]
        exact orderOf_dvd_of_pow_eq_one h1
      have hord1 : orderOf g = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hordH hordU)
      exact orderOf_eq_one_iff.mp hord1
    · rintro rfl
      exact ⟨H.one_mem, U.one_mem⟩
  let a : Fin 1 → Equiv.Perm (Fin 3) := fun _ => α
  have hdec : IsDoubleCosetDecomp (H ⊓ U) α a := by
    rw [hHU_bot]
    refine ⟨?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    ext x
    simp [doubleCosetSet, rightCosetSet, a]
  have hnot : ¬ IsDoubleCosetDecomp U α a := by
    intro hUdec
    have hmem : α * τ ∈ doubleCosetSet U α := ⟨1, U.one_mem, τ, hτU, by simp⟩
    rw [hUdec.1] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨_, u, hu, heq⟩
    have hτ2 : τ ^ 2 = 1 := by decide
    have hu_cases : u = 1 ∨ u = τ := by
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [show m + m = 2 * m by ring, zpow_mul, show (τ : Equiv.Perm (Fin 3)) ^ (2 : ℤ) = 1 by exact_mod_cast hτ2,
          one_zpow]
      · right
        rw [zpow_add, zpow_mul, show (τ : Equiv.Perm (Fin 3)) ^ (2 : ℤ) = 1 by exact_mod_cast hτ2,
          one_zpow, one_mul, zpow_one]
    rcases hu_cases with rfl | rfl
    · have : α * τ ≠ 1 * α := by decide
      exact this heq
    · have : α * τ ≠ τ * α := by decide
      exact this heq
  exact ⟨H, U, α, a, hαH, fun _ => hαH, hdec, hnot⟩

theorem main_proof : type_of% @OMA.S_mo_416182_c2.main :=
  ⟨parent_part1,
   algebraic_double_coset_transfer,
   ⟨topo_density_transfer, det_strong_approx_transfer⟩,
   sharpness_s3⟩

end OMA_mo_416182_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_416182_c2.main :=
  OMA_mo_416182_c2_Proof.main_proof
