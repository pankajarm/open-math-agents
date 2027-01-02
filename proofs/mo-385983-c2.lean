import OMAStatements.S_mo_385983_c2
import Mathlib

namespace W5F
open OMA.S_mo_385983_c2
open scoped InnerProductSpace

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a b : ZMod 2, (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
    decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sgn, h2]

theorem gam_apply (i : Fin 16) (ψ : Spinor) (u : Idx) :
    gam i ψ u = sgn (phase i ⬝ᵥ u) * ψ (u + shift i) := rfl

theorem add_self' (u : Idx) : u + u = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext k; exact h _

theorem dist' : ∀ i j : Fin 16, phase i ⬝ᵥ shift j + phase j ⬝ᵥ shift i = if i = j then 0 else 1 := by
  decide

theorem self' : ∀ i : Fin 16, phase i ⬝ᵥ shift i = 0 := by decide

theorem shift_odd : ∀ i : Fin 16, ∑ k, shift i k = 1 := by decide

theorem clifford (i j : Fin 16) (ψ : Spinor) :
    gam i (gam j ψ) + gam j (gam i ψ) = (if i = j then (2 : ℝ) else 0) • ψ := by
  ext u
  change gam i (gam j ψ) u + gam j (gam i ψ) u = (if i = j then (2 : ℝ) else 0) * ψ u
  rw [gam_apply, gam_apply, gam_apply, gam_apply, dotProduct_add, dotProduct_add, sgn_add, sgn_add]
  have e : u + shift j + shift i = u + shift i + shift j := by abel
  rw [e]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, self', add_assoc u, add_self', add_zero]
    have h1 : sgn (phase i ⬝ᵥ u) * sgn (phase i ⬝ᵥ u) = 1 := by
      unfold sgn; split_ifs <;> norm_num
    have h2 : sgn 0 = 1 := by simp [sgn]
    rw [h2]
    linear_combination 2 * ψ u * h1
  · rw [if_neg h, zero_mul]
    have h1 := dist' i j
    rw [if_neg h] at h1
    have h2 : sgn (phase i ⬝ᵥ shift j) * sgn (phase j ⬝ᵥ shift i) = -1 := by
      rw [← sgn_add, h1]; simp [sgn]
    have h3 : sgn (phase j ⬝ᵥ shift i) * sgn (phase j ⬝ᵥ shift i) = 1 := by
      unfold sgn; split_ifs <;> norm_num
    have h4 : sgn (phase i ⬝ᵥ shift j) + sgn (phase j ⬝ᵥ shift i) = 0 := by
      linear_combination sgn (phase j ⬝ᵥ shift i) * h2 - sgn (phase i ⬝ᵥ shift j) * h3
    linear_combination sgn (phase i ⬝ᵥ u) * sgn (phase j ⬝ᵥ u) * ψ (u + shift i + shift j) * h4

theorem inner_eq (x y : Spinor) : ⟪x, y⟫_ℝ = ∑ u, x u * y u := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun u _ => by simp [mul_comm]

theorem symm' (i : Fin 16) (ψ φ : Spinor) : ⟪gam i ψ, φ⟫_ℝ = ⟪ψ, gam i φ⟫_ℝ := by
  rw [inner_eq, inner_eq, ← Equiv.sum_comp (Equiv.addRight (shift i))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Equiv.coe_addRight, gam_apply, gam_apply, dotProduct_add, self', add_zero, add_assoc,
    add_self', add_zero]
  ring

theorem pres (i j : Fin 16) (ψ : Spinor) (h : ψ ∈ halfSpin) : gam i (gam j ψ) ∈ halfSpin := by
  intro u hu
  rw [gam_apply, gam_apply, h (u + shift i + shift j), mul_zero, mul_zero]
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [Pi.add_apply, Finset.sum_add_distrib, shift_odd, add_assoc, h1, add_zero]
  exact hu

/-- Coordinates on the half-spin space. -/
noncomputable def co : halfSpin ≃ₗ[ℝ] ({u : Idx // ∑ k, u k = 0} → ℝ) where
  toFun ψ u := ψ.1 u.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨WithLp.toLp 2 fun u => if h : ∑ k, u k = 0 then f ⟨u, h⟩ else 0, by
    intro u hu; exact dif_neg hu⟩
  left_inv := by
    intro ψ
    apply Subtype.ext
    ext u
    change (if h : ∑ k, u k = 0 then ψ.1 u else 0) = ψ.1 u
    split_ifs with h
    · rfl
    · exact (ψ.2 u h).symm
  right_inv := by
    intro f
    funext u
    exact dif_pos u.2

theorem rank : Module.finrank ℝ halfSpin = 128 := by
  rw [co.finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide +kernel

/-- `γ_i γ_j` as a linear map. -/
noncomputable def biv (i j : Fin 16) : Spinor →ₗ[ℝ] Spinor where
  toFun z := gam i (gam j z)
  map_add' a b := by
    ext u
    change gam i (gam j (a + b)) u = gam i (gam j a) u + gam i (gam j b) u
    simp only [gam_apply, PiLp.add_apply]; ring
  map_smul' c a := by
    ext u
    change gam i (gam j (c • a)) u = c * gam i (gam j a) u
    simp only [gam_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem bound (S : Submodule ℝ Spinor) (κ : ℝ) (hκ : κ ≠ 0) (hS : IsSphere S κ) :
    Module.finrank ℝ S ≤ 16 := by
  by_contra hcon
  push Not at hcon
  let b := stdOrthonormalBasis ℝ S
  let e : Fin 17 → S := fun a => b (Fin.castLE hcon a)
  have he : ∀ a c, ⟪(e a : Spinor), (e c : Spinor)⟫_ℝ = if a = c then 1 else 0 := by
    intro a c
    have h1 := orthonormal_iff_ite.1 b.orthonormal (Fin.castLE hcon a) (Fin.castLE hcon c)
    rw [Submodule.coe_inner] at h1
    simpa only [(Fin.castLE_injective hcon).eq_iff] using h1
  let P := {p : Fin 17 × Fin 17 // p.1 < p.2}
  let Q := {p : Fin 16 × Fin 16 // p.1 < p.2}
  let w : Q → (S →ₗ[ℝ] Spinor) := fun q => (biv q.1.1 q.1.2).comp S.subtype
  let v : P → (S →ₗ[ℝ] Spinor) := fun p =>
    ∑ q : Q, ⟪(e p.1.1 : Spinor), gam q.1.1 (gam q.1.2 (e p.1.2))⟫_ℝ • w q
  have hv : ∀ (p : P) (z : S), v p z = κ • (⟪(e p.1.2 : Spinor), (z : Spinor)⟫_ℝ • (e p.1.1 : Spinor)
      - ⟪(e p.1.1 : Spinor), (z : Spinor)⟫_ℝ • (e p.1.2 : Spinor)) := by
    intro p z
    rw [← hS.2 _ (e p.1.1).2 _ (e p.1.2).2 _ z.2, curv, ← Fintype.sum_prod_type',
      ← Finset.sum_filter, Finset.sum_subtype (p := fun q : Fin 16 × Fin 16 => q.1 < q.2) _
        (by intro x; simp)]
    simp only [v, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro l hl p
    have h1 := congrArg (fun f : S →ₗ[ℝ] Spinor => ⟪(e p.1.1 : Spinor), f (e p.1.2)⟫_ℝ) hl
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hv, LinearMap.zero_apply, inner_zero_right,
      inner_sum, inner_smul_right, inner_sub_right, he] at h1
    rw [Finset.sum_eq_single p] at h1
    · have h2 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      simp [h2, hκ] at h1
      exact h1
    · intro q _ hq
      by_cases h3 : q.1.2 = p.1.2 ∧ p.1.1 = q.1.1
      · exact absurd (Subtype.ext (Prod.ext h3.2.symm h3.1)) hq
      · by_cases h4 : q.1.1 = p.1.2 ∧ p.1.1 = q.1.2
        · have h5 := q.2
          have h6 := p.2
          rw [h4.1, ← h4.2] at h5
          exact absurd h5 (not_lt.2 h6.le)
        · have h7 : (if q.1.2 = p.1.2 then (1 : ℝ) else 0) * (if p.1.1 = q.1.1 then 1 else 0) = 0 := by
            split_ifs with h8 h9 <;> simp_all
          have h8 : (if q.1.1 = p.1.2 then (1 : ℝ) else 0) * (if p.1.1 = q.1.2 then 1 else 0) = 0 := by
            split_ifs with h8 h9 <;> simp_all
          rw [h7, h8]; simp
    · intro h; exact absurd (Finset.mem_univ p) h
  have hspan : ∀ p, v p ∈ Submodule.span ℝ (Set.range w) := fun p =>
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have h9 : LinearIndependent ℝ (fun p => (⟨v p, hspan p⟩ : Submodule.span ℝ (Set.range w))) := by
    apply LinearIndependent.of_comp (Submodule.subtype _)
    exact hli
  have h10 := h9.fintype_card_le_finrank.trans (finrank_range_le_card w)
  have h11 : Fintype.card P = 136 := by decide +kernel
  have h12 : Fintype.card Q = 120 := by decide +kernel
  omega

/-- Positions of the eight basis states. -/
def ps : Fin 8 → Idx := ![![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0]]

/-- Permutation table of the bivectors on the eight states. -/
def sig : Fin 8 → Fin 8 → Fin 8 → Fin 8 := ![![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]],
    ![![1, 0, 3, 2, 5, 4, 7, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![6, 7, 4, 5, 2, 3, 0, 1]],
    ![![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2]],
    ![![3, 2, 1, 0, 7, 6, 5, 4],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![4, 5, 6, 7, 0, 1, 2, 3]],
    ![![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4]],
    ![![5, 4, 7, 6, 1, 0, 3, 2],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![2, 3, 0, 1, 6, 7, 4, 5]],
    ![![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6]],
    ![![7, 6, 5, 4, 3, 2, 1, 0],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![0, 1, 2, 3, 4, 5, 6, 7]]]

/-- Sign table of the bivectors on the eight states. -/
def sg : Fin 8 → Fin 8 → Fin 8 → ℤ := ![![![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, 1, 1, 1, 1, -1, -1],
    ![-1, 1, -1, 1, 1, -1, 1, -1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1],
    ![-1, -1, 1, 1, -1, -1, 1, 1]],
    ![![1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![-1, 1, 1, -1, -1, 1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1],
    ![-1, 1, -1, 1, 1, -1, 1, -1]],
    ![![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1],
    ![-1, -1, 1, 1, -1, -1, 1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1]],
    ![![1, -1, 1, -1, -1, 1, -1, 1],
    ![-1, -1, 1, 1, -1, -1, 1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1],
    ![-1, -1, 1, 1, 1, 1, -1, -1],
    ![1, -1, -1, 1, -1, 1, 1, -1]],
    ![![1, 1, 1, 1, -1, -1, -1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, 1, -1, 1, -1],
    ![-1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, 1, 1, 1, 1, -1, -1]],
    ![![1, -1, 1, -1, 1, -1, 1, -1],
    ![-1, -1, 1, 1, 1, 1, -1, -1],
    ![1, -1, -1, 1, -1, 1, 1, -1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![-1, 1, 1, -1, -1, 1, 1, -1]],
    ![![1, -1, -1, 1, 1, -1, -1, 1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, 1, -1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, -1, 1, -1, 1, 1, -1],
    ![-1, -1, 1, 1, -1, -1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1]],
    ![![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1]]]

theorem ps_shift : ∀ i j a : Fin 8,
    ps a + shift (Fin.castAdd 8 i) + shift (Fin.castAdd 8 j) = ps (sig i j a) := by
  decide +kernel

theorem ps_inj : ∀ a b : Fin 8, ps a = ps b → a = b := by decide +kernel

theorem ps_even : ∀ a : Fin 8, ∑ k, ps a k = 0 := by decide +kernel

theorem ps_sgn : ∀ i j a : Fin 8,
    (if phase (Fin.castAdd 8 i) ⬝ᵥ ps a = 0 then (1 : ℤ) else -1) *
      (if phase (Fin.castAdd 8 j) ⬝ᵥ (ps a + shift (Fin.castAdd 8 i)) = 0 then (1 : ℤ) else -1) =
      sg i j a := by
  decide +kernel

theorem ps_hi0 : ∀ (a : Fin 8) (k : Fin 8), 4 ≤ k.1 → ps a k = 0 := by decide +kernel

theorem shift_hi : ∀ i j : Fin 16, i < j → 8 ≤ j.1 →
    ∃ k : Fin 8, 4 ≤ k.1 ∧ shift i k + shift j k ≠ 0 := by
  decide +kernel

theorem ps_high (i j : Fin 16) (hij : i < j) (hj : 8 ≤ j.1) (a b : Fin 8) :
    ps a + shift i + shift j ≠ ps b := by
  intro h
  obtain ⟨k, hk, h1⟩ := shift_hi i j hij hj
  apply h1
  have h2 := congrFun h k
  rw [Pi.add_apply, Pi.add_apply, ps_hi0 a k hk, ps_hi0 b k hk, zero_add] at h2
  exact h2

/-- The eight-dimensional space. -/
noncomputable def emb : (Fin 8 → ℝ) →ₗ[ℝ] Spinor where
  toFun w := WithLp.toLp 2 fun u => ∑ a, if u = ps a then w a else 0
  map_add' x y := by
    ext u
    change (∑ a, if u = ps a then x a + y a else 0) =
      (∑ a, if u = ps a then x a else 0) + ∑ a, if u = ps a then y a else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  map_smul' c x := by
    ext u
    change (∑ a, if u = ps a then c * x a else 0) = c * ∑ a, if u = ps a then x a else 0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

theorem emb_ps (w : Fin 8 → ℝ) (a : Fin 8) : emb w (ps a) = w a := by
  change (∑ b, if ps a = ps b then w b else 0) = w a
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (ps_inj _ _ h).symm
  · simp

theorem emb_out (w : Fin 8 → ℝ) (u : Idx) (h : ∀ a, u ≠ ps a) : emb w u = 0 := by
  change (∑ b, if u = ps b then w b else 0) = 0
  exact Finset.sum_eq_zero fun b _ => if_neg (h b)

theorem emb_inner (x : Fin 8 → ℝ) (y : Spinor) : ⟪emb x, y⟫_ℝ = ∑ a, x a * y (ps a) := by
  rw [inner_eq]
  have h : ∀ u, emb x u * y u = ∑ a, if u = ps a then x a * y (ps a) else 0 := by
    intro u
    change (∑ b, if u = ps b then x b else 0) * y u = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  rw [Finset.sum_congr rfl fun u _ => h u, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

theorem low (i j : Fin 8) (w : Fin 8 → ℝ) :
    gam (Fin.castAdd 8 i) (gam (Fin.castAdd 8 j) (emb w)) =
      emb fun a => (sg i j a : ℝ) * w (sig i j a) := by
  ext u
  by_cases h : ∃ a, u = ps a
  · obtain ⟨a, rfl⟩ := h
    rw [emb_ps, gam_apply, gam_apply, ps_shift, emb_ps, ← ps_sgn, sgn, sgn]
    push_cast
    ring
  · push Not at h
    rw [emb_out _ u h, gam_apply, gam_apply, emb_out, mul_zero, mul_zero]
    intro a ha
    apply h (sig i j a)
    rw [← ps_shift, ← ha]
    have e : u + shift (Fin.castAdd 8 i) + shift (Fin.castAdd 8 j) + shift (Fin.castAdd 8 i) +
      shift (Fin.castAdd 8 j) = u + (shift (Fin.castAdd 8 i) + shift (Fin.castAdd 8 i)) +
      (shift (Fin.castAdd 8 j) + shift (Fin.castAdd 8 j)) := by abel
    rw [e, add_self', add_self', add_zero, add_zero]

theorem high (i j : Fin 16) (hij : i < j) (hj : 8 ≤ j.1) (x y : Fin 8 → ℝ) :
    ⟪emb x, gam i (gam j (emb y))⟫_ℝ = 0 := by
  rw [emb_inner]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [gam_apply, gam_apply, emb_out _ _ (ps_high i j hij hj a)]
  simp

theorem curv_emb (x y z : Fin 8 → ℝ) : curv (emb x) (emb y) (emb z) =
    emb fun u => ∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) * ((sg i j u : ℝ) * z (sig i j u)) else 0 := by
  have h1 : curv (emb x) (emb y) (emb z) = ∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) •
        emb (fun u => (sg i j u : ℝ) * z (sig i j u)) else 0 := by
    have h2 : ∀ i j : Fin 16, (if i < j then ⟪emb x, gam i (gam j (emb y))⟫_ℝ •
        gam i (gam j (emb z)) else 0) = if i < j ∧ j.1 < 8 then
          ⟪emb x, gam i (gam j (emb y))⟫_ℝ • gam i (gam j (emb z)) else 0 := by
      intro i j
      by_cases h : i < j
      · by_cases h' : j.1 < 8
        · simp [h, h']
        · rw [high i j h (by omega)]; simp
      · simp [h]
    simp only [curv, h2]
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    have h3 : ∀ i : Fin 8, (∑ j : Fin 16, if Fin.natAdd 8 i < j ∧ j.1 < 8 then
        ⟪emb x, gam (Fin.natAdd 8 i) (gam j (emb y))⟫_ℝ •
          gam (Fin.natAdd 8 i) (gam j (emb z)) else 0) = 0 := by
      intro i
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      rintro ⟨h, h'⟩
      have : 8 + i.1 < j.1 := h
      omega
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    have h4 : ∀ j : Fin 8, (if Fin.castAdd 8 i < Fin.natAdd 8 j ∧ (Fin.natAdd 8 j).1 < 8 then
        ⟪emb x, gam (Fin.castAdd 8 i) (gam (Fin.natAdd 8 j) (emb y))⟫_ℝ •
          gam (Fin.castAdd 8 i) (gam (Fin.natAdd 8 j) (emb z)) else 0) = 0 := by
      intro j
      refine if_neg ?_
      rintro ⟨-, h⟩
      have : 8 + j.1 < 8 := h
      omega
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [low, low, emb_inner]
    simp only [emb_ps]
    have h5 : (Fin.castAdd 8 i < Fin.castAdd 8 j ∧ (Fin.castAdd 8 j).1 < 8) ↔ i < j :=
      ⟨fun h => h.1, fun h => ⟨h, j.2⟩⟩
    simp only [h5]
  rw [h1]
  have h6 : (fun u => ∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) * ((sg i j u : ℝ) * z (sig i j u)) else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) •
        (fun u => (sg i j u : ℝ) * z (sig i j u)) else 0 := by
    funext u
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h6, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

theorem sig_xor : ∀ i j a u : Fin 8, sig i j u = a ^^^ sig i j a ^^^ u := by decide +kernel

theorem coef1 : ∀ u a b : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8,
      if i < j ∧ sig i j a = b then sg i j a * sg i j u else 0) =
      4 * ((if a = u then 1 else 0) - if b = u then 1 else 0) := by
  decide +kernel

theorem coef2 : ∀ u a b c : Fin 8,
    (if a ^^^ b ^^^ u = c then (4 * ((if a = u then 1 else 0) - if b = u then 1 else 0) : ℤ) else 0) =
      4 * ((if b = c ∧ a = u then 1 else 0) - if a = c ∧ b = u then 1 else 0) := by
  decide +kernel

theorem coef : ∀ u a b c : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8,
      if i < j ∧ sig i j a = b ∧ sig i j u = c then sg i j a * sg i j u else 0) =
      4 * ((if b = c ∧ a = u then 1 else 0) - if a = c ∧ b = u then 1 else 0) := by
  intro u a b c
  have h : ∀ i j : Fin 8, (if i < j ∧ sig i j a = b ∧ sig i j u = c then sg i j a * sg i j u else 0) =
      if a ^^^ b ^^^ u = c then (if i < j ∧ sig i j a = b then sg i j a * sg i j u else 0) else 0 := by
    intro i j
    by_cases h1 : sig i j a = b
    · rw [← h1, ← sig_xor i j a u]
      by_cases h2 : i < j <;> by_cases h3 : sig i j u = c <;> simp [h2, h3]
    · simp [h1]
  simp only [h]
  have h4 := coef1 u a b
  have h5 := coef2 u a b c
  by_cases h6 : a ^^^ b ^^^ u = c
  · simp only [h6, if_true] at h5 ⊢
    rw [h4, h5]
  · simp only [h6, if_false, Finset.sum_const_zero] at h5 ⊢
    exact h5

theorem one (p : Prop) [Decidable p] (b0 c0 : Fin 8) (s t : ℤ) (x : ℝ) (y z : Fin 8 → ℝ) :
    ∑ b, ∑ c, x * y b * z c * (((if p ∧ b0 = b ∧ c0 = c then s * t else 0 : ℤ)) : ℝ) =
      if p then (x * ((s : ℝ) * y b0)) * ((t : ℝ) * z c0) else 0 := by
  by_cases hp : p
  · rw [Finset.sum_eq_single b0, Finset.sum_eq_single c0]
    · simp [hp]; ring
    · intro c _ hc; simp [Ne.symm hc]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Ne.symm hb]
    · simp
  · simp [hp]

theorem poly (x y z : Fin 8 → ℝ) (u : Fin 8) : (∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) * ((sg i j u : ℝ) * z (sig i j u)) else 0) =
      4 * ((∑ a, y a * z a) * x u - (∑ a, x a * z a) * y u) := by
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, if i < j then
      (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) * ((sg i j u : ℝ) * z (sig i j u)) else 0) =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * (((∑ i : Fin 8, ∑ j : Fin 8,
        if i < j ∧ sig i j a = b ∧ sig i j u = c then sg i j a * sg i j u else 0 : ℤ)) : ℝ) := by
    have h2 : ∀ i j : Fin 8, (if i < j then
        (∑ a, x a * ((sg i j a : ℝ) * y (sig i j a))) * ((sg i j u : ℝ) * z (sig i j u)) else 0) =
        ∑ a, ∑ b, ∑ c, x a * y b * z c * (((if i < j ∧ sig i j a = b ∧ sig i j u = c then
          sg i j a * sg i j u else 0 : ℤ)) : ℝ) := by
      intro i j
      rw [Finset.sum_congr rfl fun a _ => one (i < j) _ _ _ _ (x a) y z]
      split_ifs
      · rw [Finset.sum_mul]
      · simp
    simp only [h2, Int.cast_sum, Finset.mul_sum]
    have sw : ∀ f : Fin 8 → Fin 8 → Fin 8 → ℝ,
        ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
      intro f
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    calc _ = ∑ i, ∑ a, ∑ b, ∑ c, ∑ j, x a * y b * z c * (((if i < j ∧ sig i j a = b ∧
          sig i j u = c then sg i j a * sg i j u else 0 : ℤ)) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => sw _
      _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => sw _
  rw [h1]
  simp only [coef]
  have h3 : ∀ a b c : Fin 8, x a * y b * z c * (((4 * ((if b = c ∧ a = u then 1 else 0) -
      if a = c ∧ b = u then 1 else 0) : ℤ)) : ℝ) =
      4 * ((if b = c then (if a = u then x a * y b * z c else 0) else 0) -
        if a = c then (if b = u then x a * y b * z c else 0) else 0) := by
    intro a b c
    push_cast
    simp only [ite_and]
    split_ifs <;> ring
  simp only [h3, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp; ring
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp; ring

theorem sphere : ∃ S : Submodule ℝ Spinor, IsSphere S 4 ∧ Module.finrank ℝ S = 8 := by
  refine ⟨LinearMap.range emb, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨w, rfl⟩ u hu
    apply emb_out
    rintro a rfl
    exact hu (ps_even a)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    rw [curv_emb, emb_inner, emb_inner, ← map_smul, ← map_smul, ← map_sub, ← map_smul]
    congr 1
    funext u
    rw [poly]
    simp only [emb_ps, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  · rw [LinearMap.finrank_range_of_inj]
    · simp
    · intro x y h
      funext a
      rw [← emb_ps x a, h, emb_ps]

end W5F

theorem OMA.solution : type_of% @OMA.S_mo_385983_c2.main :=
  ⟨⟨W5F.clifford, W5F.symm', W5F.pres, W5F.rank⟩, W5F.bound, W5F.sphere⟩
