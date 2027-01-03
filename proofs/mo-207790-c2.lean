import OMAStatements.S_mo_207790_c2
import Mathlib

/-!
# Proof of mo-207790-c2 (group-homogeneous hyperplane sections G/P_i in H/P_j)

Source: https://mathoverflow.net/questions/207790 (nxir; comment by abx)
Parent statement on main: statements/mo-207790.lean by @AndrewG179 (PR #176465, commit d3bb3ae740)
Parent proof on main: first solved by @AndrewG179 (PR #176465, commit d3bb3ae740);
  shortened on main by @jacksundaynature (site receipt 18820, commit 011ec8d5ff)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `parentPart`: Conjunct (i) preserving the parent Plücker hyperplane section proof
   (adapted from @AndrewG179 / @jacksundaynature).
2. Section `linAlgHelpers`: Shared linear-algebra helpers (`embedLast` properties, `SLMat`
   group closure, column-completion to `SL(m, ℂ)` for 1 or 2 linearly independent vectors).
3. Section `sympGrass`: Conjunct (ii) for all `n ≥ 2` — nondegeneracy of `sympForm n`, Plücker
   hyperplane section `igrCone n = grassCone n ∩ {l = 0}`, `wedge2` group action, Darboux
   symplectic basis extension on nondegenerate subspaces, and explicit transitivity of
   `SL(2n, ℂ)` on `grassCone n` and `Sp(2n, ℂ)` on `igrCone n`.
4. Section `quadricFamily`: Conjunct (iii) for all `n ≥ 3` — orthonormal basis construction for
   the bilinear dot product on `ℂ^m`, Witt hyperbolic-pair lifting to `SO(m, ℂ)` transitivity on
   `quadricCone m`, and compatibility with `embedLast` on `quadricSlice n`.
5. Section `projFamily`: Conjunct (iv) for all `n ≥ 2` — hyperplane section and `SL(n, ℂ)` /
   `SL(n+1, ℂ)` transitivity on `projSlice n ⊂ projCone (n + 1)`.
-/

namespace OMA.P_mo_207790_c2

open OMA.S_mo_207790_c2

section parentPart

lemma parent_main :
    (∀ x, (∀ y, form x y = 0) → x = 0) ∧
      ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ lagr = grass ∩ {p | l p = 0} := by
  let l : W →ₗ[ℂ] ℂ :=
    { toFun := fun p => p 0 + p 5
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  refine ⟨fun x h => ?_, l,
    fun h => by
      have h1 := LinearMap.congr_fun h ![1, 0, 0, 0, 0, 0]
      simp [l] at h1,
    Set.ext fun p => ⟨?_, ?_⟩⟩
  · have h0 := h ![0, 1, 0, 0]
    have h1 := h ![1, 0, 0, 0]
    have h2 := h ![0, 0, 0, 1]
    have h3 := h ![0, 0, 1, 0]
    simp [form] at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp_all
  · rintro ⟨hn, x, y, rfl, h⟩
    refine ⟨⟨hn, x, y, rfl⟩, ?_⟩
    have hxy := h 1 0 0 1
    simp [l, form, pl, minor] at hxy ⊢
    linear_combination hxy
  · rintro ⟨⟨hn, x, y, rfl⟩, h⟩
    refine ⟨hn, x, y, rfl, fun a b c d => ?_⟩
    simp [l, form, pl, minor] at h ⊢
    linear_combination (a * d - b * c) * h

end parentPart

section linAlgHelpers

lemma SLMat_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ SLMat m) (hB : B ∈ SLMat m) : A * B ∈ SLMat m := by
  simp only [SLMat, Set.mem_ofPred_eq, Matrix.det_mul] at hA hB ⊢
  rw [hA, hB, mul_one]

lemma SLMat_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ SLMat m) :
    A⁻¹ ∈ SLMat m := by
  simp only [SLMat, Set.mem_ofPred_eq, Matrix.det_nonsing_inv] at hA ⊢
  rw [hA, Ring.inverse_one]

lemma SLMat_mul_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ SLMat m) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (by simp only [SLMat, Set.mem_ofPred_eq] at hA; rw [hA]; exact isUnit_one)

lemma SLMat_inv_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ SLMat m) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (by simp only [SLMat, Set.mem_ofPred_eq] at hA; rw [hA]; exact isUnit_one)

lemma mulVec_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    A.mulVec (Pi.single j 1) = fun i => A i j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma colMat_mulVec_single {m : ℕ} (cols : Fin m → (Fin m → ℂ)) (j : Fin m) :
    (Matrix.of fun i k => cols k i).mulVec (Pi.single j 1) = cols j := by
  rw [mulVec_single]
  rfl

lemma colMat_det_ne_zero_of_linearIndependent {m : ℕ} (cols : Fin m → (Fin m → ℂ))
    (hli : LinearIndependent ℂ cols) :
    (Matrix.of fun i k => cols k i).det ≠ 0 := by
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k => cols k i
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have hsub : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hsum : ∑ j : Fin m, (u - v) j • cols j = 0 := by
      ext i
      have hi := congrFun hsub i
      simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have h0 := (Fintype.linearIndependent_iff.mp hli) (u - v) hsum
    ext j
    exact sub_eq_zero.mp (h0 j)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

lemma SL_exists_col0 {m : ℕ} (hm : 2 ≤ m) {v : Fin m → ℂ} (hv : v ≠ 0) :
    ∃ A ∈ SLMat m, A.mulVec (Pi.single ⟨0, by omega⟩ 1) = v := by
  let S₀ : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ {v}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S₀
  have hfinS0 : Module.finrank ℂ S₀ = 1 := finrank_span_singleton hv
  have hfinAdd : Module.finrank ℂ S₀ + Module.finrank ℂ W = m := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fin_fun]
  have hfinW : Module.finrank ℂ W = m - 1 := by omega
  let bW := Module.finBasisOfFinrankEq ℂ W hfinW
  let cols : Fin m → (Fin m → ℂ) := fun j =>
    if hj : j.1 = 0 then v else (bW ⟨j.1 - 1, by omega⟩ : Fin m → ℂ)
  have hli : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : c ⟨0, by omega⟩ • v +
        ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), c j • cols j = 0 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j => c j • cols j)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin m))).symm
      rw [h1] at hc
      simpa [cols] using hc
    have hmemS0 : c ⟨0, by omega⟩ • v ∈ S₀ :=
      Submodule.smul_mem S₀ _ (Submodule.subset_span rfl)
    have hmemW : (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), c j • cols j) ∈ W := by
      refine Submodule.sum_mem W fun j hj => ?_
      have hj0 : j.1 ≠ 0 := by
        intro h0
        exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hcj : cols j = (bW ⟨j.1 - 1, by omega⟩ : Fin m → ℂ) := dif_neg hj0
      rw [hcj]
      exact Submodule.smul_mem W _ (bW ⟨j.1 - 1, by omega⟩).2
    have hboth : c ⟨0, by omega⟩ • v ∈ W := by
      have heq : c ⟨0, by omega⟩ • v =
          -(∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), c j • cols j) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]
      exact Submodule.neg_mem W hmemW
    have hv0 : c ⟨0, by omega⟩ • v = 0 := by
      have hinf : c ⟨0, by omega⟩ • v ∈ S₀ ⊓ W := ⟨hmemS0, hboth⟩
      rw [hW.inf_eq_bot] at hinf
      exact hinf
    have hc0 : c ⟨0, by omega⟩ = 0 := (smul_eq_zero.mp hv0).resolve_right hv
    have hWsum0 : ∑ i : Fin (m - 1), c ⟨i.1 + 1, by omega⟩ • bW i = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [hc0, zero_smul, zero_add] at hsplit
      rw [← hsplit]
      refine Finset.sum_bij (fun (i : Fin (m - 1)) _ => (⟨i.1 + 1, by omega⟩ : Fin m))
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by simp [Fin.ext_iff] at h, Finset.mem_univ _⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega))
        (fun j hj => by
          have hj0 : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ => by simp [cols])
    have hcW := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
      (fun i : Fin (m - 1) => c ⟨i.1 + 1, by omega⟩) hWsum0
    intro j
    by_cases hj : j.1 = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [this]
      exact hc0
    · have : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]
      exact hcW ⟨j.1 - 1, by omega⟩
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k => cols k i
  have hdet : A.det ≠ 0 := colMat_det_ne_zero_of_linearIndependent cols hli
  let j₁ : Fin m := ⟨1, by omega⟩
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j => if j = j₁ then A.det⁻¹ else 1
  refine ⟨A * D, ?_, ?_⟩
  · show (A * D).det = 1
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ j : Fin m, if j = j₁ then A.det⁻¹ else 1) = A.det⁻¹ := by
      rw [Finset.prod_eq_single j₁]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    rw [hprod, mul_inv_cancel₀ hdet]
  · rw [← Matrix.mulVec_mulVec]
    have hD0 : D.mulVec (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨0, by omega⟩ 1 := by
      ext i
      simp only [D, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        have hne : (⟨0, by omega⟩ : Fin m) ≠ j₁ := fun h => by simp [j₁, Fin.ext_iff] at h
        simp [hne]
      · simp [hi]
    rw [hD0, colMat_mulVec_single]
    simp [cols]

lemma SL_exists_col01 {m : ℕ} (hm : 3 ≤ m) {x y : Fin m → ℂ}
    (hli2 : ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ A ∈ SLMat m,
      A.mulVec (Pi.single ⟨0, by omega⟩ 1) = x ∧
      A.mulVec (Pi.single ⟨1, by omega⟩ 1) = y := by
  let S₀ : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ {x, y}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S₀
  have hpair_li : LinearIndependent ℂ (![x, y] : Fin 2 → (Fin m → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
    have ⟨h0, h2⟩ := hli2 (c 0) (c 1) h1
    intro i
    fin_cases i
    · exact h0
    · exact h2
  have hfinS0 : Module.finrank ℂ S₀ = 2 := by
    have hrange : Submodule.span ℂ (Set.range (![x, y] : Fin 2 → (Fin m → ℂ))) = S₀ := by
      congr 1
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hrange, finrank_span_eq_card hpair_li, Fintype.card_fin]
  have hfinAdd : Module.finrank ℂ S₀ + Module.finrank ℂ W = m := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fin_fun]
  have hfinW : Module.finrank ℂ W = m - 2 := by omega
  let bW := Module.finBasisOfFinrankEq ℂ W hfinW
  let cols : Fin m → (Fin m → ℂ) := fun j =>
    if hj0 : j.1 = 0 then x
    else if hj1 : j.1 = 1 then y
    else (bW ⟨j.1 - 2, by omega⟩ : Fin m → ℂ)
  have hli : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
    have hsplit : (c i0 • x + c i1 • y) +
        ∑ j ∈ (Finset.univ.erase i0).erase i1, c j • cols j = 0 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j => c j • cols j)
        (Finset.mem_univ i0)).symm
      have hi1mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i0) (fun j => c j • cols j) hi1mem).symm
      rw [h1, h2] at hc
      have hc0 : cols i0 = x := by simp [cols, i0]
      have hc1 : cols i1 = y := by simp [cols, i1]
      rw [hc0, hc1, ← add_assoc] at hc
      exact hc
    have hmemS0 : c i0 • x + c i1 • y ∈ S₀ :=
      Submodule.add_mem S₀
        (Submodule.smul_mem S₀ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem S₀ _ (Submodule.subset_span (by simp)))
    have hmemW : (∑ j ∈ (Finset.univ.erase i0).erase i1, c j • cols j) ∈ W := by
      refine Submodule.sum_mem W fun j hj => ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj0' : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
      have hj1' : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
      have hcj : cols j = (bW ⟨j.1 - 2, by omega⟩ : Fin m → ℂ) := by
        simp [cols, hj0', hj1']
      rw [hcj]
      exact Submodule.smul_mem W _ (bW ⟨j.1 - 2, by omega⟩).2
    have hboth : c i0 • x + c i1 • y ∈ W := by
      have heq : c i0 • x + c i1 • y =
          -(∑ j ∈ (Finset.univ.erase i0).erase i1, c j • cols j) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]
      exact Submodule.neg_mem W hmemW
    have hxy0 : c i0 • x + c i1 • y = 0 := by
      have hinf : c i0 • x + c i1 • y ∈ S₀ ⊓ W := ⟨hmemS0, hboth⟩
      rw [hW.inf_eq_bot] at hinf
      exact hinf
    obtain ⟨hc0, hc1⟩ := hli2 (c i0) (c i1) hxy0
    have hWsum0 : ∑ k : Fin (m - 2), c ⟨k.1 + 2, by omega⟩ • bW k = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [hxy0, zero_add] at hsplit
      rw [← hsplit]
      refine Finset.sum_bij (fun (k : Fin (m - 2)) _ => (⟨k.1 + 2, by omega⟩ : Fin m))
        (fun k _ => Finset.mem_erase.mpr
          ⟨fun h => by simp [i1, Fin.ext_iff] at h,
           Finset.mem_erase.mpr ⟨fun h => by simp [i0, Fin.ext_iff] at h, Finset.mem_univ _⟩⟩)
        (fun k₁ _ k₂ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega))
        (fun j hj => by
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0' : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          have hj1' : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
          exact ⟨⟨j.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun k _ => by simp [cols])
    have hcW := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
      (fun k : Fin (m - 2) => c ⟨k.1 + 2, by omega⟩) hWsum0
    intro j
    by_cases hj0 : j.1 = 0
    · have : j = i0 := Fin.ext hj0; rw [this]; exact hc0
    · by_cases hj1 : j.1 = 1
      · have : j = i1 := Fin.ext hj1; rw [this]; exact hc1
      · have : j = ⟨(j.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]
        exact hcW ⟨j.1 - 2, by omega⟩
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k => cols k i
  have hdet : A.det ≠ 0 := colMat_det_ne_zero_of_linearIndependent cols hli
  let j₂ : Fin m := ⟨2, by omega⟩
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j => if j = j₂ then A.det⁻¹ else 1
  refine ⟨A * D, ?_, ?_, ?_⟩
  · show (A * D).det = 1
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ j : Fin m, if j = j₂ then A.det⁻¹ else 1) = A.det⁻¹ := by
      rw [Finset.prod_eq_single j₂]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    rw [hprod, mul_inv_cancel₀ hdet]
  · rw [← Matrix.mulVec_mulVec]
    have hD0 : D.mulVec (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨0, by omega⟩ 1 := by
      ext i
      simp only [D, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        have hne : (⟨0, by omega⟩ : Fin m) ≠ j₂ := fun h => by simp [j₂, Fin.ext_iff] at h
        simp [hne]
      · simp [hi]
    rw [hD0, colMat_mulVec_single]
    simp [cols]
  · rw [← Matrix.mulVec_mulVec]
    have hD1 : D.mulVec (Pi.single ⟨1, by omega⟩ 1) = Pi.single ⟨1, by omega⟩ 1 := by
      ext i
      simp only [D, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hi : i = ⟨1, by omega⟩
      · subst hi
        have hne : (⟨1, by omega⟩ : Fin m) ≠ j₂ := fun h => by simp [j₂, Fin.ext_iff] at h
        simp [hne]
      · simp [hi]
    rw [hD1, colMat_mulVec_single]
    simp [cols]

lemma embedLast_mulVec_snoc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    (embedLast n A).mulVec (Fin.snoc u 0) = Fin.snoc (A.mulVec u) 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < n
  · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hi_eq, Fin.snoc_castSucc]
    simp only [embedLast, Matrix.of_apply, Fin.val_castSucc, hi, ↓reduceDIte, Fin.snoc_last,
      mul_zero, add_zero]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2, Fin.snoc_castSucc]
  · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
    rw [hi_eq, Fin.snoc_last]
    simp only [embedLast, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      Fin.snoc_last, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    simp [hne]

lemma embedLast_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (embedLast n A).det = A.det := by
  rw [Matrix.det_succ_row (embedLast n A) (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : ℂ) ^ ((Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1) = 1 := by
      have : (Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1 = 2 * n := by
        simp [two_mul]
      rw [this, pow_mul, neg_one_sq, one_pow]
    have hentry : embedLast n A (Fin.last n) (Fin.last n) = 1 := by
      simp [embedLast]
    have hsub : (embedLast n A).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = A := by
      ext i j
      simp [embedLast, Fin.succAbove_last, i.2, j.2]
    rw [hsign, hentry, hsub, one_mul, one_mul]
  · intro j _ hjne
    have hentry : embedLast n A (Fin.last n) j = 0 := by
      simp [embedLast, hjne]
    rw [hentry, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h

lemma embedLast_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.transpose * A = 1) :
    (embedLast n A).transpose * embedLast n A = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · have hne : (⟨i.1, hi⟩ : Fin n) = ⟨j.1, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
    have h1 := congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.transpose_apply, embedLast, Matrix.of_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte, Matrix.one_apply]
    have hne_i : i ≠ Fin.last n := fun h => by subst h; simp at hi
    have hne_j : j ≠ Fin.last n := fun h => by subst h; simp at hj
    simp only [hne_i, hne_j, ↓reduceIte, mul_zero, add_zero]
    have h1' : (∑ k : Fin n, A.transpose ⟨i.1, hi⟩ k * A k ⟨j.1, hj⟩) = if i = j then 1 else 0 := by
      simpa [hne] using h1
    rw [← h1']
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.2, hi, hj]
  · have hj_last : j = Fin.last n := Fin.ext (by have := j.2; simp [Fin.last]; omega)
    have hne_ij : i ≠ j := fun h => by subst h; exact hj hi
    subst hj_last
    simp only [Matrix.transpose_apply, embedLast, Matrix.of_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte, Matrix.one_apply, hne_ij, ↓reduceIte]
    simp only [zero_mul, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [k.2]
  · have hi_last : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
    have hne_ij : i ≠ j := fun h => by subst h; exact hi hj
    subst hi_last
    simp only [Matrix.transpose_apply, embedLast, Matrix.of_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte, Matrix.one_apply, hne_ij, ↓reduceIte]
    have hne_j : j ≠ Fin.last n := hne_ij.symm
    simp only [hne_j, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [k.2]
  · have hi_last : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
    have hj_last : j = Fin.last n := Fin.ext (by have := j.2; simp [Fin.last]; omega)
    subst hi_last hj_last
    simp only [Matrix.transpose_apply, embedLast, Matrix.of_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte, ↓reduceIte, mul_one, Matrix.one_apply_eq]
    have hz : ∑ k : Fin n, (0 : ℂ) * 0 = 0 := by simp
    calc (∑ k : Fin n,
          (if hk : (k.castSucc : Fin (n + 1)).1 < n then (0 : ℂ) else 1) *
          (if hk : (k.castSucc : Fin (n + 1)).1 < n then (0 : ℂ) else 1)) + 1
        = (∑ k : Fin n, (0 : ℂ) * 0) + 1 := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      _ = 1 := by rw [hz, zero_add]

end linAlgHelpers

section sympGrass

lemma sympForm_alt (n : ℕ) (x : Fin (2 * n) → ℂ) : sympForm n x x = 0 := by
  simp only [sympForm]
  refine Finset.sum_eq_zero fun k _ => by ring

lemma sympForm_skew (n : ℕ) (x y : Fin (2 * n) → ℂ) :
    sympForm n x y = -sympForm n y x := by
  simp only [sympForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma sympForm_add_left (n : ℕ) (x₁ x₂ y : Fin (2 * n) → ℂ) :
    sympForm n (x₁ + x₂) y = sympForm n x₁ y + sympForm n x₂ y := by
  simp only [sympForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma sympForm_add_right (n : ℕ) (x y₁ y₂ : Fin (2 * n) → ℂ) :
    sympForm n x (y₁ + y₂) = sympForm n x y₁ + sympForm n x y₂ := by
  simp only [sympForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma sympForm_smul_left (n : ℕ) (c : ℂ) (x y : Fin (2 * n) → ℂ) :
    sympForm n (c • x) y = c * sympForm n x y := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma sympForm_smul_right (n : ℕ) (c : ℂ) (x y : Fin (2 * n) → ℂ) :
    sympForm n x (c • y) = c * sympForm n x y := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma sympForm_sub_left (n : ℕ) (x₁ x₂ y : Fin (2 * n) → ℂ) :
    sympForm n (x₁ - x₂) y = sympForm n x₁ y - sympForm n x₂ y := by
  rw [sub_eq_add_neg, sympForm_add_left, ← neg_one_smul ℂ x₂, sympForm_smul_left]
  ring

lemma sympForm_sub_right (n : ℕ) (x y₁ y₂ : Fin (2 * n) → ℂ) :
    sympForm n x (y₁ - y₂) = sympForm n x y₁ - sympForm n x y₂ := by
  rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul ℂ y₂, sympForm_smul_right]
  ring

lemma sympForm_sum_left {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → (Fin (2 * n) → ℂ))
    (y : Fin (2 * n) → ℂ) :
    sympForm n (∑ i ∈ s, f i) y = ∑ i ∈ s, sympForm n (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [sympForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sympForm_add_left, ih]

lemma sympForm_sum_right {ι : Type*} (n : ℕ) (s : Finset ι) (x : Fin (2 * n) → ℂ)
    (g : ι → (Fin (2 * n) → ℂ)) :
    sympForm n x (∑ i ∈ s, g i) = ∑ i ∈ s, sympForm n x (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sympForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sympForm_add_right, ih]

lemma sympForm_nondeg (n : ℕ) (x : Fin (2 * n) → ℂ) (hx : ∀ y, sympForm n x y = 0) :
    x = 0 := by
  ext i
  rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
  · have hk_lt : k < n := by omega
    have h1 := hx (Pi.single ⟨2 * k + 1, by omega⟩ 1)
    simp only [sympForm] at h1
    rw [Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin n)] at h1
    · have hne : (⟨2 * k, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k + 1, by omega⟩ :=
        fun h => by simp [Fin.ext_iff] at h
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, sub_zero] at h1
      have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext hk
      rw [hi_eq]
      exact h1
    · intro j _ hjne
      have h1ne : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k + 1, by omega⟩ :=
        fun h => hjne (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have h2ne : (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k + 1, by omega⟩ :=
        fun h => by simp [Fin.ext_iff] at h; omega
      simp [Pi.single_eq_of_ne h1ne, Pi.single_eq_of_ne h2ne]
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk_lt⟩ : Fin n)) h
  · have hk_lt : k < n := by omega
    have h1 := hx (Pi.single ⟨2 * k, by omega⟩ 1)
    simp only [sympForm] at h1
    rw [Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin n)] at h1
    · have hne : (⟨2 * k + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k, by omega⟩ :=
        fun h => by simp [Fin.ext_iff] at h
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, zero_sub,
        neg_eq_zero] at h1
      have hi_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      rw [hi_eq]
      exact h1
    · intro j _ hjne
      have h1ne : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k, by omega⟩ :=
        fun h => by simp [Fin.ext_iff] at h; omega
      have h2ne : (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * k, by omega⟩ :=
        fun h => hjne (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      simp [Pi.single_eq_of_ne h1ne, Pi.single_eq_of_ne h2ne]
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk_lt⟩ : Fin n)) h

lemma wedge2_plN {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (x y : Fin (2 * n) → ℂ) :
    wedge2 A (plN n x y) = plN n (A.mulVec x) (A.mulVec y) := by
  ext ⟨i, j⟩
  simp only [wedge2, plN, Matrix.mulVec, dotProduct]
  have h1 : (∑ k : Fin (2 * n), ∑ l : Fin (2 * n), A i k * A j l * (x k * y l - x l * y k)) =
      (∑ k : Fin (2 * n), ∑ l : Fin (2 * n), (A i k * x k) * (A j l * y l)) -
      (∑ k : Fin (2 * n), ∑ l : Fin (2 * n), (A i k * y k) * (A j l * x l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  have h2 : (∑ k : Fin (2 * n), A i k * x k) * (∑ l : Fin (2 * n), A j l * y l) =
      ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), (A i k * x k) * (A j l * y l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  have h3 : (∑ l : Fin (2 * n), A j l * x l) * (∑ k : Fin (2 * n), A i k * y k) =
      ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), (A i k * y k) * (A j l * x l) := by
    rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  rw [h2, h3]

lemma wedge2_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (p : Fin m × Fin m → ℂ) :
    wedge2 (A * B) p = wedge2 A (wedge2 B p) := by
  ext ⟨i, j⟩
  simp only [wedge2, Matrix.mul_apply]
  have h1 : ∀ k l : Fin m,
      (∑ r : Fin m, A i r * B r k) * (∑ s : Fin m, A j s * B s l) * p (k, l) =
      ∑ r : Fin m, ∑ s : Fin m, A i r * A j s * (B r k * B s l * p (k, l)) := by
    intro k l
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma wedge2_one {m : ℕ} (p : Fin m × Fin m → ℂ) : wedge2 (1 : Matrix (Fin m) (Fin m) ℂ) p = p := by
  ext ⟨i, j⟩
  simp only [wedge2, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma wedge2_ne_zero_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnit A.det)
    {p : Fin m × Fin m → ℂ} (hp : p ≠ 0) : wedge2 A p ≠ 0 := by
  intro h0
  apply hp
  have h1 := congrArg (wedge2 A⁻¹) h0
  rw [← wedge2_mul, Matrix.nonsing_inv_mul A hA, wedge2_one] at h1
  have h2 : wedge2 A⁻¹ 0 = 0 := by ext ⟨i, j⟩; simp [wedge2]
  exact h1.trans h2

lemma SpMat_mul {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hA : A ∈ SpMat n) (hB : B ∈ SpMat n) : A * B ∈ SpMat n := by
  refine ⟨by rw [Matrix.det_mul]; exact hA.1.mul hB.1, fun x y => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA.2, hB.2]

lemma SpMat_inv {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hA : A ∈ SpMat n) : A⁻¹ ∈ SpMat n := by
  have hdet : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hA.1.ringInverse
  refine ⟨hdet, fun x y => ?_⟩
  have h1 := hA.2 (A⁻¹.mulVec x) (A⁻¹.mulVec y)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.1,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1.symm

lemma SpMat_of_preserves {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hpres : ∀ x y, sympForm n (A.mulVec x) (A.mulVec y) = sympForm n x y) :
    A ∈ SpMat n := by
  refine ⟨?_, hpres⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have h0 : u - v = 0 := by
    apply sympForm_nondeg n
    intro y
    rw [← hpres (u - v) y, hsub]
    simp [sympForm]
  exact sub_eq_zero.mp h0

lemma plN_linearIndependent {n : ℕ} {x y : Fin (2 * n) → ℂ} (hp : plN n x y ≠ 0) :
    ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    by_contra hb
    have hy0 : y = 0 := by
      rw [ha, zero_smul, zero_add] at hab
      exact (smul_eq_zero.mp hab).resolve_left hb
    apply hp
    ext ⟨i, j⟩
    simp [plN, hy0]
  · exfalso
    have hx : x = (-(a⁻¹ * b)) • y := by
      have h1 : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hab
      have h2 := congrArg (fun v : Fin (2 * n) → ℂ => a⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_neg] at h2
      simpa [neg_smul] using h2
    apply hp
    ext ⟨i, j⟩
    rw [hx]
    simp only [plN, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

lemma darboux_basis (n : ℕ) :
    ∀ k : ℕ, ∀ U : Submodule ℂ (Fin (2 * n) → ℂ),
      Module.finrank ℂ U = 2 * k →
      (∀ x ∈ U, (∀ y ∈ U, sympForm n x y = 0) → x = 0) →
      ∃ f g : Fin k → (Fin (2 * n) → ℂ),
        (∀ i, f i ∈ U ∧ g i ∈ U) ∧
        (∀ i j, sympForm n (f i) (f j) = 0 ∧ sympForm n (g i) (g j) = 0) ∧
        (∀ i j, sympForm n (f i) (g j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro U _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro U hfin hnd
    have hne : ∃ a ∈ U, a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : U = ⊥ := (Submodule.eq_bot_iff U).mpr hall
      rw [hbot, finrank_bot] at hfin
      omega
    obtain ⟨a, haU, ha0⟩ := hne
    have hb_ex : ∃ b₀ ∈ U, sympForm n a b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha0 (hnd a haU hall)
    obtain ⟨b₀, hb₀U, hab₀⟩ := hb_ex
    let b : Fin (2 * n) → ℂ := (sympForm n a b₀)⁻¹ • b₀
    have hbU : b ∈ U := Submodule.smul_mem U _ hb₀U
    have hab : sympForm n a b = 1 := by
      dsimp only [b]
      rw [sympForm_smul_right, inv_mul_cancel₀ hab₀]
    have hba : sympForm n b a = -1 := by rw [sympForm_skew, hab]
    let Φ : U →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun z => ![sympForm n a z.1, sympForm n b z.1]
        map_add' := fun z₁ z₂ => by
          ext i; fin_cases i <;> simp [sympForm_add_right]
        map_smul' := fun c z => by
          ext i; fin_cases i <;> simp [sympForm_smul_right] }
    have hsurj : Function.Surjective Φ := by
      intro w
      refine ⟨⟨w 0 • b - w 1 • a, Submodule.sub_mem U (Submodule.smul_mem U _ hbU)
        (Submodule.smul_mem U _ haU)⟩, ?_⟩
      ext i
      fin_cases i
      · simp [Φ, sympForm_sub_right, sympForm_smul_right, hab, sympForm_alt]
      · simp [Φ, sympForm_sub_right, sympForm_smul_right, hba, sympForm_alt]
    have hfinKer : Module.finrank ℂ (LinearMap.ker Φ) = 2 * k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      have hrg : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrg, finrank_top, Module.finrank_fin_fun, hfin] at hrn
      omega
    let U' : Submodule ℂ (Fin (2 * n) → ℂ) := (LinearMap.ker Φ).map U.subtype
    have hfinU' : Module.finrank ℂ U' = 2 * k := by
      rw [← hfinKer]
      exact (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U)
        (LinearMap.ker Φ)).symm.finrank_eq
    have hmemU' : ∀ z : Fin (2 * n) → ℂ, z ∈ U' ↔ z ∈ U ∧ sympForm n a z = 0 ∧ sympForm n b z = 0 := by
      intro z
      constructor
      · rintro ⟨⟨w, hwU⟩, hwK, rfl⟩
        have h0 : Φ ⟨w, hwU⟩ = 0 := hwK
        have h00 := congrFun h0 0
        have h01 := congrFun h0 1
        simp [Φ] at h00 h01
        exact ⟨hwU, h00, h01⟩
      · rintro ⟨hzU, hza, hzb⟩
        refine ⟨⟨z, hzU⟩, ?_, rfl⟩
        show Φ ⟨z, hzU⟩ = 0
        ext i; fin_cases i <;> simp [Φ, hza, hzb]
    have hndU' : ∀ x ∈ U', (∀ y ∈ U', sympForm n x y = 0) → x = 0 := by
      intro x hxU' hxorth
      obtain ⟨hxU, hxa, hxb⟩ := (hmemU' x).mp hxU'
      apply hnd x hxU
      intro y hyU
      let y' : Fin (2 * n) → ℂ := y - sympForm n a y • b + sympForm n b y • a
      have hy'U' : y' ∈ U' := by
        rw [hmemU']
        refine ⟨Submodule.add_mem U (Submodule.sub_mem U hyU (Submodule.smul_mem U _ hbU))
          (Submodule.smul_mem U _ haU), ?_, ?_⟩
        · simp [y', sympForm_add_right, sympForm_sub_right, sympForm_smul_right, hab, sympForm_alt]
        · simp [y', sympForm_add_right, sympForm_sub_right, sympForm_smul_right, hba, sympForm_alt]
      have hy_decomp : y = y' + sympForm n a y • b - sympForm n b y • a := by
        dsimp only [y']; abel
      rw [hy_decomp, sympForm_sub_right, sympForm_add_right,
        sympForm_smul_right n (sympForm n a y) x b,
        sympForm_smul_right n (sympForm n b y) x a,
        hxorth y' hy'U', sympForm_skew n x b, hxb, sympForm_skew n x a, hxa]
      ring
    obtain ⟨f', g', hmem', hzero', hpair'⟩ := ih U' hfinU' hndU'
    refine ⟨Fin.cons a f', Fin.cons b g', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨haU, hbU⟩ (fun j => ?_) i
      exact ⟨((hmemU' _).mp (hmem' j).1).1, ((hmemU' _).mp (hmem' j).2).1⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact ⟨sympForm_alt n a, sympForm_alt n b⟩
      · exact ⟨((hmemU' _).mp (hmem' j').1).2.1, ((hmemU' _).mp (hmem' j').2).2.2⟩
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [sympForm_skew n (f' i') a, sympForm_skew n (g' i') b]
        simp [((hmemU' _).mp (hmem' i').1).2.1, ((hmemU' _).mp (hmem' i').2).2.2]
      · exact hzero' i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hab]
      · simp [(Fin.succ_ne_zero j').symm, ((hmemU' _).mp (hmem' j').2).2.1]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [sympForm_skew n (f' i') b]
        simp [Fin.succ_ne_zero, ((hmemU' _).mp (hmem' i').1).2.2]
      · simpa [Fin.succ_inj] using hpair' i' j'

lemma SpMat_of_sympBasis {n : ℕ} (f g : Fin n → (Fin (2 * n) → ℂ))
    (hzero : ∀ i j, sympForm n (f i) (f j) = 0 ∧ sympForm n (g i) (g j) = 0)
    (hpair : ∀ i j, sympForm n (f i) (g j) = if i = j then 1 else 0) :
    let cols : Fin (2 * n) → (Fin (2 * n) → ℂ) := fun j =>
      if j.1 % 2 = 0 then f ⟨j.1 / 2, by omega⟩ else g ⟨j.1 / 2, by omega⟩
    let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := Matrix.of fun i k => cols k i
    A ∈ SpMat n ∧
      (∀ k : Fin n, A.mulVec (Pi.single ⟨2 * k.1, by omega⟩ 1) = f k) ∧
      (∀ k : Fin n, A.mulVec (Pi.single ⟨2 * k.1 + 1, by omega⟩ 1) = g k) := by
  intro cols A
  have hcol_even : ∀ k : Fin n, cols ⟨2 * k.1, by omega⟩ = f k := by
    intro k
    have hmod : (2 * k.1) % 2 = 0 := by omega
    have hdiv : (2 * k.1) / 2 = k.1 := by omega
    simp only [cols, hmod, ↓reduceIte]
    congr 1
    exact Fin.ext hdiv
  have hcol_odd : ∀ k : Fin n, cols ⟨2 * k.1 + 1, by omega⟩ = g k := by
    intro k
    have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
    simp only [cols, hmod, ↓reduceIte]
    congr 1
    exact Fin.ext hdiv
  have hmul : ∀ u : Fin (2 * n) → ℂ,
      A.mulVec u = ∑ k : Fin n,
        (u ⟨2 * k.1, by omega⟩ • f k + u ⟨2 * k.1 + 1, by omega⟩ • g k) := by
    intro u
    have hsum_all : A.mulVec u = ∑ j : Fin (2 * n), u j • cols j := by
      ext i
      simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum_all]
    have hbij : (∑ j : Fin (2 * n), u j • cols j) =
        ∑ k : Fin n, (u ⟨2 * k.1, by omega⟩ • cols ⟨2 * k.1, by omega⟩ +
          u ⟨2 * k.1 + 1, by omega⟩ • cols ⟨2 * k.1 + 1, by omega⟩) := by
      let ev : Fin n → Fin (2 * n) := fun k => ⟨2 * k.1, by omega⟩
      let od : Fin n → Fin (2 * n) := fun k => ⟨2 * k.1 + 1, by omega⟩
      let sE : Finset (Fin (2 * n)) := Finset.univ.filter fun j => j.1 % 2 = 0
      let sO : Finset (Fin (2 * n)) := Finset.univ.filter fun j => j.1 % 2 ≠ 0
      have hdisj : Disjoint sE sO := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : sE ∪ sO = Finset.univ := by
        ext j; simp only [sE, sO, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun j _ => (⟨j.1 / 2, by omega⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by simp [Fin.ext_iff] at h; omega))
          (fun k _ => ⟨ev k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ev]⟩,
            Fin.ext (by simp [ev])⟩)
          (fun j hj => by
            have h1 := (Finset.mem_filter.mp hj).2
            have heq : j = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [heq])
      · refine Finset.sum_bij (fun j _ => (⟨j.1 / 2, by omega⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by simp [Fin.ext_iff] at h; omega))
          (fun k _ => ⟨od k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [od]⟩,
            Fin.ext (by simp [od]; omega)⟩)
          (fun j hj => by
            have h1 := (Finset.mem_filter.mp hj).2
            have heq : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [heq])
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => by rw [hcol_even k, hcol_odd k]
  refine ⟨SpMat_of_preserves fun u v => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hmul u, hmul v, sympForm_sum_left]
    conv_rhs => simp only [sympForm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sympForm_sum_right, Finset.sum_eq_single k]
    · rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
        sympForm_smul_left, sympForm_smul_left, sympForm_smul_left, sympForm_smul_left,
        sympForm_smul_right, sympForm_smul_right, sympForm_smul_right, sympForm_smul_right,
        (hzero k k).1, (hzero k k).2, hpair k k, sympForm_skew n (g k) (f k), hpair k k]
      simp
      ring
    · intro l _ hne
      rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
        sympForm_smul_left, sympForm_smul_left, sympForm_smul_left, sympForm_smul_left,
        sympForm_smul_right, sympForm_smul_right, sympForm_smul_right, sympForm_smul_right,
        (hzero k l).1, (hzero k l).2, hpair k l, sympForm_skew n (g k) (f l), hpair l k]
      simp [hne, hne.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [colMat_mulVec_single, hcol_even k]
  · rw [colMat_mulVec_single, hcol_odd k]

lemma Sp_exists_col02 {n : ℕ} (hn : 2 ≤ n) {x y : Fin (2 * n) → ℂ}
    (hli2 : ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (hiso : sympForm n x y = 0) :
    ∃ A ∈ SpMat n,
      A.mulVec (Pi.single ⟨0, by omega⟩ 1) = x ∧
      A.mulVec (Pi.single ⟨2, by omega⟩ 1) = y := by
  let Φ : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![sympForm n x v, sympForm n y v]
      map_add' := fun v₁ v₂ => by ext i; fin_cases i <;> simp [sympForm_add_right]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [sympForm_smul_right] }
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : Module.finrank ℂ (LinearMap.range Φ) < 2 := by
      have hle := Submodule.finrank_lt hne
      simpa [Module.finrank_fin_fun] using hle
    have hdual : ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∀ z ∈ LinearMap.range Φ, c 0 * z 0 + c 1 * z 1 = 0 := by
      by_cases hbot : LinearMap.range Φ = ⊥
      · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, fun z hz => ?_⟩
        rw [hbot, Submodule.mem_bot] at hz
        simp [hz]
      · have hne_rg : ∃ z ∈ LinearMap.range Φ, z ≠ 0 := by
          by_contra hall; push Not at hall; exact hbot ((Submodule.eq_bot_iff _).mpr hall)
        obtain ⟨z₀, hz₀rg, hz₀ne⟩ := hne_rg
        have hfin1 : Module.finrank ℂ (LinearMap.range Φ) = 1 := by
          have hpos : 0 < Module.finrank ℂ (LinearMap.range Φ) := by
            by_contra h0
            have hbot' : LinearMap.range Φ = ⊥ :=
              Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
            exact hbot hbot'
          omega
        have hspan : LinearMap.range Φ = Submodule.span ℂ {z₀} := by
          symm
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_singleton_le_iff_mem]; exact hz₀rg
          · rw [finrank_span_singleton hz₀ne, hfin1]
        refine ⟨![z₀ 1, -z₀ 0], ?_, fun z hz => ?_⟩
        · intro h0
          apply hz₀ne
          ext i
          fin_cases i
          · have := congrFun h0 1; simpa using this
          · have := congrFun h0 0; simpa using this
        · rw [hspan, Submodule.mem_span_singleton] at hz
          obtain ⟨t, rfl⟩ := hz
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.smul_apply, smul_eq_mul]
          ring
    obtain ⟨c, hc0, hcorth⟩ := hdual
    have hcomb : c 0 • x + c 1 • y = 0 := by
      apply sympForm_nondeg n
      intro v
      have h1 := hcorth (Φ v) ⟨v, rfl⟩
      rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left]
      simpa [Φ] using h1
    obtain ⟨h0, h1⟩ := hli2 (c 0) (c 1) hcomb
    apply hc0
    ext i; fin_cases i <;> assumption
  obtain ⟨g₀, hg₀⟩ := hΦ_surj ![1, 0]
  obtain ⟨g₁', hg₁'⟩ := hΦ_surj ![0, 1]
  have hxg0 : sympForm n x g₀ = 1 := by simpa [Φ] using congrFun hg₀ 0
  have hyg0 : sympForm n y g₀ = 0 := by simpa [Φ] using congrFun hg₀ 1
  have hxg1' : sympForm n x g₁' = 0 := by simpa [Φ] using congrFun hg₁' 0
  have hyg1' : sympForm n y g₁' = 1 := by simpa [Φ] using congrFun hg₁' 1
  let g₁ : Fin (2 * n) → ℂ := g₁' + sympForm n g₀ g₁' • x
  have hxg1 : sympForm n x g₁ = 0 := by
    simp [g₁, sympForm_add_right, sympForm_smul_right, hxg1', sympForm_alt]
  have hyg1 : sympForm n y g₁ = 1 := by
    simp [g₁, sympForm_add_right, sympForm_smul_right, hyg1', sympForm_skew n y x, hiso]
  have hg0g1 : sympForm n g₀ g₁ = 0 := by
    rw [sympForm_add_right, sympForm_smul_right, sympForm_skew n g₀ x, hxg0]
    ring
  let Ψ : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v => ![sympForm n x v, sympForm n g₀ v, sympForm n y v, sympForm n g₁ v]
      map_add' := fun v₁ v₂ => by ext i; fin_cases i <;> simp [sympForm_add_right]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [sympForm_smul_right] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro w
    refine ⟨w 0 • g₀ - w 1 • x + w 2 • g₁ - w 3 • y, ?_⟩
    ext i
    fin_cases i
    · simp [Ψ, sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
        hxg0, hxg1, hiso, sympForm_alt]
    · simp [Ψ, sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
        sympForm_skew n g₀ x, hxg0, hg0g1, sympForm_skew n g₀ y, hyg0, sympForm_alt]
    · simp [Ψ, sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
        hyg0, sympForm_skew n y x, hiso, hyg1, sympForm_alt]
    · simp [Ψ, sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
        sympForm_skew n g₁ g₀, hg0g1, sympForm_skew n g₁ x, hxg1,
        sympForm_skew n g₁ y, hyg1, sympForm_alt]
  let U : Submodule ℂ (Fin (2 * n) → ℂ) := LinearMap.ker Ψ
  have hfinU : Module.finrank ℂ U = 2 * (n - 2) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrg : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ_surj
    rw [hrg, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change 4 + Module.finrank ℂ U = 2 * n at hrn
    omega
  have hmemU : ∀ z, z ∈ U ↔ sympForm n x z = 0 ∧ sympForm n g₀ z = 0 ∧
      sympForm n y z = 0 ∧ sympForm n g₁ z = 0 := by
    intro z
    constructor
    · intro hz
      have h0 : Ψ z = 0 := hz
      exact ⟨by simpa [Ψ] using congrFun h0 0, by simpa [Ψ] using congrFun h0 1,
        by simpa [Ψ] using congrFun h0 2, by simpa [Ψ] using congrFun h0 3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      show Ψ z = 0
      ext i; fin_cases i <;> simp [Ψ, h0, h1, h2, h3]
  have hndU : ∀ u ∈ U, (∀ v ∈ U, sympForm n u v = 0) → u = 0 := by
    intro u huU huorth
    obtain ⟨hux, hug0, huy, hug1⟩ := (hmemU u).mp huU
    apply sympForm_nondeg n
    intro v
    let v' : Fin (2 * n) → ℂ := v - (sympForm n x v • g₀ - sympForm n g₀ v • x +
      sympForm n y v • g₁ - sympForm n g₁ v • y)
    have hv'U : v' ∈ U := by
      rw [hmemU]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [v', sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
          hxg0, hxg1, hiso, sympForm_alt]
      · simp [v', sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
          sympForm_skew n g₀ x, hxg0, hg0g1, sympForm_skew n g₀ y, hyg0, sympForm_alt]
      · simp [v', sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
          hyg0, sympForm_skew n y x, hiso, hyg1, sympForm_alt]
      · simp [v', sympForm_sub_right, sympForm_add_right, sympForm_smul_right,
          sympForm_skew n g₁ g₀, hg0g1, sympForm_skew n g₁ x, hxg1,
          sympForm_skew n g₁ y, hyg1, sympForm_alt]
    have hv_eq : v = v' + sympForm n x v • g₀ - sympForm n g₀ v • x +
        sympForm n y v • g₁ - sympForm n g₁ v • y := by dsimp only [v']; abel
    rw [hv_eq, sympForm_sub_right, sympForm_add_right, sympForm_sub_right, sympForm_add_right,
      sympForm_smul_right, sympForm_smul_right, sympForm_smul_right, sympForm_smul_right,
      huorth v' hv'U, sympForm_skew n u g₀, hug0, sympForm_skew n u x, hux,
      sympForm_skew n u g₁, hug1, sympForm_skew n u y, huy]
    ring
  obtain ⟨f', g', hmem', hzero', hpair'⟩ := darboux_basis n (n - 2) U hfinU hndU
  let f : Fin n → (Fin (2 * n) → ℂ) := fun k =>
    if hk0 : k.1 = 0 then x
    else if hk1 : k.1 = 1 then y
    else f' ⟨k.1 - 2, by omega⟩
  let g : Fin n → (Fin (2 * n) → ℂ) := fun k =>
    if hk0 : k.1 = 0 then g₀
    else if hk1 : k.1 = 1 then g₁
    else g' ⟨k.1 - 2, by omega⟩
  have hzero_all : ∀ i j : Fin n, sympForm n (f i) (f j) = 0 ∧ sympForm n (g i) (g j) = 0 := by
    intro i j
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · simp [f, g, hi0, hj0, sympForm_alt]
    · by_cases hj1 : j.1 = 1
      · simp [f, g, hi0, hj1, hiso, hg0g1]
      · simp only [f, g, hi0, hj0, hj1, ↓reduceDIte]
        exact ⟨((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).1).1,
          ((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).2).2.1⟩
    · by_cases hi1 : i.1 = 1
      · simp [f, g, hi1, hj0, sympForm_skew n y x, hiso, sympForm_skew n g₁ g₀, hg0g1]
      · simp only [f, g, hi0, hi1, hj0, ↓reduceDIte]
        rw [sympForm_skew n _ x, sympForm_skew n _ g₀]
        simp [((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).1).1,
          ((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).2).2.1]
    · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
      · simp [f, g, hi1, hj1, sympForm_alt]
      · simp only [f, g, hi1, hj0, hj1, ↓reduceDIte]
        exact ⟨((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).1).2.2.1,
          ((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).2).2.2.2⟩
      · simp only [f, g, hi0, hi1, hj1, ↓reduceDIte, Nat.one_ne_zero]
        rw [sympForm_skew n _ y, sympForm_skew n _ g₁]
        simp [((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).1).2.2.1,
          ((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).2).2.2.2]
      · simp only [f, g, hi0, hi1, hj0, hj1, ↓reduceDIte]
        exact hzero' ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
  have hpair_all : ∀ i j : Fin n, sympForm n (f i) (g j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [f, g, hj0, hij, hxg0]
    · have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
      by_cases hj1 : j.1 = 1
      · simp [f, g, hi0, hj1, hij, hxg1]
      · simp only [f, g, hi0, hj0, hj1, hij, ↓reduceDIte, ↓reduceIte]
        exact ((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).2).1
    · have hij : i ≠ j := fun h => hi0 (h ▸ hj0)
      by_cases hi1 : i.1 = 1
      · simp [f, g, hi1, hj0, hij, hyg0]
      · simp only [f, g, hi0, hi1, hj0, hij, ↓reduceDIte, ↓reduceIte]
        rw [sympForm_skew n _ g₀]
        simp [((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).1).2.1]
    · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
      · have hij : i = j := Fin.ext (by omega)
        simp [f, g, hj1, hij, hyg1]
      · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
        simp only [f, g, hi1, hj0, hj1, hij, ↓reduceDIte, ↓reduceIte]
        exact ((hmemU _).mp (hmem' ⟨j.1 - 2, by omega⟩).2).2.2.1
      · have hij : i ≠ j := fun h => hi1 (h ▸ hj1)
        simp only [f, g, hi0, hi1, hj1, hij, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero]
        rw [sympForm_skew n _ g₁]
        simp [((hmemU _).mp (hmem' ⟨i.1 - 2, by omega⟩).1).2.2.2]
      · simp only [f, g, hi0, hi1, hj0, hj1, ↓reduceDIte]
        have heq : (⟨i.1 - 2, by omega⟩ : Fin (n - 2)) = ⟨j.1 - 2, by omega⟩ ↔ i = j := by
          simp [Fin.ext_iff]; omega
        simp [hpair' ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩, heq]
  have hres := SpMat_of_sympBasis f g hzero_all hpair_all
  refine ⟨_, hres.1, ?_, ?_⟩
  · simpa [f] using hres.2.1 ⟨0, by omega⟩
  · simpa [f] using hres.2.1 ⟨1, by omega⟩

theorem sympGrass_main (n : ℕ) (hn : 2 ≤ n) :
    (∀ x, (∀ y, sympForm n x y = 0) → x = 0) ∧
    (∃ l : (Fin (2 * n) × Fin (2 * n) → ℂ) →ₗ[ℂ] ℂ,
      l ≠ 0 ∧ igrCone n = grassCone n ∩ {p | l p = 0}) ∧
    (∃ p q, p ∈ grassCone n ∧ q ∈ grassCone n ∧ ∀ c : ℂ, q ≠ c • p) ∧
    (∀ A ∈ SLMat (2 * n), ∀ p ∈ grassCone n, wedge2 A p ∈ grassCone n) ∧
    (∀ p ∈ grassCone n, ∀ q ∈ grassCone n, ∃ A ∈ SLMat (2 * n), wedge2 A p = q) ∧
    (∃ p q, p ∈ igrCone n ∧ q ∈ igrCone n ∧ ∀ c : ℂ, q ≠ c • p) ∧
    (∀ A ∈ SpMat n, ∀ p ∈ igrCone n, wedge2 A p ∈ igrCone n) ∧
    (∀ p ∈ igrCone n, ∀ q ∈ igrCone n, ∃ A ∈ SpMat n, wedge2 A p = q) := by
  let l : (Fin (2 * n) × Fin (2 * n) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∑ k : Fin n, p (⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)
      map_add' := fun p q => by simp [Finset.sum_add_distrib]
      map_smul' := fun c p => by simp [Finset.mul_sum] }
  have hl_ne : l ≠ 0 := by
    intro h0
    let e0 : Fin (2 * n) → ℂ := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin (2 * n) → ℂ := Pi.single ⟨1, by omega⟩ 1
    have hval := LinearMap.congr_fun h0 (plN n e0 e1)
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at hval
    · have hne : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
      simp [plN, e0, e1, hne] at hval
    · intro k _ hkne
      have hk0 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ :=
        fun h => hkne (Fin.ext (by simp [Fin.ext_iff] at h; omega))
      have hk1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ :=
        fun h => by simp [Fin.ext_iff] at h
      simp [plN, e0, e1, hk0, hk1]
    · intro h; exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) h
  have hl_plN : ∀ x y, l (plN n x y) = sympForm n x y := fun x y => rfl
  have hslice : igrCone n = grassCone n ∩ {p | l p = 0} := by
    ext p
    constructor
    · rintro ⟨hp0, x, y, rfl, hiso⟩
      refine ⟨⟨hp0, x, y, rfl⟩, ?_⟩
      have h1 := hiso 1 0 0 1
      simpa [hl_plN] using h1
    · rintro ⟨⟨hp0, x, y, rfl⟩, hl0⟩
      refine ⟨hp0, x, y, rfl, fun a b c d => ?_⟩
      have hxy : sympForm n x y = 0 := hl0
      have hyx : sympForm n y x = 0 := by rw [sympForm_skew, hxy]; ring
      rw [sympForm_add_left, sympForm_add_right, sympForm_add_right,
        sympForm_smul_left, sympForm_smul_left, sympForm_smul_left, sympForm_smul_left,
        sympForm_smul_right, sympForm_smul_right, sympForm_smul_right, sympForm_smul_right,
        sympForm_alt, sympForm_alt, hxy, hyx]
      ring
  let e0 : Fin (2 * n) → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (2 * n) → ℂ := Pi.single ⟨1, by omega⟩ 1
  let e2 : Fin (2 * n) → ℂ := Pi.single ⟨2, by omega⟩ 1
  let e3 : Fin (2 * n) → ℂ := Pi.single ⟨3, by omega⟩ 1
  have h01_ne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h02_ne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨2, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h13_ne : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨3, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h03_ne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨3, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h12_ne : (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨2, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h23_ne : (⟨2, by omega⟩ : Fin (2 * n)) ≠ ⟨3, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have hp02_ne0 : plN n e0 e2 ≠ 0 := by
    intro h0
    have := congrFun h0 (⟨0, by omega⟩, ⟨2, by omega⟩)
    simp [plN, e0, e2, h02_ne, h02_ne.symm] at this
  have hp13_ne0 : plN n e1 e3 ≠ 0 := by
    intro h0
    have := congrFun h0 (⟨1, by omega⟩, ⟨3, by omega⟩)
    simp [plN, e1, e3, h13_ne, h13_ne.symm] at this
  have hp02_igr : plN n e0 e2 ∈ igrCone n := by
    rw [hslice]
    refine ⟨⟨hp02_ne0, e0, e2, rfl⟩, ?_⟩
    show sympForm n e0 e2 = 0
    simp only [sympForm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2, by omega⟩ :=
      fun h => by simp [Fin.ext_iff] at h
    have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ :=
      fun h => by simp [Fin.ext_iff] at h
    simp [e0, e2, h1, h2]
  have hp13_igr : plN n e1 e3 ∈ igrCone n := by
    rw [hslice]
    refine ⟨⟨hp13_ne0, e1, e3, rfl⟩, ?_⟩
    show sympForm n e1 e3 = 0
    simp only [sympForm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ :=
      fun h => by simp [Fin.ext_iff] at h
    have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨3, by omega⟩ :=
      fun h => by simp [Fin.ext_iff] at h; omega
    simp [e1, e3, h1, h2]
  have htwo_distinct : ∀ c : ℂ, plN n e1 e3 ≠ c • plN n e0 e2 := by
    intro c hc
    have hval := congrFun hc (⟨1, by omega⟩, ⟨3, by omega⟩)
    simp [plN, e0, e1, e2, e3, h01_ne.symm, h03_ne.symm, h12_ne, h13_ne, h13_ne.symm, h23_ne.symm] at hval
  refine ⟨sympForm_nondeg n, ⟨l, hl_ne, hslice⟩,
    ⟨plN n e0 e2, plN n e1 e3, (hslice ▸ hp02_igr).1, (hslice ▸ hp13_igr).1, htwo_distinct⟩,
    ?_, ?_,
    ⟨plN n e0 e2, plN n e1 e3, hp02_igr, hp13_igr, htwo_distinct⟩,
    ?_, ?_⟩
  · rintro A hA p ⟨hp0, x, y, rfl⟩
    have hu : IsUnit A.det := by simp only [SLMat, Set.mem_ofPred_eq] at hA; rw [hA]; exact isUnit_one
    exact ⟨wedge2_ne_zero_of_isUnit hu hp0, A.mulVec x, A.mulVec y, (wedge2_plN A x y).symm⟩
  · rintro p ⟨hp0, x₁, y₁, rfl⟩ q ⟨hq0, x₂, y₂, rfl⟩
    obtain ⟨A, hA, hAx, hAy⟩ := SL_exists_col01 (by omega) (plN_linearIndependent hp0)
    obtain ⟨B, hB, hBx, hBy⟩ := SL_exists_col01 (by omega) (plN_linearIndependent hq0)
    refine ⟨B * A⁻¹, SLMat_mul hB (SLMat_inv hA), ?_⟩
    rw [← hAx, ← hAy, ← wedge2_plN A e0 e1, ← wedge2_mul, Matrix.mul_assoc,
      SLMat_inv_mul hA, Matrix.mul_one, wedge2_plN, hBx, hBy]
  · rintro A hA p hp
    rw [hslice] at hp ⊢
    rcases hp with ⟨⟨hp0, x, y, rfl⟩, hl0⟩
    refine ⟨⟨wedge2_ne_zero_of_isUnit hA.1 hp0, A.mulVec x, A.mulVec y, (wedge2_plN A x y).symm⟩, ?_⟩
    show l (wedge2 A (plN n x y)) = 0
    rw [wedge2_plN, hl_plN, hA.2]
    exact hl0
  · intro p hp q hq
    rw [hslice] at hp hq
    rcases hp with ⟨⟨hp0, x₁, y₁, rfl⟩, hl1⟩
    rcases hq with ⟨⟨hq0, x₂, y₂, rfl⟩, hl2⟩
    obtain ⟨A, hA, hAx, hAy⟩ := Sp_exists_col02 hn (plN_linearIndependent hp0) hl1
    obtain ⟨B, hB, hBx, hBy⟩ := Sp_exists_col02 hn (plN_linearIndependent hq0) hl2
    refine ⟨B * A⁻¹, SpMat_mul hB (SpMat_inv hA), ?_⟩
    rw [← hAx, ← hAy, ← wedge2_plN A e0 e2, ← wedge2_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A hA.1, Matrix.mul_one, wedge2_plN, hBx, hBy]

end sympGrass

section quadricFamily

/-- Standard complex bilinear dot product on `ℂ^m`. -/
def dotC {m : ℕ} (x y : Fin m → ℂ) : ℂ := ∑ i : Fin m, x i * y i

lemma dotC_comm {m : ℕ} (x y : Fin m → ℂ) : dotC x y = dotC y x := by
  simp only [dotC]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dotC_add_left {m : ℕ} (x₁ x₂ y : Fin m → ℂ) : dotC (x₁ + x₂) y = dotC x₁ y + dotC x₂ y := by
  simp only [dotC, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotC_add_right {m : ℕ} (x y₁ y₂ : Fin m → ℂ) : dotC x (y₁ + y₂) = dotC x y₁ + dotC x y₂ := by
  simp only [dotC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotC_smul_left {m : ℕ} (c : ℂ) (x y : Fin m → ℂ) : dotC (c • x) y = c * dotC x y := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma dotC_smul_right {m : ℕ} (c : ℂ) (x y : Fin m → ℂ) : dotC x (c • y) = c * dotC x y := by
  rw [dotC_comm, dotC_smul_left, dotC_comm]

lemma dotC_sub_left {m : ℕ} (x₁ x₂ y : Fin m → ℂ) : dotC (x₁ - x₂) y = dotC x₁ y - dotC x₂ y := by
  simp only [dotC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotC_sub_right {m : ℕ} (x y₁ y₂ : Fin m → ℂ) : dotC x (y₁ - y₂) = dotC x y₁ - dotC x y₂ := by
  simp only [dotC, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dotC_self {m : ℕ} (x : Fin m → ℂ) : dotC x x = ∑ i : Fin m, x i ^ 2 := by
  simp only [dotC, sq]

lemma dotC_nondeg {m : ℕ} (x : Fin m → ℂ) (hx : ∀ y, dotC x y = 0) : x = 0 := by
  ext i
  have h := hx (Pi.single i 1)
  simp only [dotC] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

lemma dotC_mulVec_of_ortho {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.transpose * A = 1)
    (x y : Fin m → ℂ) : dotC (A.mulVec x) (A.mulVec y) = dotC x y := by
  have h1 : dotC (A.mulVec x) (A.mulVec y) = dotProduct (A.mulVec x) (A.mulVec y) := rfl
  have h2 : dotC x y = dotProduct x y := rfl
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

lemma complex_exists_sq (z : ℂ) : ∃ c : ℂ, c ^ 2 = z := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C z
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · simp
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨c, sub_eq_zero.mp ?_⟩
  simpa [P] using hc

lemma exists_ortho_basis (m : ℕ) :
    ∀ k : ℕ, ∀ U : Submodule ℂ (Fin m → ℂ),
      Module.finrank ℂ U = k →
      (∀ x ∈ U, (∀ y ∈ U, dotC x y = 0) → x = 0) →
      ∃ f : Fin k → (Fin m → ℂ),
        (∀ i, f i ∈ U) ∧ (∀ i j, dotC (f i) (f j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro U _ _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro U hfin hnd
    have hne : ∃ x ∈ U, x ≠ 0 := by
      by_contra hall; push Not at hall
      rw [(Submodule.eq_bot_iff U).mpr hall, finrank_bot] at hfin
      omega
    have hnoniso : ∃ z ∈ U, dotC z z ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨x, hxU, hx0⟩ := hne
      apply hx0
      apply hnd x hxU
      intro y hyU
      have hxy := hall (x + y) (Submodule.add_mem U hxU hyU)
      have hx' := hall x hxU
      have hy' := hall y hyU
      rw [dotC_add_left, dotC_add_right, dotC_add_right, hx', hy', dotC_comm y x] at hxy
      have h2 : (2 : ℂ) * dotC x y = 0 := by linear_combination hxy
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    obtain ⟨z, hzU, hzz⟩ := hnoniso
    obtain ⟨c, hc⟩ := complex_exists_sq (dotC z z)
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hc; exact hzz hc.symm
    let a : Fin m → ℂ := c⁻¹ • z
    have haU : a ∈ U := Submodule.smul_mem U _ hzU
    have haa : dotC a a = 1 := by
      dsimp only [a]
      rw [dotC_smul_left, dotC_smul_right, ← hc]
      field_simp
    let Φ : U →ₗ[ℂ] ℂ :=
      { toFun := fun w => dotC a w.1
        map_add' := fun w₁ w₂ => dotC_add_right a w₁.1 w₂.1
        map_smul' := fun r w => by simp [dotC_smul_right] }
    have hsurj : Function.Surjective Φ := fun r =>
      ⟨⟨r • a, Submodule.smul_mem U _ haU⟩, by simp [Φ, dotC_smul_right, haa]⟩
    have hfinKer : Module.finrank ℂ (LinearMap.ker Φ) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      have hrg : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrg, finrank_top, Module.finrank_self, hfin] at hrn
      omega
    let U' : Submodule ℂ (Fin m → ℂ) := (LinearMap.ker Φ).map U.subtype
    have hfinU' : Module.finrank ℂ U' = k := by
      rw [← hfinKer]
      exact (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U)
        (LinearMap.ker Φ)).symm.finrank_eq
    have hmemU' : ∀ w, w ∈ U' ↔ w ∈ U ∧ dotC a w = 0 := by
      intro w
      constructor
      · rintro ⟨⟨u, huU⟩, huK, rfl⟩; exact ⟨huU, huK⟩
      · rintro ⟨hwU, hwa⟩; exact ⟨⟨w, hwU⟩, hwa, rfl⟩
    have hndU' : ∀ x ∈ U', (∀ y ∈ U', dotC x y = 0) → x = 0 := by
      intro x hxU' hxorth
      obtain ⟨hxU, hxa⟩ := (hmemU' x).mp hxU'
      apply hnd x hxU
      intro y hyU
      let y' : Fin m → ℂ := y - dotC a y • a
      have hy'U' : y' ∈ U' := by
        rw [hmemU']
        refine ⟨Submodule.sub_mem U hyU (Submodule.smul_mem U _ haU), ?_⟩
        simp [y', dotC_sub_right, dotC_smul_right, haa]
      have hy_eq : y = y' + dotC a y • a := by dsimp only [y']; abel
      rw [hy_eq, dotC_add_right, dotC_smul_right, hxorth y' hy'U', dotC_comm x a, hxa]
      ring
    obtain ⟨f', hf'U', hf'orth⟩ := ih U' hfinU' hndU'
    refine ⟨Fin.cons a f', ?_, ?_⟩
    · intro i
      refine Fin.cases haU (fun j => ((hmemU' _).mp (hf'U' j)).1) i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [haa]
      · simp [(Fin.succ_ne_zero j').symm, ((hmemU' _).mp (hf'U' j')).2]
      · rw [dotC_comm]
        simp [Fin.succ_ne_zero, ((hmemU' _).mp (hf'U' i')).2]
      · simpa [Fin.succ_inj] using hf'orth i' j'

lemma SOMat_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ SOMat m) (hB : B ∈ SOMat m) : A * B ∈ SOMat m := by
  refine ⟨?_, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩
  calc (A * B).transpose * (A * B)
      = B.transpose * (A.transpose * A) * B := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose A]
          rw [← Matrix.mul_assoc]
    _ = B.transpose * 1 * B := by rw [hA.1]
    _ = 1 := by rw [Matrix.mul_one, hB.1]

lemma SOMat_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ SOMat m) :
    A.transpose ∈ SOMat m := by
  have hmul : A * A.transpose = 1 := mul_eq_one_comm.mp hA.1
  exact ⟨by rw [Matrix.transpose_transpose, hmul], by rw [Matrix.det_transpose, hA.2]⟩

lemma SO_exists_from_base {m : ℕ} (hm : 3 ≤ m) {v : Fin m → ℂ} (hv : v ∈ quadricCone m) :
    ∃ A ∈ SOMat m,
      A.mulVec (Pi.single ⟨0, by omega⟩ 1 + Complex.I • Pi.single ⟨1, by omega⟩ 1) = v := by
  rcases hv with ⟨hv0, hvq⟩
  have hvv : dotC v v = 0 := by rw [dotC_self]; exact hvq
  have hex_j : ∃ j : Fin m, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (funext hall)
  obtain ⟨j, hj⟩ := hex_j
  let w : Fin m → ℂ := (v j)⁻¹ • Pi.single j 1
  have hvw : dotC v w = 1 := by
    dsimp only [w]
    rw [dotC_smul_right]
    have h1 : dotC v (Pi.single j 1) = v j := by
      simp only [dotC]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, inv_mul_cancel₀ hj]
  let u : Fin m → ℂ := w - (dotC w w / 2) • v
  have hvu : dotC v u = 1 := by
    simp [u, dotC_sub_right, dotC_smul_right, hvw, hvv]
  have huu : dotC u u = 0 := by
    simp only [u, dotC_sub_left, dotC_sub_right, dotC_smul_left, dotC_smul_right,
      hvv, hvw, dotC_comm w v]
    ring
  let f₀ : Fin m → ℂ := (1 / 2 : ℂ) • v + u
  let f₁ : Fin m → ℂ := (-Complex.I) • ((1 / 2 : ℂ) • v - u)
  have hf00 : dotC f₀ f₀ = 1 := by
    simp only [f₀, dotC_add_left, dotC_add_right, dotC_smul_left, dotC_smul_right,
      hvv, huu, hvu, dotC_comm u v]
    ring
  have hf11 : dotC f₁ f₁ = 1 := by
    simp only [f₁, dotC_smul_left, dotC_smul_right, dotC_sub_left, dotC_sub_right,
      hvv, huu, hvu, dotC_comm u v]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -hI2
  have hf01 : dotC f₀ f₁ = 0 := by
    simp only [f₀, f₁, dotC_add_left, dotC_sub_right, dotC_smul_left, dotC_smul_right,
      hvv, huu, hvu, dotC_comm u v]
    ring
  have hsum_v : f₀ + Complex.I • f₁ = v := by
    ext k
    simp only [f₀, f₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 * v k - u k) * hI2
  let Φ : (Fin m → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun z => ![dotC f₀ z, dotC f₁ z]
      map_add' := fun z₁ z₂ => by ext i; fin_cases i <;> simp [dotC_add_right]
      map_smul' := fun c z => by ext i; fin_cases i <;> simp [dotC_smul_right] }
  have hΦ_surj : Function.Surjective Φ := fun r =>
    ⟨r 0 • f₀ + r 1 • f₁, by
      ext i; fin_cases i <;>
        simp [Φ, dotC_add_right, dotC_smul_right, hf00, hf11, hf01, dotC_comm f₁ f₀]⟩
  let U : Submodule ℂ (Fin m → ℂ) := LinearMap.ker Φ
  have hfinU : Module.finrank ℂ U = m - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
    rw [hrg, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    change 2 + Module.finrank ℂ U = m at hrn
    omega
  have hmemU : ∀ z, z ∈ U ↔ dotC f₀ z = 0 ∧ dotC f₁ z = 0 := by
    intro z
    constructor
    · intro hz
      have h0 : Φ z = 0 := hz
      exact ⟨by simpa [Φ] using congrFun h0 0, by simpa [Φ] using congrFun h0 1⟩
    · rintro ⟨h0, h1⟩
      show Φ z = 0
      ext i; fin_cases i <;> simp [Φ, h0, h1]
  have hndU : ∀ x ∈ U, (∀ y ∈ U, dotC x y = 0) → x = 0 := by
    intro x hxU hxorth
    obtain ⟨hxf0, hxf1⟩ := (hmemU x).mp hxU
    apply dotC_nondeg
    intro y
    let y' : Fin m → ℂ := y - dotC f₀ y • f₀ - dotC f₁ y • f₁
    have hy'U : y' ∈ U := by
      rw [hmemU]
      refine ⟨?_, ?_⟩
      · simp [y', dotC_sub_right, dotC_smul_right, hf00, hf01]
      · simp [y', dotC_sub_right, dotC_smul_right, hf11, dotC_comm f₁ f₀, hf01]
    have hy_eq : y = y' + dotC f₀ y • f₀ + dotC f₁ y • f₁ := by dsimp only [y']; abel
    rw [hy_eq, dotC_add_right, dotC_add_right, dotC_smul_right, dotC_smul_right,
      hxorth y' hy'U, dotC_comm x f₀, hxf0, dotC_comm x f₁, hxf1]
    ring
  obtain ⟨f', hf'U, hf'orth⟩ := exists_ortho_basis m (m - 2) U hfinU hndU
  let cols : Fin m → (Fin m → ℂ) := fun k =>
    if hk0 : k.1 = 0 then f₀
    else if hk1 : k.1 = 1 then f₁
    else f' ⟨k.1 - 2, by omega⟩
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k => cols k i
  have hA_orth : A.transpose * A = 1 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ k : Fin m, A.transpose j k * A k l) = dotC (cols j) (cols l) := rfl
    rw [hdot]
    by_cases hj0 : j.1 = 0 <;> by_cases hl0 : l.1 = 0
    · have hjl : j = l := Fin.ext (by omega)
      simp [cols, hl0, hjl, hf00]
    · have hjl : j ≠ l := fun h => hl0 (h ▸ hj0)
      by_cases hl1 : l.1 = 1
      · simp [cols, hj0, hl1, hjl, hf01]
      · simp only [cols, hj0, hl0, hl1, hjl, ↓reduceDIte, ↓reduceIte]
        exact ((hmemU _).mp (hf'U ⟨l.1 - 2, by omega⟩)).1
    · have hjl : j ≠ l := fun h => hj0 (h ▸ hl0)
      by_cases hj1 : j.1 = 1
      · simp [cols, hj1, hl0, hjl, dotC_comm f₁ f₀, hf01]
      · simp only [cols, hj0, hj1, hl0, hjl, ↓reduceDIte, ↓reduceIte]
        rw [dotC_comm]
        exact ((hmemU _).mp (hf'U ⟨j.1 - 2, by omega⟩)).1
    · by_cases hj1 : j.1 = 1 <;> by_cases hl1 : l.1 = 1
      · have hjl : j = l := Fin.ext (by omega)
        simp [cols, hl1, hjl, hf11]
      · have hjl : j ≠ l := fun h => hl1 (h ▸ hj1)
        simp only [cols, hj1, hl0, hl1, hjl, ↓reduceDIte, ↓reduceIte]
        exact ((hmemU _).mp (hf'U ⟨l.1 - 2, by omega⟩)).2
      · have hjl : j ≠ l := fun h => hj1 (h ▸ hl1)
        simp only [cols, hj0, hj1, hl1, hjl, ↓reduceDIte, ↓reduceIte]
        rw [dotC_comm]
        exact ((hmemU _).mp (hf'U ⟨j.1 - 2, by omega⟩)).2
      · simp only [cols, hj0, hj1, hl0, hl1, ↓reduceDIte]
        have heq : (⟨j.1 - 2, by omega⟩ : Fin (m - 2)) = ⟨l.1 - 2, by omega⟩ ↔ j = l := by
          simp [Fin.ext_iff]; omega
        simp [hf'orth ⟨j.1 - 2, by omega⟩ ⟨l.1 - 2, by omega⟩, heq]
  have hdet2 : A.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hA_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  have hAv : A.mulVec (Pi.single ⟨0, by omega⟩ 1 + Complex.I • Pi.single ⟨1, by omega⟩ 1) = v := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, colMat_mulVec_single, colMat_mulVec_single]
    simpa [cols] using hsum_v
  rcases sq_eq_one_iff.mp hdet2 with hdet1 | hdetm1
  · exact ⟨A, ⟨hA_orth, hdet1⟩, hAv⟩
  · let j₂ : Fin m := ⟨2, by omega⟩
    let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j => if j = j₂ then (-1 : ℂ) else 1
    have hD_orth : D.transpose * D = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp only [D, Matrix.transpose_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply]
        by_cases hik : i = k
        · subst hik
          by_cases h2 : i = j₂ <;> simp [h2]
        · simp [hik]
      · intro r _ hri
        simp [D, Matrix.transpose_apply, Matrix.diagonal_apply, hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hD_det : D.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single j₂]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    refine ⟨A * D, ⟨?_, by rw [Matrix.det_mul, hdetm1, hD_det]; ring⟩, ?_⟩
    · calc (A * D).transpose * (A * D)
          = D.transpose * (A.transpose * A) * D := by
              rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose A,
                ← Matrix.mul_assoc]
        _ = D.transpose * 1 * D := by rw [hA_orth]
        _ = 1 := by rw [Matrix.mul_one, hD_orth]
    · rw [← Matrix.mulVec_mulVec]
      have hD_fix : D.mulVec (Pi.single ⟨0, by omega⟩ 1 + Complex.I • Pi.single ⟨1, by omega⟩ 1) =
          Pi.single ⟨0, by omega⟩ 1 + Complex.I • Pi.single ⟨1, by omega⟩ 1 := by
        ext i
        simp only [D, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        by_cases h2 : i = j₂
        · subst h2
          have h0 : j₂ ≠ ⟨0, by omega⟩ := fun h => by simp [j₂, Fin.ext_iff] at h
          have h1 : j₂ ≠ ⟨1, by omega⟩ := fun h => by simp [j₂, Fin.ext_iff] at h
          simp [h0, h1]
        · simp [h2]
      rw [hD_fix, hAv]

lemma SO_trans_quadricCone {m : ℕ} (hm : 3 ≤ m) {u v : Fin m → ℂ}
    (hu : u ∈ quadricCone m) (hv : v ∈ quadricCone m) :
    ∃ A ∈ SOMat m, A.mulVec u = v := by
  obtain ⟨A, hA, hAu⟩ := SO_exists_from_base hm hu
  obtain ⟨B, hB, hBv⟩ := SO_exists_from_base hm hv
  refine ⟨B * A.transpose, SOMat_mul hB (SOMat_transpose hA), ?_⟩
  rw [← hAu, Matrix.mulVec_mulVec, Matrix.mul_assoc, hA.1, Matrix.mul_one, hBv]

theorem quadricFamily_main (n : ℕ) (hn : 3 ≤ n) :
    (∃ l : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ,
      l ≠ 0 ∧ quadricSlice n = quadricCone (n + 1) ∩ {v | l v = 0}) ∧
    (∃ u v, u ∈ quadricCone (n + 1) ∧ v ∈ quadricCone (n + 1) ∧ ∀ c : ℂ, v ≠ c • u) ∧
    (∀ A ∈ SOMat (n + 1), ∀ v ∈ quadricCone (n + 1), A.mulVec v ∈ quadricCone (n + 1)) ∧
    (∀ u ∈ quadricCone (n + 1), ∀ v ∈ quadricCone (n + 1),
      ∃ A ∈ SOMat (n + 1), A.mulVec u = v) ∧
    (∃ u v, u ∈ quadricSlice n ∧ v ∈ quadricSlice n ∧ ∀ c : ℂ, v ≠ c • u) ∧
    (∀ A ∈ SOMat n, embedLast n A ∈ SOMat (n + 1) ∧
      ∀ v ∈ quadricSlice n, (embedLast n A).mulVec v ∈ quadricSlice n) ∧
    (∀ u ∈ quadricSlice n, ∀ v ∈ quadricSlice n,
      ∃ A ∈ SOMat n, (embedLast n A).mulVec u = v) := by
  let l : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Fin.last n)
  have hl_ne : l ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (Pi.single (Fin.last n) 1)
    simp [l] at this
  have hslice : quadricSlice n = quadricCone (n + 1) ∩ {v | l v = 0} := by
    ext v; rfl
  let u₀ : Fin (n + 1) → ℂ := Pi.single ⟨0, by omega⟩ 1 + Complex.I • Pi.single ⟨1, by omega⟩ 1
  let v₀ : Fin (n + 1) → ℂ := Pi.single ⟨0, by omega⟩ 1 - Complex.I • Pi.single ⟨1, by omega⟩ 1
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h0L : (⟨0, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by simp [Fin.ext_iff] at h; omega
  have h1L : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by simp [Fin.ext_iff] at h; omega
  have hu₀_slice : u₀ ∈ quadricSlice n := by
    refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
    · have := congrFun h ⟨0, by omega⟩
      simp [u₀] at this
    · rw [← dotC_self]
      simp only [u₀, dotC_add_left, dotC_add_right, dotC_smul_left, dotC_smul_right]
      have hd0 : dotC (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨0, by omega⟩ 1) = 1 := by
        simp [dotC, Pi.single_apply]
      have hd1 : dotC (Pi.single (⟨1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨1, by omega⟩ 1) = 1 := by
        simp [dotC, Pi.single_apply]
      have hd01 : dotC (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨1, by omega⟩ 1) = 0 := by
        simp only [dotC]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) h01
        · simp
        · simp
        · simp
      rw [hd0, hd1, hd01, dotC_comm (Pi.single ⟨1, by omega⟩ 1), hd01]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI2
    · dsimp only [u₀]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne h0L.symm, Pi.single_eq_of_ne h1L.symm, mul_zero, add_zero]
  have hv₀_slice : v₀ ∈ quadricSlice n := by
    refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
    · have := congrFun h ⟨0, by omega⟩
      simp [v₀] at this
    · rw [← dotC_self]
      simp only [v₀, dotC_sub_left, dotC_sub_right, dotC_smul_left, dotC_smul_right]
      have hd0 : dotC (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨0, by omega⟩ 1) = 1 := by
        simp [dotC, Pi.single_apply]
      have hd1 : dotC (Pi.single (⟨1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨1, by omega⟩ 1) = 1 := by
        simp [dotC, Pi.single_apply]
      have hd01 : dotC (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℂ))
          (Pi.single ⟨1, by omega⟩ 1) = 0 := by
        simp only [dotC]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) h01
        · simp
        · simp
        · simp
      rw [hd0, hd1, hd01, dotC_comm (Pi.single ⟨1, by omega⟩ 1), hd01]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI2
    · dsimp only [v₀]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne h0L.symm, Pi.single_eq_of_ne h1L.symm, mul_zero, sub_zero]
  have huv_indep : ∀ c : ℂ, v₀ ≠ c • u₀ := by
    intro c hc
    have h0 := congrFun hc ⟨0, by omega⟩
    have h1 := congrFun hc ⟨1, by omega⟩
    simp [u₀, v₀] at h0 h1
    have hc1 : c = 1 := h0.symm
    rw [hc1, one_mul] at h1
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -h1
    have hI0 : Complex.I = 0 := (mul_eq_zero.mp h2I).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI0
  have hSO_pres : ∀ A ∈ SOMat (n + 1), ∀ v ∈ quadricCone (n + 1),
      A.mulVec v ∈ quadricCone (n + 1) := by
    rintro A hA v ⟨hv0, hvq⟩
    refine ⟨fun h0 => hv0 ?_, ?_⟩
    · have h1 := congrArg A.transpose.mulVec h0
      rw [Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · rw [← dotC_self, dotC_mulVec_of_ortho hA.1, dotC_self]
      exact hvq
  refine ⟨⟨l, hl_ne, hslice⟩,
    ⟨u₀, v₀, hu₀_slice.1, hv₀_slice.1, huv_indep⟩,
    hSO_pres,
    fun u hu v hv => SO_trans_quadricCone (by omega) hu hv,
    ⟨u₀, v₀, hu₀_slice, hv₀_slice, huv_indep⟩,
    ?_, ?_⟩
  · intro A hA
    have hAe : embedLast n A ∈ SOMat (n + 1) :=
      ⟨embedLast_transpose_mul A hA.1, by rw [embedLast_det, hA.2]⟩
    refine ⟨hAe, fun v hv => ⟨hSO_pres _ hAe v hv.1, ?_⟩⟩
    have hv_snoc : v = Fin.snoc (Fin.init v) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hv.2]
    rw [hv_snoc, embedLast_mulVec_snoc, Fin.snoc_last]
  · intro u hu v hv
    have hu_init : Fin.init u ∈ quadricCone n := by
      refine ⟨fun h0 => hu.1.1 ?_, ?_⟩
      · ext i
        by_cases hi : i.1 < n
        · exact congrFun h0 ⟨i.1, hi⟩
        · have : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
          rw [this, hu.2]; rfl
      · have hsum := hu.1.2
        rw [Fin.sum_univ_castSucc, hu.2, zero_pow (by norm_num), add_zero] at hsum
        exact hsum
    have hv_init : Fin.init v ∈ quadricCone n := by
      refine ⟨fun h0 => hv.1.1 ?_, ?_⟩
      · ext i
        by_cases hi : i.1 < n
        · exact congrFun h0 ⟨i.1, hi⟩
        · have : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
          rw [this, hv.2]; rfl
      · have hsum := hv.1.2
        rw [Fin.sum_univ_castSucc, hv.2, zero_pow (by norm_num), add_zero] at hsum
        exact hsum
    obtain ⟨A, hA, hAuv⟩ := SO_trans_quadricCone hn hu_init hv_init
    refine ⟨A, hA, ?_⟩
    have hu_snoc : u = Fin.snoc (Fin.init u) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hu.2]
    have hv_snoc : v = Fin.snoc (Fin.init v) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hv.2]
    rw [hu_snoc, hv_snoc, embedLast_mulVec_snoc, hAuv]

end quadricFamily

section projFamily

lemma SL_trans_projCone {m : ℕ} (hm : 2 ≤ m) {u v : Fin m → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A ∈ SLMat m, A.mulVec u = v := by
  obtain ⟨A, hA, hAu⟩ := SL_exists_col0 hm hu
  obtain ⟨B, hB, hBv⟩ := SL_exists_col0 hm hv
  refine ⟨B * A⁻¹, SLMat_mul hB (SLMat_inv hA), ?_⟩
  rw [← hAu, Matrix.mulVec_mulVec, Matrix.mul_assoc, SLMat_inv_mul hA, Matrix.mul_one, hBv]

theorem projFamily_main (n : ℕ) (hn : 2 ≤ n) :
    (∃ l : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ,
      l ≠ 0 ∧ projSlice n = projCone (n + 1) ∩ {v | l v = 0}) ∧
    (∃ u v, u ∈ projCone (n + 1) ∧ v ∈ projCone (n + 1) ∧ ∀ c : ℂ, v ≠ c • u) ∧
    (∀ A ∈ SLMat (n + 1), ∀ v ∈ projCone (n + 1), A.mulVec v ∈ projCone (n + 1)) ∧
    (∀ u ∈ projCone (n + 1), ∀ v ∈ projCone (n + 1),
      ∃ A ∈ SLMat (n + 1), A.mulVec u = v) ∧
    (∃ u v, u ∈ projSlice n ∧ v ∈ projSlice n ∧ ∀ c : ℂ, v ≠ c • u) ∧
    (∀ A ∈ SLMat n, embedLast n A ∈ SLMat (n + 1) ∧
      ∀ v ∈ projSlice n, (embedLast n A).mulVec v ∈ projSlice n) ∧
    (∀ u ∈ projSlice n, ∀ v ∈ projSlice n,
      ∃ A ∈ SLMat n, (embedLast n A).mulVec u = v) := by
  let l : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Fin.last n)
  have hl_ne : l ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (Pi.single (Fin.last n) 1)
    simp [l] at this
  have hslice : projSlice n = projCone (n + 1) ∩ {v | l v = 0} := by
    ext v; rfl
  let e0 : Fin (n + 1) → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (n + 1) → ℂ := Pi.single ⟨1, by omega⟩ 1
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  have h0L : (⟨0, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by simp [Fin.ext_iff] at h; omega
  have h1L : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by simp [Fin.ext_iff] at h; omega
  have he0_slice : e0 ∈ projSlice n :=
    ⟨fun h => by simpa [e0] using congrFun h ⟨0, by omega⟩,
     by simp only [e0, Pi.single_apply, if_neg h0L.symm]⟩
  have he1_slice : e1 ∈ projSlice n :=
    ⟨fun h => by simpa [e1] using congrFun h ⟨1, by omega⟩,
     by simp only [e1, Pi.single_apply, if_neg h1L.symm]⟩
  have he01_indep : ∀ c : ℂ, e1 ≠ c • e0 := fun c hc => by
    have := congrFun hc ⟨1, by omega⟩
    simp [e0, e1] at this
  have hSL_pres : ∀ A ∈ SLMat (n + 1), ∀ v ∈ projCone (n + 1), A.mulVec v ∈ projCone (n + 1) := by
    intro A hA v hv h0
    apply hv
    have h1 := congrArg A⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, SLMat_inv_mul hA, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  refine ⟨⟨l, hl_ne, hslice⟩,
    ⟨e0, e1, he0_slice.1, he1_slice.1, he01_indep⟩,
    hSL_pres,
    fun u hu v hv => SL_trans_projCone (by omega) hu hv,
    ⟨e0, e1, he0_slice, he1_slice, he01_indep⟩,
    ?_, ?_⟩
  · intro A hA
    have hAe : embedLast n A ∈ SLMat (n + 1) := by
      show (embedLast n A).det = 1
      rw [embedLast_det]
      exact hA
    refine ⟨hAe, fun v hv => ⟨hSL_pres _ hAe v hv.1, ?_⟩⟩
    have hv_snoc : v = Fin.snoc (Fin.init v) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hv.2]
    rw [hv_snoc, embedLast_mulVec_snoc, Fin.snoc_last]
  · intro u hu v hv
    have hu_init : Fin.init u ≠ 0 := fun h0 => hu.1 (by
      ext i
      by_cases hi : i.1 < n
      · exact congrFun h0 ⟨i.1, hi⟩
      · have : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [this, hu.2]; rfl)
    have hv_init : Fin.init v ≠ 0 := fun h0 => hv.1 (by
      ext i
      by_cases hi : i.1 < n
      · exact congrFun h0 ⟨i.1, hi⟩
      · have : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [this, hv.2]; rfl)
    obtain ⟨A, hA, hAuv⟩ := SL_trans_projCone hn hu_init hv_init
    refine ⟨A, hA, ?_⟩
    have hu_snoc : u = Fin.snoc (Fin.init u) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hu.2]
    have hv_snoc : v = Fin.snoc (Fin.init v) 0 := by
      ext i
      by_cases hi : i.1 < n
      · have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc]; rfl
      · have hi_eq : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hi_eq, Fin.snoc_last, hv.2]
    rw [hu_snoc, hv_snoc, embedLast_mulVec_snoc, hAuv]

end projFamily

end OMA.P_mo_207790_c2

open OMA.P_mo_207790_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_207790_c2.main :=
  ⟨parent_main, sympGrass_main, quadricFamily_main, projFamily_main⟩
