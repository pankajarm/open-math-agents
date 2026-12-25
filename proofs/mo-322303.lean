import OMAStatements.S_mo_322303
import Mathlib

namespace OMA_H_S
open OMA.S_mo_322303 Matrix

lemma J2 (m : ℕ) : Jc m * Jc m = -1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h
    fin_cases a <;> fin_cases b <;> simp [Jc, Fin.sum_univ_two, Matrix.one_apply]
  · fin_cases a <;> fin_cases b <;> simp [Jc, Fin.sum_univ_two, Matrix.one_apply, h]

lemma anti (m : ℕ) (V : Matrix (Idx m) (Idx m) ℂ) :
    (Jc m * V - V * Jc m) * Jc m + Jc m * (Jc m * V - V * Jc m) = 0 := by
  rw [sub_mul, mul_sub, Matrix.mul_assoc V, ← Matrix.mul_assoc (Jc m) (Jc m), J2,
    ← Matrix.mul_assoc (Jc m) V]
  simp only [neg_mul, one_mul, mul_neg, mul_one]
  abel

noncomputable def f (m : ℕ) (k : Idx m → ℤ) : (Idx m → ℂ) →ₗ[ℂ] Def m where
  toFun X := ⟨lie m k X, by
    change lie m k X * Jc m + Jc m * lie m k X = 0
    unfold lie
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, anti, smul_zero]⟩
  map_add' X Y := by
    apply Subtype.ext
    change lie m k (X + Y) = lie m k X + lie m k Y
    unfold lie
    rw [add_vecMulVec, mul_add, add_mul, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    apply Subtype.ext
    change lie m k (c • X) = c • lie m k X
    unfold lie
    rw [smul_vecMulVec, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]

def g (m : ℕ) (p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Idx m) (Idx m) ℂ :=
  fun x y => if x.2 = 0 then (if y.2 = 0 then p.1 x.1 y.1 else p.2 x.1 y.1)
    else (if y.2 = 0 then p.2 x.1 y.1 else -p.1 x.1 y.1)

lemma g_mem (m : ℕ) (p) : g m p * Jc m + Jc m * g m p = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    simp [Jc, g, Fin.sum_univ_two, Finset.sum_ite_eq, Finset.sum_ite_eq']

noncomputable def G (m : ℕ) :
    (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) →ₗ[ℂ] Def m where
  toFun p := ⟨g m p, g_mem m p⟩
  map_add' p q := by
    apply Subtype.ext
    ext ⟨i, a⟩ ⟨j, b⟩
    change g m (p + q) (i,a) (j,b) = g m p (i,a) (j,b) + g m q (i,a) (j,b)
    fin_cases a <;> fin_cases b <;> simp [g, add_comm]
  map_smul' c p := by
    apply Subtype.ext
    ext ⟨i, a⟩ ⟨j, b⟩
    change g m (c • p) (i,a) (j,b) = c * g m p (i,a) (j,b)
    fin_cases a <;> fin_cases b <;> simp [g]

lemma proper (m : ℕ) (hm : 2 ≤ m) (k : Idx m → ℤ) : ∃ d : Def m, d ∉ LinearMap.range (f m k) := by
  by_contra h
  push Not at h
  have ht : LinearMap.range (f m k) = ⊤ := eq_top_iff.2 (fun x _ => h x)
  have h1 : Module.finrank ℂ (Def m) ≤ Module.finrank ℂ (Idx m → ℂ) := by
    have := LinearMap.finrank_range_le (f m k)
    rwa [ht, finrank_top] at this
  have hi : Function.Injective (G m) := by
    intro p q hpq
    have e : g m p = g m q := congrArg Subtype.val hpq
    refine Prod.ext ?_ ?_
    · ext i j
      have := congrFun (congrFun e (i,0)) (j,0)
      simpa [g] using this
    · ext i j
      have := congrFun (congrFun e (i,0)) (j,1)
      simpa [g] using this
  have h2 := LinearMap.finrank_le_finrank_of_injective hi
  simp [Module.finrank_prod, Module.finrank_matrix] at h1 h2
  nlinarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_322303.main := by
  intro m hm
  classical
  refine ⟨Finsupp.lsum ℂ (fun k => (Finsupp.lsingle k).comp (OMA_H_S.f m k)), ?_⟩
  have hL : ∀ X k, (Finsupp.lsum ℂ (fun k => (Finsupp.lsingle k).comp (OMA_H_S.f m k))) X k
      = OMA_H_S.f m k (X k) := by
    intro X k
    rw [Finsupp.lsum_apply, Finsupp.sum_apply]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.single_apply]
    rw [Finsupp.sum, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h, map_zero]
  refine ⟨fun X k => by rw [hL]; rfl, ?_⟩
  rintro ⟨s, hs⟩
  haveI : Nonempty (OMA.S_mo_322303.Idx m) := ⟨(⟨0, by omega⟩, 0)⟩
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  obtain ⟨d, hd⟩ := OMA_H_S.proper m hm k
  have hmem : Finsupp.single k d ∈ (⊤ : Submodule ℂ ((OMA.S_mo_322303.Idx m → ℤ) →₀ OMA.S_mo_322303.Def m)) := trivial
  rw [← hs, Submodule.mem_sup] at hmem
  obtain ⟨y, hy, z, ⟨X, rfl⟩, h⟩ := hmem
  have hy0 : y k = 0 := by
    have : Submodule.span ℂ (s : Set ((OMA.S_mo_322303.Idx m → ℤ) →₀ OMA.S_mo_322303.Def m))
        ≤ LinearMap.ker (Finsupp.lapply k) := by
      rw [Submodule.span_le]
      intro t ht
      change t k = 0
      by_contra hc
      exact hk (Finset.mem_biUnion.2 ⟨t, ht, Finsupp.mem_support_iff.2 hc⟩)
    exact this hy
  have := congrArg (fun t => t k) h
  simp only [Finsupp.add_apply, hy0, zero_add, Finsupp.single_eq_same, hL] at this
  exact hd ⟨X k, this⟩
