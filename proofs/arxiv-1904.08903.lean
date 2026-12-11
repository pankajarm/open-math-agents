import OMAStatements.S_arxiv_1904_08903
import Mathlib

namespace W255A
open Polynomial OMA.S_arxiv_1904_08903

theorem mulVecLin_eq {n w : ℕ} (S : Finset (Label n w)) :
    (incidence S).mulVecLin = normals S := by
  refine LinearMap.ext fun x => funext fun e => ?_
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incidence, normals,
    LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aug_mulVec {n w : ℕ} (S : Finset (Label n w)) (y : Option (Fin n) → ℝ) :
    (augmented S).mulVec y = y none • heights S + normals S (fun j => y (some j)) := by
  rw [← mulVecLin_eq]
  ext e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, augmented, Option.elim,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
  ring

theorem range_aug {n w : ℕ} (S : Finset (Label n w)) :
    LinearMap.range (augmented S).mulVecLin =
      LinearMap.range (normals S) ⊔ Submodule.span ℝ {heights S} := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, aug_mulVec, add_comm]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · intro hv
    obtain ⟨a, ⟨x, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine ⟨fun j => Option.elim j c x, ?_⟩
    rw [Matrix.mulVecLin_apply, aug_mulVec, add_comm]
    rfl

theorem rank_iff {n w : ℕ} (S : Finset (Label n w)) :
    (incidence S).rank = (augmented S).rank ↔ heights S ∈ LinearMap.range (normals S) := by
  unfold Matrix.rank
  rw [range_aug, mulVecLin_eq]
  constructor
  · intro h
    by_contra hn
    have hlt : LinearMap.range (normals S) < LinearMap.range (normals S) ⊔ Submodule.span ℝ {heights S} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hn
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · intro h
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]

theorem solv_iff {n w : ℕ} (l : ℕ) (S : Finset (Label n w)) :
    (∃ x : Fin n → ℝ, ∀ e : S, x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l) ↔
      heights S ∈ LinearMap.range (normals S) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j + (l : ℝ) / 2, ?_⟩
    ext e
    simp only [normals, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show x e.val.1.val.1 + (l:ℝ) / 2 + (x e.val.1.val.2 + (l:ℝ) / 2)
      = (x e.val.1.val.1 + x e.val.1.val.2) + l by ring, hx e]
    ring
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j - (l : ℝ) / 2, fun e => ?_⟩
    have := congrFun hx e
    simp only [normals, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← this]
    ring

theorem ker_eq {n w : ℕ} (S : Finset (Label n w)) :
    Module.finrank ℝ (LinearMap.ker (normals S)) = n - (incidence S).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (normals S)
  rw [Module.finrank_fin_fun] at h
  unfold Matrix.rank
  rw [mulVecLin_eq]
  omega

end W255A

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08903.main := by
  intro n l m _
  unfold OMA.S_arxiv_1904_08903.charPoly
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : (OMA.S_arxiv_1904_08903.incidence S).rank = (OMA.S_arxiv_1904_08903.augmented S).rank
  · rw [if_pos h, if_pos ((W255A.solv_iff l S).mpr ((W255A.rank_iff S).mp h)), W255A.ker_eq]
  · rw [if_neg h, if_neg (fun h' => h ((W255A.rank_iff S).mpr ((W255A.solv_iff l S).mp h')))]
