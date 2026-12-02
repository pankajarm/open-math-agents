import OMAStatements.S_arxiv_2101_03538
import Mathlib

namespace OMA.W286H2101

open OMA.S_arxiv_2101_03538

def T : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]
def u : Fin 2 → ℂ := ![1, -1]

def genImg : Generator 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .loop _ => T
  | .crossing (.braid _ _) => -1
  | .crossing (.singular _) => P

lemma TT : T * T = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [T]

lemma fin1 (i j : Fin (2 - 1)) : i = j := by
  apply Fin.ext; have := i.isLt; have := j.isLt; omega

lemma rel_ok : ∀ ⦃x y : Free 2⦄, Relations (1 : ℂˣ) 2 x y →
    FreeAlgebra.lift ℂ genImg x = FreeAlgebra.lift ℂ genImg y := by
  intro x y h
  cases h with
  | tInv b => simp [t, genImg, TT]
  | gInv i b => simp [g, genImg]
  | gFar i j h => exfalso; unfold farApart at h; have := i.isLt; have := j.isLt; omega
  | braid i j h => exfalso; unfold adjacent at h; have := i.isLt; have := j.isLt; omega
  | pFar i j h => exfalso; unfold farApart at h; have := i.isLt; have := j.isLt; omega
  | gPFar i j h => exfalso; unfold farApart at h; have := i.isLt; have := j.isLt; omega
  | gPSame i => simp [g, p, genImg]
  | mixed i j h => exfalso; unfold adjacent at h; have := i.isLt; have := j.isLt; omega
  | tGFar i h => exfalso; have := i.isLt; omega
  | tPFar i h => exfalso; have := i.isLt; omega
  | tBraid i h => simp [t, g, genImg]
  | tMixed i h =>
      simp only [t, g, p, genImg, map_mul, FreeAlgebra.lift_ι_apply]
      simp only [mul_neg, neg_mul, mul_one]
      rw [TT, mul_assoc, TT]
      simp
  | quadratic i => simp [g, genImg]

noncomputable def phi : Hecke (1 : ℂˣ) 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ genImg, rel_ok⟩

lemma phi_word (w : List (Generator 2)) : phi (word (1 : ℂˣ) w) = (w.map genImg).prod := by
  unfold word
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [phi]

lemma cross_word (w : List (Crossing 2)) : ∃ c : ℂ,
    Matrix.mulVec ((w.map Generator.crossing).map genImg).prod u = c • u ∧
      ((w.map crossingDegree).sum ≠ 0 → c = 0) := by
  induction w with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons x w ih =>
    obtain ⟨c, hc, hz⟩ := ih
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]
    cases x with
    | braid i b =>
      refine ⟨-c, ?_, ?_⟩
      · rw [genImg, Matrix.neg_mulVec, Matrix.one_mulVec, neg_smul, smul_neg]
      · intro h; simp [crossingDegree] at h; simp [hz h]
    | singular i =>
      refine ⟨0, ?_, fun _ => rfl⟩
      have : Matrix.mulVec P u = 0 := by
        ext k; fin_cases k <;> simp [P, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [genImg, this]

lemma typeA_ok : ∀ a ∈ typeA (1 : ℂˣ) 2 1, Matrix.mulVec (phi a) u = 0 := by
  intro a ha
  unfold typeA at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨c, hc, hz⟩ := cross_word w
    rw [phi_word, hc, hz (by rw [hw]; norm_num), zero_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [Matrix.add_mulVec, hx, hy]
  | smul r x _ hx => simp [Matrix.smul_mulVec, hx]

lemma span_ok : ∀ v ∈ Submodule.span ℂ (candidates (1 : ℂˣ) 2 1 false), Matrix.mulVec (phi v) u = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ks, a, _, ha, rfl⟩ := hx
    rw [map_mul, ← Matrix.mulVec_mulVec, typeA_ok a ha, Matrix.mulVec_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [Matrix.add_mulVec, hx, hy]
  | smul r x _ hx => simp [Matrix.smul_mulVec, hx]

end OMA.W286H2101

open OMA.S_arxiv_2101_03538 OMA.W286H2101 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  have hc := h 1 2 1 (by norm_num) false
  have hmem : word (1 : ℂˣ) [Generator.crossing (.singular (0 : Fin (2 - 1))),
      Generator.loop false] ∈ component (1 : ℂˣ) 2 1 :=
    Submodule.subset_span ⟨_, by simp [degree, crossingDegree], rfl⟩
  rw [← hc] at hmem
  have h0 := span_ok _ hmem
  rw [phi_word] at h0
  have h1 := congrFun h0 0
  simp [genImg, P, T, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
