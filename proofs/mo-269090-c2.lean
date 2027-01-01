import OMAStatements.S_mo_269090_c2
import Mathlib

open Matrix OMA.S_mo_269090_c2

namespace KBNiem

/-- Gram matrix of a family of vectors. -/
def gram {ι : Type} (G : Matrix (Fin 24) (Fin 24) ℤ) (v : ι → V) : Matrix ι ι ℤ :=
  Matrix.of fun i j => v i ⬝ᵥ G *ᵥ v j

lemma pair_symm {G : Matrix (Fin 24) (Fin 24) ℤ} (hG : Gᵀ = G) (x y : V) :
    x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]

lemma pair_sum {ι : Type} [Fintype ι] (G : Matrix (Fin 24) (Fin 24) ℤ) (x : V) (c : ι → ℤ)
    (v : ι → V) : x ⬝ᵥ G *ᵥ (∑ i, c i • v i) = ∑ i, c i * (x ⬝ᵥ G *ᵥ v i) := by
  rw [mulVec_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma prim_perp (G : Matrix (Fin 24) (Fin 24) ℤ) (W : Submodule ℤ V) : Primitive (perp G W) := by
  intro n x hn h y hy
  have := h y hy
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn

/-- A basis of a primitive sublattice extends to a basis of `ℤ²⁴`. -/
lemma adapted {r k : ℕ} (hrk : r + k = 24) (W : Submodule ℤ V) (hW : Primitive W)
    (b : Module.Basis (Fin r) ℤ W) :
    ∃ B : Module.Basis (Fin r ⊕ Fin k) ℤ V, ∀ i, B (Sum.inl i) = b i := by
  haveI : Module.IsTorsionFree ℤ (V ⧸ W) := by
    refine ⟨fun n hn => ?_⟩
    have hn0 : n ≠ 0 := hn.ne_zero
    intro x y hxy
    induction x using Submodule.Quotient.induction_on with | _ x
    induction y using Submodule.Quotient.induction_on with | _ y
    have h : Submodule.Quotient.mk (p := W) (n • x) = Submodule.Quotient.mk (n • y) := hxy
    rw [Submodule.Quotient.eq, ← smul_sub] at h
    exact (Submodule.Quotient.eq W).mpr (hW n _ hn0 h)
  have hr : Module.finrank ℤ W = r := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hq : Module.finrank ℤ (V ⧸ W) = k := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hr, Module.finrank_fin_fun] at h
    omega
  let q : Module.Basis (Fin k) ℤ (V ⧸ W) := Module.finBasisOfFinrankEq ℤ _ hq
  exact ⟨Module.Basis.sumQuot b q, fun i => Module.Basis.sumQuot_inl b q i⟩

lemma core {r k : ℕ} (hrk : r + k = 24) {G : Matrix (Fin 24) (Fin 24) ℤ} (hG : Gᵀ = G)
    (hd : G.det = 1) (W : Submodule ℤ V) (d : ℤ) (hW : Primitive W) (h : HasGramDet G r W d) :
    HasGramDet G k (perp G W) d ∧ perp G (perp G W) = W := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨B, hB⟩ := adapted hrk W hW b
  have hadj : G * G.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
  have hadj' : G.adjugate * G = 1 := by rw [adjugate_mul, hd, one_smul]
  -- the dual basis with respect to the form
  let C : Fin r ⊕ Fin k → V := fun j => G.adjugate *ᵥ (fun l => B.repr (Pi.single l 1) j)
  have hBC : ∀ i j, B i ⬝ᵥ G *ᵥ C j = if i = j then 1 else 0 := by
    intro i j
    change B i ⬝ᵥ G *ᵥ (G.adjugate *ᵥ _) = _
    rw [mulVec_mulVec, hadj, one_mulVec]
    have h1 : B.repr (B i) j = ∑ l, B i l * B.repr (Pi.single l 1) j := by
      have h2 : B i = ∑ l, B i l • (Pi.single l 1 : V) := by
        funext a
        simp [Finset.sum_apply, Pi.single_apply]
      have h3 := congrArg (fun q => B.repr q j) h2
      simp only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply,
        smul_eq_mul] at h3
      exact h3
    rw [dotProduct, ← h1, B.repr_self, Finsupp.single_apply]
  have expB : ∀ y : V, y = ∑ i, (C i ⬝ᵥ G *ᵥ y) • B i := by
    intro y
    conv_lhs => rw [← B.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    conv_rhs => rw [← B.sum_repr y, pair_sum]
    simp only [pair_symm hG (C i), hBC]
    simp
  have expC : ∀ y : V, y = ∑ i, (B i ⬝ᵥ G *ᵥ y) • C i := by
    intro y
    have h1 : ∀ j, B j ⬝ᵥ G *ᵥ (y - ∑ i, (B i ⬝ᵥ G *ᵥ y) • C i) = 0 := by
      intro j
      rw [mulVec_sub, dotProduct_sub, pair_sum]
      simp only [hBC]
      simp
    have h2 : ∀ x : V, x ⬝ᵥ G *ᵥ (y - ∑ i, (B i ⬝ᵥ G *ᵥ y) • C i) = 0 := by
      intro x
      rw [pair_symm hG, ← B.sum_repr x, pair_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [pair_symm hG, h1, mul_zero]
    have h3 : G *ᵥ (y - ∑ i, (B i ⬝ᵥ G *ᵥ y) • C i) = 0 := dotProduct_eq_zero_iff.mp
      fun x => by rw [dotProduct_comm]; exact h2 x
    have h4 := congrArg (fun z => G.adjugate *ᵥ z) h3
    simp only [mulVec_mulVec, hadj', one_mulVec, mulVec_zero] at h4
    exact sub_eq_zero.mp h4
  have hBW : ∀ i, B (Sum.inl i) ∈ W := fun i => by rw [hB]; exact (b i).2
  have hCp : ∀ j, C (Sum.inr j) ∈ perp G W := by
    intro j x hx
    have h1 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : V) := by
      have := congrArg (Submodule.subtype W) (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      exact this.symm
    rw [pair_symm hG, h1, pair_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hB, pair_symm hG, hBC, if_neg (by simp), mul_zero]
  -- determinants of the two complementary blocks
  let H := gram G B
  let K := gram G C
  have hHK : H * K = 1 := by
    ext l j
    have h1 := hBC l j
    rw [expB (C j), pair_sum] at h1
    rw [mul_apply, one_apply, ← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let e : Fin r ⊕ Fin k ≃ Fin 24 := finSumFinEquiv.trans (finCongr hrk)
  let U : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := Matrix.of fun i j => B i (e j)
  have hHU : H = U * G.submatrix e e * Uᵀ := by
    ext i j
    change B i ⬝ᵥ G *ᵥ B j = _
    rw [Matrix.mul_assoc, mul_apply, dotProduct, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_apply, mulVec, dotProduct, ← e.sum_comp]
    rfl
  have hH1 : H.det = 1 := by
    have h1 : H.det = U.det * U.det := by
      rw [hHU, det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hd, mul_one]
    have h2 : IsUnit H.det := IsUnit.of_mul_eq_one K.det (by rw [← det_mul, hHK, det_one])
    rcases Int.isUnit_iff.mp h2 with h | h
    · exact h
    · nlinarith [mul_self_nonneg U.det]
  have hblock : H * fromBlocks 1 K.toBlocks₁₂ 0 K.toBlocks₂₂ =
      fromBlocks H.toBlocks₁₁ 0 H.toBlocks₂₁ 1 := by
    have hHb : H = fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ :=
      (fromBlocks_toBlocks H).symm
    have hKb : K = fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ :=
      (fromBlocks_toBlocks K).symm
    have h1 := hHK
    rw [hHb, hKb, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h1
    conv_lhs => rw [hHb]
    rw [fromBlocks_multiply, h1.2.1, h1.2.2.2]
    simp
  have hdet : K.toBlocks₂₂.det = H.toBlocks₁₁.det := by
    have h1 := congrArg det hblock
    rw [det_mul, hH1, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at h1
    simpa using h1
  let v : Fin k → perp G W := fun j => ⟨C (Sum.inr j), hCp j⟩
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ∑ j, c j • C (Sum.inr j) = 0 := by
      have := congrArg (Submodule.subtype (perp G W)) hc
      simpa [map_sum, v] using this
    have h2 := pair_sum G (B (Sum.inr i)) c (fun j => C (Sum.inr j))
    rw [h1] at h2
    simpa [hBC] using h2.symm
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨y, hy⟩ -
    have h1 : (⟨y, hy⟩ : perp G W) = ∑ j, (B (Sum.inr j) ⬝ᵥ G *ᵥ y) • v j := by
      apply Subtype.ext
      have h2 := expC y
      rw [Fintype.sum_sum_type] at h2
      simp only [hy _ (hBW _), zero_smul, Finset.sum_const_zero, zero_add] at h2
      simpa [v] using h2
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨⟨Module.Basis.mk hli hsp, ?_⟩, ?_⟩
  · simp only [Module.Basis.mk_apply]
    refine Eq.trans hdet ?_
    rw [← hb]
    congr 1
    ext i j
    change B (Sum.inl i) ⬝ᵥ G *ᵥ B (Sum.inl j) = _
    rw [hB, hB]; rfl
  · apply le_antisymm
    · intro y hy
      have h2 := expB y
      rw [Fintype.sum_sum_type] at h2
      simp only [hy _ (hCp _), zero_smul, Finset.sum_const_zero, add_zero] at h2
      rw [h2]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hBW j)
    · intro x hx y hy
      rw [pair_symm hG]
      exact hy x hx

end KBNiem
open KBNiem

theorem OMA.solution : type_of% @OMA.S_mo_269090_c2.main := by
  rintro G ⟨hp, hd, -⟩
  have hG : Gᵀ = G := by
    ext i j
    have := congrFun (congrFun hp.isHermitian i) j
    simpa using this
  have A := fun W d hW h => core (r := 18) (k := 6) rfl hG hd W d hW h
  have A' := fun W d hW h => core (r := 6) (k := 18) rfl hG hd W d hW h
  refine ⟨fun W d hW h => ⟨prim_perp G W, A W d hW h⟩, ?_⟩
  ext d
  constructor
  · rintro ⟨W, hW, hr, h⟩
    obtain ⟨h1, h2⟩ := A W d hW h
    exact ⟨perp G W, prim_perp G W, by rw [h2]; exact hr, h1⟩
  · rintro ⟨K, hK, hr, h⟩
    exact ⟨perp G K, prim_perp G K, hr, (A' K d hK h).1⟩
