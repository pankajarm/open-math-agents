import OMAStatements.S_mo_342482
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_342482.Proof

open OMA.S_mo_342482 Matrix

private lemma isUnit_det_of_li_rows {n : ℕ} {L : Type} [Field L]
    (M : Matrix (Fin n) (Fin n) L) (hli : LinearIndependent L M) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hsum : ∑ i, v i • M i = 0 := by
    ext j; simpa [Matrix.vecMul, dotProduct] using congrFun hv0 j
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v hsum))

private lemma det_map_eq {n : ℕ} {E L : Type} [Field E] [Field L] [Algebra E L]
    (M : Matrix (Fin n) (Fin n) E) :
    (M.map (algebraMap E L)).det = algebraMap E L M.det :=
  ((algebraMap E L).map_det M).symm

-- =========================================================================
-- Helper 1: Trace of a matrix in repAlgebra E ρ lies in E
-- =========================================================================

private lemma repAlgebra_eq_span {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    (repAlgebra E ρ).toSubmodule =
      Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
  apply le_antisymm
  · intro x hx
    change x ∈ Algebra.adjoin E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) at hx
    let S : Subalgebra E (Matrix (Fin n) (Fin n) L) :=
      { Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) with
        one_mem' := Submodule.subset_span ⟨1, by simp⟩
        mul_mem' := by
          intro a b ha hb
          refine Submodule.span_induction (p := fun a _ => a * b ∈ Submodule.span E _) ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨g, rfl⟩
            refine Submodule.span_induction (p := fun b _ => (ρ g : Matrix (Fin n) (Fin n) L) * b ∈ Submodule.span E _) ?_ ?_ ?_ ?_ hb
            · rintro _ ⟨h, rfl⟩
              exact Submodule.subset_span ⟨g * h, by simp⟩
            · simp
            · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx; rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hx
          · simp
          · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c hx
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, by simp⟩) }
    have hle : Algebra.adjoin E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) ≤ S :=
      Algebra.adjoin_le (fun _ hx => Submodule.subset_span hx)
    exact hle hx
  · exact Submodule.span_le.mpr Algebra.subset_adjoin

private lemma trace_mem_range_of_mem_repAlgebra {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (htr : HasTraceIn E ρ) {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ repAlgebra E ρ) :
    ∃ t : E, Matrix.trace x = algebraMap E L t := by
  have hx' : x ∈ Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
    rw [← repAlgebra_eq_span]; exact hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨g, rfl⟩; exact htr g
  · exact ⟨0, by simp⟩
  · rintro a b _ _ ⟨ta, hta⟩ ⟨tb, htb⟩
    exact ⟨ta + tb, by rw [Matrix.trace_add, hta, htb, map_add]⟩
  · rintro c a _ ⟨ta, hta⟩
    exact ⟨c * ta, by rw [Matrix.trace_smul, hta, Algebra.smul_def, map_mul]⟩

-- =========================================================================
-- Helper 2: Conjugability implies HasTraceIn
-- =========================================================================

private lemma hasTraceIn_of_isConjugableInto {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hconj : IsConjugableInto E ρ) : HasTraceIn E ρ := by
  rcases hconj with ⟨P, hP⟩
  intro g
  rcases hP g with ⟨M, hM⟩
  refine ⟨Matrix.trace (M : Matrix (Fin n) (Fin n) E), ?_⟩
  have h1 : Matrix.trace ((P : Matrix (Fin n) (Fin n) L) * (ρ g : Matrix (Fin n) (Fin n) L) *
      (P⁻¹ : Matrix (Fin n) (Fin n) L)) = Matrix.trace (ρ g : Matrix (Fin n) (Fin n) L) := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul (P : Matrix (Fin n) (Fin n) L) P.det.isUnit, Matrix.one_mul]
  rw [← h1, hM]
  simp [Matrix.trace, Matrix.diag, map_sum]

-- =========================================================================
-- Helper 3: Nondegeneracy of trace pairing and E-basis of repAlgebra E ρ
-- =========================================================================

private lemma exists_basis_of_isAbsIrred {n : ℕ} {L G : Type} [Field L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (hirr : IsAbsIrred ρ) :
    ∃ (b : Fin (n * n) → G),
      LinearIndependent L (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L)) ∧
      Submodule.span L (Set.range (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L))) = ⊤ := by
  have hspan : ⊤ ≤ Submodule.span L (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
    rw [hirr]
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent L (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L)))
  have hs_span : Submodule.span L s = ⊤ := by
    rw [hs_sp, hirr]
  let B : Module.Basis s L (Matrix (Fin n) (Fin n) L) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_span])
  haveI : Finite s := Module.Finite.finite_basis B
  haveI : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = n * n := by
    have h1 := Module.finrank_eq_card_basis B
    have h2 : Module.finrank L (Matrix (Fin n) (Fin n) L) = n * n := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    omega
  let e : Fin (n * n) ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hmem : ∀ i : Fin (n * n), ∃ g : G, (ρ g : Matrix (Fin n) (Fin n) L) = (e i).val := by
    intro i; exact hs_sub (e i).property
  choose b hb using hmem
  refine ⟨b, ?_, ?_⟩
  · have hli : LinearIndependent L (fun i : Fin (n * n) => (e i).val) :=
      hs_li.comp e e.injective
    simpa [hb] using hli
  · have hr : Set.range (fun i : Fin (n * n) => (ρ (b i) : Matrix (Fin n) (Fin n) L)) = s := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; dsimp only; rw [hb]; exact (e i).property
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        dsimp only; rw [hb]; simp
    rw [hr, hs_span]

private lemma trace_eq_zero_of_mul_eq_zero {n : ℕ} {L : Type} [Field L]
    (A : Matrix (Fin n) (Fin n) L) (h : ∀ B : Matrix (Fin n) (Fin n) L, Matrix.trace (A * B) = 0) :
    A = 0 := by
  ext i j
  have h1 := h (Matrix.single j i (1 : L))
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and] at h1
  exact h1

private lemma gram_matrix_isUnit {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (htr : HasTraceIn E ρ)
    (b : Fin (n * n) → G)
    (hli : LinearIndependent L (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L)))
    (hsp : Submodule.span L (Set.range (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L))) = ⊤) :
    ∃ Gmat : Matrix (Fin (n * n)) (Fin (n * n)) E,
      IsUnit Gmat.det ∧
      ∀ i j, algebraMap E L (Gmat i j) =
        Matrix.trace ((ρ (b i) : Matrix (Fin n) (Fin n) L) * (ρ (b j) : Matrix (Fin n) (Fin n) L)) := by
  have htr_ij : ∀ i j : Fin (n * n), ∃ t : E,
      Matrix.trace ((ρ (b i) : Matrix (Fin n) (Fin n) L) * (ρ (b j) : Matrix (Fin n) (Fin n) L)) =
        algebraMap E L t := by
    intro i j
    have : (ρ (b i) : Matrix (Fin n) (Fin n) L) * (ρ (b j) : Matrix (Fin n) (Fin n) L) =
        (ρ (b i * b j) : Matrix (Fin n) (Fin n) L) := by simp
    rw [this]; exact htr (b i * b j)
  choose Gmat0 hGmat using htr_ij
  let Gmat : Matrix (Fin (n * n)) (Fin (n * n)) E := Matrix.of Gmat0
  refine ⟨Gmat, ?_, fun i j => (hGmat i j).symm⟩
  rw [isUnit_iff_ne_zero]
  intro hdet0
  have hdetL : (Gmat.map (algebraMap E L)).det = 0 := by
    rw [det_map_eq, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetL
  let A : Matrix (Fin n) (Fin n) L := ∑ j, v j • (ρ (b j) : Matrix (Fin n) (Fin n) L)
  have hA_tr : ∀ B : Matrix (Fin n) (Fin n) L, Matrix.trace (B * A) = 0 := by
    intro B
    have hB : B ∈ Submodule.span L (Set.range (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L))) := by
      rw [hsp]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨i, rfl⟩
      have hi := congrFun hv0 i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
      calc Matrix.trace ((ρ (b i) : Matrix (Fin n) (Fin n) L) * A)
          = ∑ j, v j * Matrix.trace ((ρ (b i) : Matrix (Fin n) (Fin n) L) * (ρ (b j) : Matrix (Fin n) (Fin n) L)) := by
            simp [A, Matrix.mul_sum, Matrix.trace_sum, Algebra.mul_smul_comm, Matrix.trace_smul]
        _ = ∑ j, algebraMap E L (Gmat i j) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Gmat, Matrix.of_apply]
            rw [← hGmat i j]; ring
        _ = 0 := hi
    · simp
    · intro x y _ _ hx hy; rw [add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx; rw [Algebra.smul_mul_assoc, Matrix.trace_smul, hx, smul_zero]
  have hA0 : A = 0 := by
    apply trace_eq_zero_of_mul_eq_zero
    intro B; rw [Matrix.trace_mul_comm]; exact hA_tr B
  have hv_zero : ∀ j, v j = 0 := fun j =>
    (Fintype.linearIndependent_iff.mp hli) v hA0 j
  exact hv_ne (funext hv_zero)

private lemma exists_E_basis_repAlgebra {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ) :
    ∃ (b : Fin (n * n) → G),
      LinearIndependent L (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L)) ∧
      Submodule.span L (Set.range (fun i => (ρ (b i) : Matrix (Fin n) (Fin n) L))) = ⊤ ∧
      ∀ x ∈ repAlgebra E ρ, ∃ c : Fin (n * n) → E,
        x = ∑ i, (algebraMap E L (c i)) • (ρ (b i) : Matrix (Fin n) (Fin n) L) := by
  obtain ⟨b, hli, hsp⟩ := exists_basis_of_isAbsIrred ρ hirr
  obtain ⟨Gmat, hGunit, hGeq⟩ := gram_matrix_isUnit ρ htr b hli hsp
  refine ⟨b, hli, hsp, fun x hx => ?_⟩
  let B : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L) :=
    Module.Basis.mk hli (by rw [hsp])
  let vL : Fin (n * n) → L := fun i => B.repr x i
  have hx_eq : x = ∑ i, vL i • (ρ (b i) : Matrix (Fin n) (Fin n) L) := by
    have h1 := (B.sum_repr x).symm
    simpa [B, vL] using h1
  have htr_x : ∀ i : Fin (n * n), ∃ w : E,
      Matrix.trace ((ρ (b i) : Matrix (Fin n) (Fin n) L) * x) = algebraMap E L w := by
    intro i
    exact trace_mem_range_of_mem_repAlgebra ρ htr
      ((repAlgebra E ρ).mul_mem (Algebra.subset_adjoin ⟨b i, rfl⟩) hx)
  choose w hw using htr_x
  let c : Fin (n * n) → E := Gmat⁻¹.mulVec w
  have hc_eq : ∀ i, algebraMap E L (c i) = vL i := by
    have hmul : (Gmat.map (algebraMap E L)).mulVec vL = (fun i => algebraMap E L (w i)) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← hw i, hx_eq]
      simp only [Matrix.mul_sum, Matrix.trace_sum, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hGeq i j]; ring
    have hmul2 : (Gmat.map (algebraMap E L)).mulVec (fun j => algebraMap E L (c j)) =
        (fun i => algebraMap E L (w i)) := by
      have h1 : Gmat.mulVec c = w := by
        simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Gmat hGunit]
      ext i
      have h2 := congrFun h1 i
      rw [← h2]
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hGunitL : IsUnit (Gmat.map (algebraMap E L)).det := by
      rw [det_map_eq]
      exact hGunit.map (algebraMap E L)
    have hinv_eq : (fun j => algebraMap E L (c j)) = vL := by
      have h1 := congrArg ((Gmat.map (algebraMap E L))⁻¹.mulVec) (hmul2.trans hmul.symm)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGunitL] using h1
    exact congrFun hinv_eq
  refine ⟨c, ?_⟩
  rw [hx_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc_eq i]

private lemma finrank_repAlgebra {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ) :
    Module.finrank E (repAlgebra E ρ) = n * n := by
  obtain ⟨b, hli, _, hspan⟩ := exists_E_basis_repAlgebra ρ hirr htr
  let v : Fin (n * n) → repAlgebra E ρ := fun i => ⟨(ρ (b i) : Matrix (Fin n) (Fin n) L),
    Algebra.subset_adjoin ⟨b i, rfl⟩⟩
  have hsmul_E : ∀ (c : E) (M : Matrix (Fin n) (Fin n) L), c • M = (algebraMap E L c) • M := fun c M => by
    ext p q; simp [Matrix.smul_apply, Algebra.smul_def]
  have hliE : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcL : ∑ i, (algebraMap E L (c i)) • (ρ (b i) : Matrix (Fin n) (Fin n) L) = 0 := by
      have hval := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, ZeroMemClass.coe_zero, hsmul_E, v] at hval
      exact hval
    intro i
    have h0 := (Fintype.linearIndependent_iff.mp hli) (fun j => algebraMap E L (c j)) hcL i
    exact (RingHom.injective (algebraMap E L)) (by simpa using h0)
  have hspE : Submodule.span E (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc⟩ := hspan x.val x.property
    have hx_eq : x = ∑ i, c i • v i := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, hsmul_E, v]
      exact hc
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Module.Basis (Fin (n * n)) E (repAlgebra E ρ) := Module.Basis.mk hliE (by rw [hspE])
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

private lemma center_repAlgebra {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ) :
    ∀ x : repAlgebra E ρ,
      (∀ y : repAlgebra E ρ, x * y = y * x) ↔ ∃ c : E, x = algebraMap E (repAlgebra E ρ) c := by
  intro x
  constructor
  · intro hcomm
    have hcomm_all : ∀ B : Matrix (Fin n) (Fin n) L, x.val * B = B * x.val := by
      intro B
      have hB : B ∈ Submodule.span L (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
        rw [hirr]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
      · rintro _ ⟨g, rfl⟩
        exact congrArg Subtype.val (hcomm ⟨(ρ g : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g, rfl⟩⟩)
      · simp
      · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb]
      · intro c a _ ha; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha]
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, Subtype.ext ?_⟩
      ext i; exact Fin.elim0 i
    · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let cL : L := x.val i0 i0
      have hx_scalar : x.val = cL • (1 : Matrix (Fin n) (Fin n) L) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have h1 := congrFun (congrFun (hcomm_all (Matrix.single i i0 (1 : L))) i) i0
          simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at h1
          have h2 : x.val i i = x.val i0 i0 := by
            simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
          simp [cL, h2]
        · have h1 := congrFun (congrFun (hcomm_all (Matrix.single j j (1 : L))) i) j
          simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply] at h1
          have h2 : x.val i j = 0 := by
            simpa [Ne.symm hij, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1
          simp [hij, h2]
      -- Now show cL ∈ E using 1 ∈ repAlgebra E ρ and E-basis
      -- Actually, even simpler: (1 : M_n(L)) is in repAlgebra E ρ, and by E-basis,
      -- if x.val = cL • 1, express 1 = ∑ d_i b_i (d_i ∈ E) and x = ∑ e_i b_i (e_i ∈ E).
      -- Since 1 ≠ 0, some d_k ≠ 0, and by L-linear independence cL * d_k = e_k, so cL = e_k / d_k ∈ E!
      obtain ⟨b, hli, _, hspan⟩ := exists_E_basis_repAlgebra ρ hirr htr
      obtain ⟨d, hd⟩ := hspan 1 (repAlgebra E ρ).one_mem
      obtain ⟨e, he⟩ := hspan x.val x.property
      have hd_ne : ∃ k, d k ≠ 0 := by
        by_contra hall
        push_neg at hall
        have h10 : (1 : Matrix (Fin n) (Fin n) L) = 0 := by
          rw [hd]; simp [hall]
        have h01 := congrFun (congrFun h10 i0) i0
        simp at h01
      rcases hd_ne with ⟨k, hdk⟩
      refine ⟨e k / d k, Subtype.ext ?_⟩
      have hlin : ∑ i, (algebraMap E L (e i) - cL * algebraMap E L (d i)) •
          (ρ (b i) : Matrix (Fin n) (Fin n) L) = 0 := by
        have h1 : x.val - cL • (1 : Matrix (Fin n) (Fin n) L) = 0 := by rw [hx_scalar, sub_self]
        rw [he, hd, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
        convert h1 using 2 with i _
        rw [smul_smul, sub_smul]
      have hk := (Fintype.linearIndependent_iff.mp hli) _ hlin k
      have hcL : cL = algebraMap E L (e k / d k) := by
        rw [map_div₀]
        have hdkL : algebraMap E L (d k) ≠ 0 :=
          fun h => hdk (RingHom.injective (algebraMap E L) (by simpa using h))
        have : algebraMap E L (e k) = cL * algebraMap E L (d k) := sub_eq_zero.mp hk
        rw [this, mul_div_cancel_right₀ _ hdkL]
      rw [hx_scalar, hcL]
      change (algebraMap E L (e k / d k)) • (1 : Matrix (Fin n) (Fin n) L) =
        algebraMap E (Matrix (Fin n) (Fin n) L) (e k / d k)
      ext a b
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [Algebra.smul_def]
  · rintro ⟨c, rfl⟩ y
    rw [Algebra.commutes]

-- =========================================================================
-- Helper 4: Part 1 ↔ and Part 2a (Rank-1 idempotent descent)
-- =========================================================================

private lemma isConjugableInto_of_algEquiv {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (φ : repAlgebra E ρ ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    IsConjugableInto E ρ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, fun g => ⟨1, ?_⟩⟩
    ext i; exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let Emat : Fin n → Fin n → repAlgebra E ρ := fun i j => φ.symm (Matrix.single i j (1 : E))
    have hE_mul : ∀ i j k l, Emat i j * Emat k l = if j = k then Emat i l else 0 := by
      intro i j k l
      apply φ.injective
      by_cases hjk : j = k
      · subst hjk
        simp only [Emat, map_mul, AlgEquiv.apply_symm_apply, ↓reduceIte]
        ext a b; simp [Matrix.mul_apply, Matrix.single, ite_and]; split_ifs <;> rfl
      · simp only [Emat, map_mul, AlgEquiv.apply_symm_apply, hjk, ↓reduceIte, map_zero]
        ext a b; simp [Matrix.mul_apply, Matrix.single]
        apply Finset.sum_eq_zero; intro r _; split_ifs <;> simp_all
    have hE_sum : ∑ i : Fin n, Emat i i = 1 := by
      apply φ.injective
      rw [map_sum, map_one]
      ext a b
      simp [Emat, Matrix.sum_apply, Matrix.single, Matrix.one_apply, ite_and]
    have hE00_ne : (Emat i0 i0).val ≠ 0 := by
      intro h0
      have : Emat i0 i0 = 0 := Subtype.ext h0
      have h1 := congrArg φ this
      simp only [Emat, AlgEquiv.apply_symm_apply, map_zero] at h1
      have h2 := congrFun (congrFun h1 i0) i0
      simp [Matrix.single] at h2
    -- Pick a vector u : Fin n → L such that v0 := (Emat i0 i0).val.mulVec u ≠ 0
    have hex_v0 : ∃ v0 : Fin n → L, v0 ≠ 0 ∧ (Emat i0 i0).val.mulVec v0 = v0 := by
      have hex_col : ∃ j : Fin n, (fun i => (Emat i0 i0).val i j) ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hE00_ne; ext i j; exact congrFun (hall j) i
      rcases hex_col with ⟨j, hj⟩
      refine ⟨(Emat i0 i0).val.mulVec (Pi.single j 1), ?_, ?_⟩
      · intro h0; apply hj; ext i
        have hi := congrFun h0 i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      · rw [Matrix.mulVec_mulVec]
        have hsq : (Emat i0 i0).val * (Emat i0 i0).val = (Emat i0 i0).val := by
          have := congrArg Subtype.val (hE_mul i0 i0 i0 i0)
          simpa using this
        rw [hsq]
    rcases hex_v0 with ⟨v0, hv0_ne, hv0_fix⟩
    -- Define Q : Matrix (Fin n) (Fin n) L whose j-th column is (Emat j i0).val.mulVec v0
    let Q : Matrix (Fin n) (Fin n) L := Matrix.of fun r j => ((Emat j i0).val.mulVec v0) r
    have hQ_li : LinearIndependent L (fun j : Fin n => fun r => Q r j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hmul : (Emat i0 j).val.mulVec (∑ k, c k • (fun r => Q r k)) = 0 := by
        rw [hc, Matrix.mulVec_zero]
      rw [Matrix.mulVec_sum] at hmul
      have hterm : ∀ k : Fin n, (Emat i0 j).val.mulVec (c k • (fun r => Q r k)) =
          if j = k then c j • v0 else 0 := by
        intro k
        rw [Matrix.mulVec_smul]
        change c k • ((Emat i0 j).val.mulVec ((Emat k i0).val.mulVec v0)) = _
        rw [Matrix.mulVec_mulVec]
        have hm := congrArg Subtype.val (hE_mul i0 j k i0)
        simp only [Subalgebra.coe_mul, apply_ite Subtype.val, ZeroMemClass.coe_zero] at hm
        rw [hm]
        split_ifs with hjk
        · subst hjk; rw [hv0_fix]
        · simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right hv0_ne
    have hQ_det : IsUnit Q.det := by
      have hli_cols : LinearIndependent L Qᵀ := hQ_li
      rw [← Matrix.det_transpose]
      exact isUnit_det_of_li_rows _ hli_cols
    let Qu : Matrix.GeneralLinearGroup (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det.ne_zero
    -- For every x ∈ repAlgebra E ρ, x.val * Q = Q * (φ x).map (algebraMap E L)
    have hconj_all : ∀ x : repAlgebra E ρ,
        x.val * Q = Q * (φ x).map (algebraMap E L) := by
      intro x
      have hx_sum : x = ∑ a : Fin n, ∑ b : Fin n, (φ x a b) • Emat a b := by
        apply φ.injective
        simp only [map_sum, map_smul, Emat, AlgEquiv.apply_symm_apply]
        ext a b
        simp [Matrix.sum_apply, Matrix.single, ite_and]
      ext r j
      have hcol : (x.val * Q) r j = (x.val.mulVec ((Emat j i0).val.mulVec v0)) r := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      rw [hcol, Matrix.mulVec_mulVec]
      have hx_mul : x * Emat j i0 = ∑ a : Fin n, (φ x a j) • Emat a i0 := by
        conv_lhs => rw [hx_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        have : ∀ b : Fin n, ((φ x a b) • Emat a b) * Emat j i0 =
            if b = j then (φ x a j) • Emat a i0 else 0 := by
          intro b
          rw [Algebra.smul_mul_assoc, hE_mul]
          split_ifs with hbj
          · subst hbj; rfl
          · simp
        simp [this]
      have hx_mul_val := congrArg Subtype.val hx_mul
      simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul] at hx_mul_val
      have hsmul_E : ∀ (c : E) (M : Matrix (Fin n) (Fin n) L), c • M = (algebraMap E L c) • M := fun c M => by
        ext p q; simp [Matrix.smul_apply, Algebra.smul_def]
      simp only [hsmul_E] at hx_mul_val
      rw [hx_mul_val, Matrix.sum_mulVec]
      simp only [Matrix.mul_apply, Matrix.map_apply, Q, Matrix.of_apply, Finset.sum_apply,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine ⟨Qu⁻¹, fun g => ?_⟩
    let xg : repAlgebra E ρ := ⟨(ρ g : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g, rfl⟩⟩
    let xginv : repAlgebra E ρ := ⟨(ρ g⁻¹ : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g⁻¹, rfl⟩⟩
    have hmul1 : φ xg * φ xginv = 1 := by
      rw [← map_mul]; convert map_one φ; apply Subtype.ext; simp [xg, xginv]
    have hmul2 : φ xginv * φ xg = 1 := by
      rw [← map_mul]; convert map_one φ; apply Subtype.ext; simp [xg, xginv]
    let M : Matrix.GeneralLinearGroup (Fin n) E :=
      { val := φ xg, inv := φ xginv, val_inv := hmul1, inv_val := hmul2 }
    refine ⟨M, ?_⟩
    have h1 := hconj_all xg
    change (ρ g : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) =
      (Qu : Matrix (Fin n) (Fin n) L) * (M : Matrix (Fin n) (Fin n) E).map (algebraMap E L) at h1
    have hinv_eq : (((Qu⁻¹ : Matrix.GeneralLinearGroup (Fin n) L) : Matrix (Fin n) (Fin n) L))⁻¹ =
        (Qu : Matrix (Fin n) (Fin n) L) := by
      apply Matrix.inv_eq_left_inv
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.mul_assoc, hinv_eq, h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]

private lemma algEquiv_of_isConjugableInto {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (hconj : IsConjugableInto E ρ) :
    Nonempty (repAlgebra E ρ ≃ₐ[E] Matrix (Fin n) (Fin n) E) := by
  have htr : HasTraceIn E ρ := hasTraceIn_of_isConjugableInto ρ hconj
  rcases hconj with ⟨P, hP⟩
  let mapL : Matrix (Fin n) (Fin n) E →ₐ[E] Matrix (Fin n) (Fin n) L :=
    { toFun := fun M => M.map (algebraMap E L)
      map_one' := by ext i j; simp [Matrix.one_apply, apply_ite]
      map_mul' := fun A B => by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
      map_zero' := by ext i j; simp
      map_add' := fun A B => by ext i j; simp
      commutes' := fun c => by
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [Algebra.smul_def] }
  have hmapL_inj : Function.Injective mapL := by
    intro A B h
    ext i j
    exact RingHom.injective (algebraMap E L) (congrFun (congrFun h i) j)
  let conjL : Matrix (Fin n) (Fin n) L →ₐ[E] Matrix (Fin n) (Fin n) L :=
    { toFun := fun X => (P : Matrix (Fin n) (Fin n) L) * X * (P⁻¹ : Matrix (Fin n) (Fin n) L)
      map_one' := by simp
      map_mul' := fun A B => by
        simp only [Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (P⁻¹ : Matrix (Fin n) (Fin n) L),
          Matrix.nonsing_inv_mul (P : Matrix (Fin n) (Fin n) L) P.det.isUnit, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  have him : ∀ x ∈ repAlgebra E ρ, ∃ M : Matrix (Fin n) (Fin n) E, conjL x = mapL M := by
    intro x hx
    have hx' : x ∈ Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
      rw [← repAlgebra_eq_span]; exact hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨g, rfl⟩
      rcases hP g with ⟨M, hM⟩
      exact ⟨M, hM⟩
    · exact ⟨0, by simp⟩
    · rintro a b _ _ ⟨Ma, hMa⟩ ⟨Mb, hMb⟩
      exact ⟨Ma + Mb, by rw [map_add, hMa, hMb, map_add]⟩
    · rintro c a _ ⟨Ma, hMa⟩
      exact ⟨c • Ma, by rw [map_smul, hMa, map_smul]⟩
  choose f hf using fun x : repAlgebra E ρ => him x.val x.property
  let φ : repAlgebra E ρ →ₐ[E] Matrix (Fin n) (Fin n) E :=
    { toFun := f
      map_one' := hmapL_inj (by rw [← hf 1, map_one]; exact map_one conjL)
      map_mul' := fun x y => hmapL_inj (by rw [← hf (x * y), map_mul, ← hf x, ← hf y]; exact map_mul conjL x.val y.val)
      map_zero' := hmapL_inj (by rw [← hf 0, map_zero]; exact map_zero conjL)
      map_add' := fun x y => hmapL_inj (by rw [← hf (x + y), map_add, ← hf x, ← hf y]; exact map_add conjL x.val y.val)
      commutes' := fun c => hmapL_inj (by rw [← hf _, AlgHom.commutes]; exact AlgHom.commutes conjL c) }
  have hφ_inj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    have h1 : conjL x.val = conjL y.val := by rw [hf x, hf y]; exact congrArg mapL h
    have h2 := congrArg (fun Z => (P⁻¹ : Matrix (Fin n) (Fin n) L) * Z * (P : Matrix (Fin n) (Fin n) L)) h1
    simpa [conjL, Matrix.mul_assoc] using h2
  have hfin1 : Module.finrank E (repAlgebra E ρ) = n * n := finrank_repAlgebra ρ hirr htr
  have hfin2 : Module.finrank E (Matrix (Fin n) (Fin n) E) = n * n := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  haveI : FiniteDimensional E (repAlgebra E ρ) :=
    Module.Finite.of_injective φ.toLinearMap hφ_inj
  have hφ_bij : Function.Bijective φ := by
    refine ⟨hφ_inj, ?_⟩
    have hlin : Function.Injective φ.toLinearMap := hφ_inj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin1.trans hfin2.symm)).mp hlin
  exact ⟨AlgEquiv.ofBijective φ hφ_bij⟩

-- Part 2a: Rank-1 idempotent implies IsConjugableInto
private lemma isConjugableInto_of_rankOneIdempotent {n : ℕ} {E L G : Type} [Field E] [Field L]
    [Algebra E L] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (e : Matrix (Fin n) (Fin n) L) (he_mem : e ∈ repAlgebra E ρ)
    (he_rk1 : IsRankOneIdempotent e) :
    IsConjugableInto E ρ := by
  rcases he_rk1 with ⟨he2, u, w, hwu, he_eq⟩
  -- For any a ∈ repAlgebra E ρ, e * a * e = (w · (a * u)) • e, and w · (a * u) = tr(a * e) ∈ E!
  have htr_ae : ∀ a : Matrix (Fin n) (Fin n) L, Matrix.trace (a * e) = dotProduct w (a.mulVec u) := by
    intro a
    simp only [he_eq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Consider the E-linear map Φ : repAlgebra E ρ →ₗ[E] (Fin n → L) given by a ↦ a.val.mulVec u.
  -- Its image W = range Φ is an E-subspace of L^n that spans L^n over L and has dim_E W = n.
  -- Even simpler: pick n elements a_1, ..., a_n ∈ repAlgebra E ρ such that a_i.mulVec u is an L-basis of L^n!
  have hspan_u : Submodule.span L (Set.range (fun a : repAlgebra E ρ => a.val.mulVec u)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let M : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => v i * w j
    have hMu : M.mulVec u = v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      calc ∑ j, v i * w j * u j = v i * ∑ j, w j * u j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = v i := by rw [show ∑ j, w j * u j = dotProduct w u from rfl, hwu, mul_one]
    have hM : M ∈ Submodule.span L (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
      rw [hirr]; trivial
    rw [← hMu]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨⟨(ρ g : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g, rfl⟩⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [Matrix.add_mulVec]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c hx
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent L (Set.range (fun a : repAlgebra E ρ => a.val.mulVec u))
  have hs_top : Submodule.span L s = ⊤ := by rw [hs_sp, hspan_u]
  let B : Module.Basis s L (Fin n → L) := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_top])
  haveI : Finite s := Module.Finite.finite_basis B
  haveI : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at h1; omega
  let equiv : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hmem : ∀ i : Fin n, ∃ a : repAlgebra E ρ, a.val.mulVec u = (equiv i).val :=
    fun i => hs_sub (equiv i).property
  choose a ha using hmem
  let Q : Matrix (Fin n) (Fin n) L := Matrix.of fun r j => (a j).val.mulVec u r
  have hQ_li : LinearIndependent L (fun j : Fin n => fun r => Q r j) := by
    have h1 : LinearIndependent L (fun j : Fin n => (equiv j).val) := hs_li.comp equiv equiv.injective
    simpa [Q, ha] using h1
  have hQ_det : IsUnit Q.det := by
    rw [← Matrix.det_transpose]
    exact isUnit_det_of_li_rows _ hQ_li
  let Qu : Matrix.GeneralLinearGroup (Fin n) L :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det.ne_zero
  -- Also find dual elements b_i ∈ repAlgebra E ρ such that tr(b_i * a_j * e) = δ_{ij}!
  -- Wait: for each i, let w_i : Fin n → L be the i-th row of Q⁻¹; then w_i · (a_j u) = δ_{ij}.
  -- Since repAlgebra E ρ spans M_n(L) over L, let M_i = u ⊗ w_i ∈ M_n(L)...
  -- Even simpler: for ANY x ∈ repAlgebra E ρ, x.val * Q = Q * C for a unique C ∈ M_n(L),
  -- and we just need to show C has entries in E!
  -- How? For any b ∈ repAlgebra E ρ, tr(b * x * a_j * e) = w · (b * x * a_j * u) = ∑_k C_{kj} * tr(b * a_k * e)!
  -- Since {a_k u} is an L-basis of L^n, for each i there exists M_i ∈ M_n(L) with M_i * (a_k u) = δ_{ik} u,
  -- and writing M_i as an L-linear combination of ρ(G), we can pick b_1, ..., b_n ∈ repAlgebra E ρ
  -- such that the n×n Gram matrix G_{ij} = tr(b_i * a_j * e) ∈ E is invertible!
  have hdual_span : ∀ f : Fin n → L, ∃ b ∈ Submodule.span L (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))),
      ∀ j : Fin n, dotProduct w (b.mulVec ((a j).val.mulVec u)) = f j := by
    intro f
    let v_row : Fin n → L := f ᵥ* Q⁻¹
    let M : Matrix (Fin n) (Fin n) L := Matrix.of fun r c => u r * v_row c
    refine ⟨M, by rw [hirr]; trivial, fun j => ?_⟩
    have h1 : M.mulVec ((a j).val.mulVec u) = (dotProduct v_row ((a j).val.mulVec u)) • u := by
      ext r
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1, dotProduct_smul, smul_eq_mul, hwu, mul_one]
    have h2 : dotProduct v_row (fun r => Q r j) = (v_row ᵥ* Q) j := rfl
    change dotProduct v_row (fun r => Q r j) = f j
    rw [h2]
    simp [v_row, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Q hQ_det]
  -- So the linear forms g ↦ (j ↦ tr(ρ(g) * a_j * e)) span (Fin n → L)!
  have hspan_dual : Submodule.span L (Set.range (fun g : G =>
      (fun j : Fin n => dotProduct w ((ρ g : Matrix (Fin n) (Fin n) L).mulVec ((a j).val.mulVec u))))) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨b, hb, hbf⟩ := hdual_span f
    have hfeq : f = fun j => dotProduct w (b.mulVec ((a j).val.mulVec u)) := (funext hbf).symm
    rw [hfeq]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩
    · simp; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : (fun j => dotProduct w ((x + y).mulVec ((a j).val.mulVec u))) =
          (fun j => dotProduct w (x.mulVec ((a j).val.mulVec u))) +
          (fun j => dotProduct w (y.mulVec ((a j).val.mulVec u))) := by
        ext j; simp [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : (fun j => dotProduct w ((c • x).mulVec ((a j).val.mulVec u))) =
          c • (fun j => dotProduct w (x.mulVec ((a j).val.mulVec u))) := by
        ext j; simp [Matrix.smul_mulVec, dotProduct_smul]
      rw [this]; exact Submodule.smul_mem _ c hx
  obtain ⟨sd, hsd_sub, hsd_sp, hsd_li⟩ := exists_linearIndependent L (Set.range (fun g : G =>
      (fun j : Fin n => dotProduct w ((ρ g : Matrix (Fin n) (Fin n) L).mulVec ((a j).val.mulVec u)))))
  have hsd_top : Submodule.span L sd = ⊤ := by rw [hsd_sp, hspan_dual]
  let Bd : Module.Basis sd L (Fin n → L) := Module.Basis.mk hsd_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hsd_top])
  haveI : Finite sd := Module.Finite.finite_basis Bd
  haveI : Fintype sd := Fintype.ofFinite sd
  have hcard_sd : Fintype.card sd = n := by
    have h1 := Module.finrank_eq_card_basis Bd
    rw [Module.finrank_fin_fun] at h1; omega
  let equivd : Fin n ≃ sd := (Fintype.equivFinOfCardEq hcard_sd).symm
  have hmemd : ∀ i : Fin n, ∃ g : G,
      (fun j : Fin n => dotProduct w ((ρ g : Matrix (Fin n) (Fin n) L).mulVec ((a j).val.mulVec u))) =
        (equivd i).val :=
    fun i => hsd_sub (equivd i).property
  choose gd hgd using hmemd
  -- The n×n matrix D_{ij} = tr(ρ(gd i) * a_j * e) has entries in E and is invertible!
  have hD_E : ∀ i j : Fin n, ∃ t : E,
      Matrix.trace ((ρ (gd i) : Matrix (Fin n) (Fin n) L) * (a j).val * e) = algebraMap E L t := by
    intro i j
    exact trace_mem_range_of_mem_repAlgebra ρ htr
      ((repAlgebra E ρ).mul_mem ((repAlgebra E ρ).mul_mem (Algebra.subset_adjoin ⟨gd i, rfl⟩) (a j).property) he_mem)
  choose D hD using hD_E
  let Dm : Matrix (Fin n) (Fin n) E := Matrix.of D
  have hD_map : Dm.map (algebraMap E L) = Matrix.of fun i j => (equivd i).val j := by
    ext i j
    simp only [Dm, Matrix.map_apply, Matrix.of_apply, ← hD i j, ← hgd i, htr_ae, Matrix.mulVec_mulVec]
  have hD_det : IsUnit Dm.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hL : (Dm.map (algebraMap E L)).det = 0 := by rw [det_map_eq, h0, map_zero]
    have hli_d : LinearIndependent L (Dm.map (algebraMap E L)) := by
      rw [hD_map]
      exact hsd_li.comp equivd equivd.injective
    exact (isUnit_det_of_li_rows _ hli_d).ne_zero hL
  -- Now for any g : G, Q⁻¹ * ρ(g) * Q has entries in E!
  have hconj_E : ∀ g : G, ∃ M : Matrix (Fin n) (Fin n) E,
      (Qu⁻¹ : Matrix (Fin n) (Fin n) L) * (ρ g : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) =
        M.map (algebraMap E L) := by
    intro g
    let C : Matrix (Fin n) (Fin n) L :=
      (Qu⁻¹ : Matrix (Fin n) (Fin n) L) * (ρ g : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L)
    have hR_E : ∀ i j : Fin n, ∃ t : E,
        Matrix.trace ((ρ (gd i) : Matrix (Fin n) (Fin n) L) * (ρ g : Matrix (Fin n) (Fin n) L) * (a j).val * e) =
          algebraMap E L t := by
      intro i j
      exact trace_mem_range_of_mem_repAlgebra ρ htr
        ((repAlgebra E ρ).mul_mem
          ((repAlgebra E ρ).mul_mem
            ((repAlgebra E ρ).mul_mem (Algebra.subset_adjoin ⟨gd i, rfl⟩) (Algebra.subset_adjoin ⟨g, rfl⟩))
            (a j).property) he_mem)
    choose R hR using hR_E
    let Rm : Matrix (Fin n) (Fin n) E := Matrix.of R
    refine ⟨Dm⁻¹ * Rm, ?_⟩
    have hDC : Dm.map (algebraMap E L) * C = Rm.map (algebraMap E L) := by
      ext i j
      have hQC : (ρ g : Matrix (Fin n) (Fin n) L) * Q = Q * C := by
        simp [C, Qu, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_det]
      have hcol : ((ρ g : Matrix (Fin n) (Fin n) L) * (a j).val).mulVec u =
          ∑ k, C k j • ((a k).val.mulVec u) := by
        rw [← Matrix.mulVec_mulVec]
        ext r
        have hr := congrFun (congrFun hQC r) j
        simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        rw [hr]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [Dm, Rm, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, ← hR i j, htr_ae]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← hD i k, htr_ae, ← Matrix.mulVec_mulVec]
      ring
    have hD_unitL : IsUnit (Dm.map (algebraMap E L)).det := by
      have hdm : (Dm.map (algebraMap E L)).det = algebraMap E L Dm.det :=
        ((algebraMap E L).map_det Dm).symm
      rw [hdm]; exact hD_det.map (algebraMap E L)
    have hC_eq : C = (Dm.map (algebraMap E L))⁻¹ * Rm.map (algebraMap E L) := by
      rw [← hDC, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD_unitL, Matrix.one_mul]
    change C = _
    rw [hC_eq]
    have hmap_mul : (Dm⁻¹ * Rm).map (algebraMap E L) =
        Dm⁻¹.map (algebraMap E L) * Rm.map (algebraMap E L) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hmap_inv : Dm⁻¹.map (algebraMap E L) = (Dm.map (algebraMap E L))⁻¹ := by
      symm
      apply Matrix.inv_eq_left_inv
      have : Dm⁻¹.map (algebraMap E L) * Dm.map (algebraMap E L) = (Dm⁻¹ * Dm).map (algebraMap E L) := by
        ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
      rw [this, Matrix.nonsing_inv_mul Dm hD_det]
      ext i j; simp [Matrix.one_apply, apply_ite]
    rw [hmap_mul, hmap_inv]
  refine ⟨Qu⁻¹, fun g => ?_⟩
  rcases hconj_E g with ⟨Mg, hMg⟩
  rcases hconj_E g⁻¹ with ⟨Mginv, hMginv⟩
  have hmap_inj : ∀ {A B : Matrix (Fin n) (Fin n) E},
      A.map (algebraMap E L) = B.map (algebraMap E L) → A = B := fun h => by
    ext i j; exact RingHom.injective (algebraMap E L) (congrFun (congrFun h i) j)
  have h1 : Mg * Mginv = 1 := by
    apply hmap_inj
    have hmap : (Mg * Mginv).map (algebraMap E L) = Mg.map (algebraMap E L) * Mginv.map (algebraMap E L) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap, ← hMg, ← hMginv]
    simp only [Matrix.mul_assoc]
    have : (Qu : Matrix (Fin n) (Fin n) L) * ((Qu⁻¹ : Matrix (Fin n) (Fin n) L) *
        ((ρ g⁻¹ : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L))) =
        (ρ g⁻¹ : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) := by
      rw [← Matrix.mul_assoc (Qu : Matrix (Fin n) (Fin n) L)]
      simp [Qu, Matrix.mul_nonsing_inv _ hQ_det]
    rw [this, ← Matrix.mul_assoc (ρ g : Matrix (Fin n) (Fin n) L), ← Units.val_mul, ← map_mul,
      mul_inv_cancel, map_one, Units.val_one, Matrix.one_mul,
      show (Qu⁻¹ : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) = 1 from by
        simp [Qu, Matrix.nonsing_inv_mul _ hQ_det]]
    ext i j; simp [Matrix.one_apply, apply_ite]
  have h2 : Mginv * Mg = 1 := by
    apply hmap_inj
    have hmap : (Mginv * Mg).map (algebraMap E L) = Mginv.map (algebraMap E L) * Mg.map (algebraMap E L) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap, ← hMg, ← hMginv]
    simp only [Matrix.mul_assoc]
    have : (Qu : Matrix (Fin n) (Fin n) L) * ((Qu⁻¹ : Matrix (Fin n) (Fin n) L) *
        ((ρ g : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L))) =
        (ρ g : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) := by
      rw [← Matrix.mul_assoc (Qu : Matrix (Fin n) (Fin n) L)]
      simp [Qu, Matrix.mul_nonsing_inv _ hQ_det]
    rw [this, ← Matrix.mul_assoc (ρ g⁻¹ : Matrix (Fin n) (Fin n) L), ← Units.val_mul, ← map_mul,
      inv_mul_cancel, map_one, Units.val_one, Matrix.one_mul,
      show (Qu⁻¹ : Matrix (Fin n) (Fin n) L) * (Qu : Matrix (Fin n) (Fin n) L) = 1 from by
        simp [Qu, Matrix.nonsing_inv_mul _ hQ_det]]
    ext i j; simp [Matrix.one_apply, apply_ite]
  exact ⟨{ val := Mg, inv := Mginv, val_inv := h1, inv_val := h2 }, by simpa using hMg⟩

-- =========================================================================
-- Helper 5: Part 2b (2x2 idempotent of trace 1 is rank-1)
-- =========================================================================

private lemma isRankOneIdempotent_of_sq_eq_self_trace_one {L : Type} [Field L]
    (e : Matrix (Fin 2) (Fin 2) L) (he2 : e * e = e) (htr : Matrix.trace e = 1) :
    IsRankOneIdempotent e := by
  refine ⟨he2, ?_⟩
  have htr' : e 0 0 + e 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h00 : e 0 0 * e 0 0 + e 0 1 * e 1 0 = e 0 0 := by
    have := congrFun (congrFun he2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : e 0 0 * e 0 1 + e 0 1 * e 1 1 = e 0 1 := by
    have := congrFun (congrFun he2 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : e 1 0 * e 0 0 + e 1 1 * e 1 0 = e 1 0 := by
    have := congrFun (congrFun he2 1) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : e 1 0 * e 0 1 + e 1 1 * e 1 1 = e 1 1 := by
    have := congrFun (congrFun he2 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet : e 0 0 * e 1 1 = e 0 1 * e 1 0 := by
    have h1 : e 0 0 * (1 - e 0 0) = e 0 1 * e 1 0 := by linear_combination -h00
    rw [show 1 - e 0 0 = e 1 1 by linear_combination -htr'] at h1
    exact h1
  by_cases ha : e 0 0 ≠ 0
  · refine ⟨fun i => e i 0, fun j => (e 0 0)⁻¹ * e 0 j, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two]
      field_simp [ha]
      linear_combination h00
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
      · field_simp [ha]
      · field_simp [ha]
      · field_simp [ha]
      · field_simp [ha]; linear_combination hdet
  · push_neg at ha
    have hd : e 1 1 = 1 := by linear_combination htr' - ha
    refine ⟨fun i => e i 1, fun j => e 1 j, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two]
      rw [hd] at h11 ⊢; linear_combination h11
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
      · rw [ha] at hdet ⊢; linear_combination hdet
      · rw [hd]; ring
      · rw [hd]; ring
      · rw [hd]; ring

private lemma part2b {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L) (h2 : (2 : E) ≠ 0)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (c : G) (hc2 : ρ c * ρ c = 1) (hctr : Matrix.trace (ρ c : Matrix (Fin 2) (Fin 2) L) = 0) :
    IsConjugableInto E ρ := by
  let halfE : E := (2 : E)⁻¹
  let e : Matrix (Fin 2) (Fin 2) L := halfE • ((1 : Matrix (Fin 2) (Fin 2) L) + (ρ c : Matrix (Fin 2) (Fin 2) L))
  have he_mem : e ∈ repAlgebra E ρ :=
    (repAlgebra E ρ).smul_mem ((repAlgebra E ρ).add_mem (repAlgebra E ρ).one_mem (Algebra.subset_adjoin ⟨c, rfl⟩)) halfE
  have h2L : (2 : L) ≠ 0 := by
    have : algebraMap E L (2 : E) = (2 : L) := map_ofNat (algebraMap E L) 2
    rw [← this]
    exact fun h => h2 (RingHom.injective (algebraMap E L) (by simpa using h))
  have hhalfL : algebraMap E L halfE = (2 : L)⁻¹ := by simp [halfE, map_ofNat]
  have hc2M : (ρ c : Matrix (Fin 2) (Fin 2) L) * (ρ c : Matrix (Fin 2) (Fin 2) L) = 1 := by
    have := congrArg Units.val hc2; simpa using this
  have hsmul : ∀ X : Matrix (Fin 2) (Fin 2) L, halfE • X = (2 : L)⁻¹ • X := fun X => by
    ext i j; simp [Matrix.smul_apply, Algebra.smul_def, hhalfL]
  have he2 : e * e = e := by
    simp only [e, hsmul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hc2M]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [h2L]; ring
  have hetr : Matrix.trace e = 1 := by
    simp only [e, hsmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      hctr, add_zero, smul_eq_mul, Nat.cast_ofNat]
    exact inv_mul_cancel₀ h2L
  exact isConjugableInto_of_rankOneIdempotent ρ hirr htr e he_mem
    (isRankOneIdempotent_of_sq_eq_self_trace_one e he2 hetr)

-- =========================================================================
-- Helper 6: Part 3 (Quaternion conic criterion)
-- =========================================================================

private lemma part3a {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L) (a b : E)
    (h2 : (2 : E) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (I J : repAlgebra E ρ)
    (hI2 : I * I = algebraMap E (repAlgebra E ρ) a)
    (hJ2 : J * J = algebraMap E (repAlgebra E ρ) b)
    (hIJ : I * J = -(J * I)) :
    IsConjugableInto E ρ ↔ ∃ x y : E, a * x ^ 2 + b * y ^ 2 = 1 := by
  have h2L : (2 : L) ≠ 0 := by
    have : algebraMap E L (2 : E) = (2 : L) := map_ofNat (algebraMap E L) 2
    rw [← this]; exact fun h => h2 (RingHom.injective (algebraMap E L) (by simpa using h))
  have haL : algebraMap E L a ≠ 0 := fun h => ha (RingHom.injective (algebraMap E L) (by simpa using h))
  have hbL : algebraMap E L b ≠ 0 := fun h => hb (RingHom.injective (algebraMap E L) (by simpa using h))
  constructor
  · intro hconj
    obtain ⟨φ⟩ := algEquiv_of_isConjugableInto ρ hirr hconj
    let I' : Matrix (Fin 2) (Fin 2) E := φ I
    let J' : Matrix (Fin 2) (Fin 2) E := φ J
    have hI'2 : I' * I' = a • (1 : Matrix (Fin 2) (Fin 2) E) := by
      have := congrArg φ hI2
      simpa [I', Algebra.algebraMap_eq_smul_one] using this
    have hJ'2 : J' * J' = b • (1 : Matrix (Fin 2) (Fin 2) E) := by
      have := congrArg φ hJ2
      simpa [J', Algebra.algebraMap_eq_smul_one] using this
    have hI'J' : I' * J' = -(J' * I') := by
      have := congrArg φ hIJ; simpa [I', J'] using this
    -- tr(I') = 0 since I' * J' = - J' * I' and J' is invertible (J'² = b • 1)
    have htrI' : Matrix.trace I' = 0 := by
      have h1 : b * Matrix.trace I' = Matrix.trace (I' * (J' * J')) := by
        rw [hJ'2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have h2' : Matrix.trace (I' * (J' * J')) = -Matrix.trace (I' * (J' * J')) := by
        calc Matrix.trace (I' * (J' * J')) = Matrix.trace ((I' * J') * J') := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (-(J' * I') * J') := by rw [hI'J']
          _ = -Matrix.trace (J' * (I' * J')) := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -Matrix.trace ((I' * J') * J') := by rw [Matrix.trace_mul_comm]
          _ = -Matrix.trace (I' * (J' * J')) := by rw [Matrix.mul_assoc]
      have h3 : (2 : E) * (b * Matrix.trace I') = 0 := by linear_combination 2 * h1 + h2'
      rcases mul_eq_zero.mp h3 with h20 | hbt0
      · exact absurd h20 h2
      · exact (mul_eq_zero.mp hbt0).resolve_left hb
    -- Now in M_2(E): I' = [[p, q], [r, -p]] with p² + q*r = a.
    -- If p = 0 and q = 0 then a = 0, contradiction!
    -- Even simpler: pick any v ∈ E² with v ≠ 0.
    -- If I' v = λ v (eigenvector), then λ² = a, so a * (1/λ)² + b * 0² = 1!
    -- Otherwise {v, I' v} is a basis of E² in which I' = [[0, a], [1, 0]]!
    -- In that basis, J' = [[u, -a*w], [w, -u]] with u² - a*w² = b.
    -- Wait: we don't even need to change basis!
    -- Just use the matrix entries of I' and J' directly:
    -- Let p = I' 0 0, q = I' 0 1, r = I' 1 0, so I' 1 1 = -p and p² + q*r = a.
    -- Case 1: q = 0 => p² = a => x = p⁻¹, y = 0 gives a * x² + b * y² = 1!
    -- Case 2: q ≠ 0 => let P = [[1, p], [0, q]] (invertible since q ≠ 0)...
    -- Actually, we can just write down the explicit formula for (x, y) in terms of I', J'!
    -- Let's check: in M_2(E), consider the matrix K = J' = [[u, v], [w, z]].
    -- We have I'² = a, J'² = b, I' J' = - J' I'.
    -- Note that (I' + p_0) ... wait: if q ≠ 0, then in basis {e_0, I' e_0} = {e_0, p e_0 + r e_1}:
    -- If r = 0 then p² = a, so x = p⁻¹, y = 0 works!
    -- If r ≠ 0, let P = [[1, p], [0, r]], det P = r ≠ 0, and P⁻¹ I' P = [[0, a], [1, 0]]!
    -- Let J'' = P⁻¹ J' P = [[u, v], [w, z]].
    -- From [[0, a], [1, 0]] * J'' = - J'' * [[0, a], [1, 0]]:
    --   [[a w, a z], [u, v]] = [[-v, -a u], [-z, -a w]]
    -- So z = -u and v = -a w!
    -- And J''² = (u² - a w²) • 1 = b • 1, so u² - a w² = b!
    -- If u ≠ 0: a * (w / u)² + b * (1 / u)² = (a w² + b) / u² = u² / u² = 1!
    -- If u = 0: -a w² = b (so w ≠ 0), hence a x² + b y² = a (x² - (w y)²).
    --   Take x = (1 + a⁻¹) / 2 and y = (1 - a⁻¹) / (2 * w)!
    --   Then x² - (w y)² = (x - w y)(x + w y) = a⁻¹ * 1 = a⁻¹, so a(x² - (w y)²) = 1!
    have htr_eq : I' 0 0 + I' 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrI'
    have hI00 : I' 0 0 * I' 0 0 + I' 0 1 * I' 1 0 = a := by
      have := congrFun (congrFun hI'2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    by_cases hr : I' 1 0 = 0
    · have hp2 : I' 0 0 * I' 0 0 = a := by linear_combination hI00 - I' 0 1 * hr
      have hp_ne : I' 0 0 ≠ 0 := fun h => ha (by rw [← hp2, h, zero_mul])
      refine ⟨(I' 0 0)⁻¹, 0, ?_⟩
      field_simp [hp_ne]; linear_combination -hp2
    · let P : Matrix (Fin 2) (Fin 2) E := ![![1, I' 0 0], ![0, I' 1 0]]
      let Pinv : Matrix (Fin 2) (Fin 2) E := ![![1, -I' 0 0 * (I' 1 0)⁻¹], ![0, (I' 1 0)⁻¹]]
      have hPPinv : P * Pinv = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [P, Pinv] <;> field_simp [hr] <;> ring
      have hPinvP : Pinv * P = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [P, Pinv] <;> field_simp [hr] <;> ring
      let I'' : Matrix (Fin 2) (Fin 2) E := Pinv * I' * P
      let J'' : Matrix (Fin 2) (Fin 2) E := Pinv * J' * P
      have hI'' : I'' = ![![0, a], ![1, 0]] := by
        ext i j
        dsimp only [I'']
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [P, Pinv]
        · field_simp [hr]; ring
        · field_simp [hr]; linear_combination hI00 - I' 0 0 * htr_eq
        · field_simp [hr]
        · field_simp [hr]; linear_combination htr_eq
      have hJ''2 : J'' * J'' = b • (1 : Matrix (Fin 2) (Fin 2) E) := by
        calc J'' * J'' = Pinv * J' * (P * Pinv) * J' * P := by simp [J'', Matrix.mul_assoc]
          _ = Pinv * (J' * J') * P := by rw [hPPinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = b • (Pinv * P) := by rw [hJ'2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = b • 1 := by rw [hPinvP]
      have hIJ'' : I'' * J'' = -(J'' * I'') := by
        calc I'' * J'' = Pinv * (I' * J') * P := by
              simp only [I'', J'', Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P, hPPinv, Matrix.one_mul]
          _ = Pinv * (-(J' * I')) * P := by rw [hI'J']
          _ = -(J'' * I'') := by
              simp only [I'', J'', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P, hPPinv, Matrix.one_mul]
      have h00 := congrFun (congrFun hIJ'' 0) 0
      rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hI''] at h00
      simp at h00
      have hJ00 : J'' 0 0 * J'' 0 0 + J'' 0 1 * J'' 1 0 = b := by
        have := congrFun (congrFun hJ''2 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have huw : J'' 0 0 ^ 2 - a * J'' 1 0 ^ 2 = b := by
        linear_combination hJ00 - J'' 1 0 * h00
      by_cases hu : J'' 0 0 ≠ 0
      · refine ⟨J'' 1 0 / J'' 0 0, (J'' 0 0)⁻¹, ?_⟩
        field_simp [hu]
        linear_combination -huw
      · push_neg at hu
        have hw_ne : J'' 1 0 ≠ 0 := by
          intro hw0
          have : b = 0 := by linear_combination -huw + (J'' 0 0 + 0) * hu - a * (J'' 1 0 + 0) * hw0
          exact hb this
        have hbw : b = -(a * J'' 1 0 ^ 2) := by linear_combination -huw + J'' 0 0 * hu
        refine ⟨(1 + a⁻¹) / 2, (1 - a⁻¹) / (2 * J'' 1 0), ?_⟩
        rw [hbw]
        field_simp [h2, ha, hw_ne]
        ring
  · rintro ⟨x, y, hxy⟩
    -- Build c = x • I + y • J ∈ repAlgebra E ρ; then c² = 1 and tr(c) = 0, so e = (1/2)(1 + c) is rank-1!
    let c : repAlgebra E ρ := x • I + y • J
    have hc2 : c * c = 1 := by
      have h1 : c * c = (x * x) • (I * I) + (x * y) • (I * J + J * I) + (y * y) • (J * J) := by
        simp only [c, mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
        abel_nf
        rw [mul_comm y x]
        abel
      rw [h1, hI2, hJ2, hIJ, neg_add_cancel, smul_zero, add_zero]
      have h2' : (x * x) • algebraMap E (repAlgebra E ρ) a + (y * y) • algebraMap E (repAlgebra E ρ) b =
          algebraMap E (repAlgebra E ρ) (a * x ^ 2 + b * y ^ 2) := by
        simp only [Algebra.smul_def, ← map_mul, ← map_add, pow_two]; congr 1; ring
      rw [h2', hxy, map_one]
    have htrI : Matrix.trace I.val = 0 := by
      have hI'J' : I.val * J.val = -(J.val * I.val) := congrArg Subtype.val hIJ
      have hJ'2 : J.val * J.val = (algebraMap E L b) • (1 : Matrix (Fin 2) (Fin 2) L) := by
        have := congrArg Subtype.val hJ2
        simpa [Algebra.algebraMap_eq_smul_one] using this
      have h1 : algebraMap E L b * Matrix.trace I.val = Matrix.trace (I.val * (J.val * J.val)) := by
        rw [hJ'2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have h2' : Matrix.trace (I.val * (J.val * J.val)) = -Matrix.trace (I.val * (J.val * J.val)) := by
        calc Matrix.trace (I.val * (J.val * J.val)) = Matrix.trace ((I.val * J.val) * J.val) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (-(J.val * I.val) * J.val) := by rw [hI'J']
          _ = -Matrix.trace (J.val * (I.val * J.val)) := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -Matrix.trace ((I.val * J.val) * J.val) := by rw [Matrix.trace_mul_comm]
          _ = -Matrix.trace (I.val * (J.val * J.val)) := by rw [Matrix.mul_assoc]
      have h3 : (2 : L) * (algebraMap E L b * Matrix.trace I.val) = 0 := by linear_combination 2 * h1 + h2'
      rcases mul_eq_zero.mp h3 with h20 | hbt0
      · exact absurd h20 h2L
      · exact (mul_eq_zero.mp hbt0).resolve_left hbL
    have htrJ : Matrix.trace J.val = 0 := by
      have hI'J' : J.val * I.val = -(I.val * J.val) := by
        have := congrArg Subtype.val hIJ
        rw [Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_mul] at this
        exact neg_eq_iff_eq_neg.mp this.symm
      have hI'2 : I.val * I.val = (algebraMap E L a) • (1 : Matrix (Fin 2) (Fin 2) L) := by
        have := congrArg Subtype.val hI2
        simpa [Algebra.algebraMap_eq_smul_one] using this
      have h1 : algebraMap E L a * Matrix.trace J.val = Matrix.trace (J.val * (I.val * I.val)) := by
        rw [hI'2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have h2' : Matrix.trace (J.val * (I.val * I.val)) = -Matrix.trace (J.val * (I.val * I.val)) := by
        calc Matrix.trace (J.val * (I.val * I.val)) = Matrix.trace ((J.val * I.val) * I.val) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (-(I.val * J.val) * I.val) := by rw [hI'J']
          _ = -Matrix.trace (I.val * (J.val * I.val)) := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -Matrix.trace ((J.val * I.val) * I.val) := by rw [Matrix.trace_mul_comm]
          _ = -Matrix.trace (J.val * (I.val * I.val)) := by rw [Matrix.mul_assoc]
      have h3 : (2 : L) * (algebraMap E L a * Matrix.trace J.val) = 0 := by linear_combination 2 * h1 + h2'
      rcases mul_eq_zero.mp h3 with h20 | hat0
      · exact absurd h20 h2L
      · exact (mul_eq_zero.mp hat0).resolve_left haL
    have htrc : Matrix.trace c.val = 0 := by
      change Matrix.trace (x • I.val + y • J.val) = 0
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrI, htrJ, smul_zero, smul_zero, add_zero]
    let halfE : E := (2 : E)⁻¹
    let e : Matrix (Fin 2) (Fin 2) L := halfE • ((1 : Matrix (Fin 2) (Fin 2) L) + c.val)
    have he_mem : e ∈ repAlgebra E ρ :=
      (repAlgebra E ρ).smul_mem ((repAlgebra E ρ).add_mem (repAlgebra E ρ).one_mem c.property) halfE
    have hhalfL : algebraMap E L halfE = (2 : L)⁻¹ := by simp [halfE, map_ofNat]
    have hc2M : c.val * c.val = 1 := congrArg Subtype.val hc2
    have hsmul : ∀ X : Matrix (Fin 2) (Fin 2) L, halfE • X = (2 : L)⁻¹ • X := fun X => by
      ext i j; simp [Matrix.smul_apply, Algebra.smul_def, hhalfL]
    have he2 : e * e = e := by
      simp only [e, hsmul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hc2M]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp [h2L]; ring
    have hetr : Matrix.trace e = 1 := by
      simp only [e, hsmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
        htrc, add_zero, smul_eq_mul, Nat.cast_ofNat]
      exact inv_mul_cancel₀ h2L
    exact isConjugableInto_of_rankOneIdempotent ρ hirr htr e he_mem
      (isRankOneIdempotent_of_sq_eq_self_trace_one e he2 hetr)

-- =========================================================================
-- Helper 7: Part 4 (Q_8 counterexample & ZMod p / ZMod 8)
-- =========================================================================

private lemma q8_absIrred : IsAbsIrred q8Rep := by
  unfold IsAbsIrred
  rw [eq_top_iff]
  intro M _
  let g1 : Matrix (Fin 2) (Fin 2) ℂ := (q8Rep (QuaternionGroup.a 0) : Matrix (Fin 2) (Fin 2) ℂ)
  let gi : Matrix (Fin 2) (Fin 2) ℂ := (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ)
  let gj : Matrix (Fin 2) (Fin 2) ℂ := (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ)
  let gk : Matrix (Fin 2) (Fin 2) ℂ := (q8Rep (QuaternionGroup.xa 1) : Matrix (Fin 2) (Fin 2) ℂ)
  have h1 : g1 ∈ Submodule.span ℂ (Set.range (fun g => (q8Rep g : Matrix (Fin 2) (Fin 2) ℂ))) :=
    Submodule.subset_span ⟨QuaternionGroup.a 0, rfl⟩
  have hi : gi ∈ Submodule.span ℂ (Set.range (fun g => (q8Rep g : Matrix (Fin 2) (Fin 2) ℂ))) :=
    Submodule.subset_span ⟨QuaternionGroup.a 1, rfl⟩
  have hj : gj ∈ Submodule.span ℂ (Set.range (fun g => (q8Rep g : Matrix (Fin 2) (Fin 2) ℂ))) :=
    Submodule.subset_span ⟨QuaternionGroup.xa 0, rfl⟩
  have hk : gk ∈ Submodule.span ℂ (Set.range (fun g => (q8Rep g : Matrix (Fin 2) (Fin 2) ℂ))) :=
    Submodule.subset_span ⟨QuaternionGroup.xa 1, rfl⟩
  have hv1 : (1 : ZMod (2 * 2)).val = 1 := rfl
  have hg1 : g1 = ![![1, 0], ![0, 1]] := by
    change q8Mat (QuaternionGroup.a 0) = _; simp [q8Mat]; rfl
  have hgi : gi = ![![Complex.I, 0], ![0, -Complex.I]] := by
    change q8Mat (QuaternionGroup.a 1) = _; simp [q8Mat, hv1]; rfl
  have hgj : gj = ![![0, -1], ![1, 0]] := by
    change q8Mat (QuaternionGroup.xa 0) = _; simp [q8Mat]; rfl
  have hgk : gk = ![![0, Complex.I], ![Complex.I, 0]] := by
    change q8Mat (QuaternionGroup.xa 1) = _; simp [q8Mat, hv1]; rfl
  have hM : M = ((M 0 0 + M 1 1) / 2) • g1 + ((M 0 0 - M 1 1) / (2 * Complex.I)) • gi +
      ((M 1 0 - M 0 1) / 2) • gj + ((M 1 0 + M 0 1) / (2 * Complex.I)) • gk := by
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hg1, hgi, hgj, hgk]
    fin_cases r <;> fin_cases c <;>
      simp <;>
      field_simp [Complex.I_ne_zero] <;> ring
  rw [hM]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hi))
    (Submodule.smul_mem _ _ hj)) (Submodule.smul_mem _ _ hk)

private lemma q8_hasTraceIn_rat : HasTraceIn ℚ q8Rep := by
  intro g
  cases g with
  | a k =>
    fin_cases k
    · refine ⟨2, ?_⟩
      simp only [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
      change Complex.I ^ 0 + (-Complex.I) ^ 0 = 2; norm_num
    · refine ⟨0, ?_⟩
      simp only [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
      change Complex.I ^ 1 + (-Complex.I) ^ 1 = 0; ring
    · refine ⟨-2, ?_⟩
      simp only [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_ofNat]
      change Complex.I ^ 2 + (-Complex.I) ^ 2 = -2; simp [Complex.I_sq]; norm_num
    · refine ⟨0, ?_⟩
      simp only [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
      change Complex.I ^ 3 + (-Complex.I) ^ 3 = 0; ring
  | xa k =>
    exact ⟨0, by simp [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩

private lemma q8_hasTraceIn_real : HasTraceIn ℝ q8Rep := by
  intro g
  rcases q8_hasTraceIn_rat g with ⟨q, hq⟩
  exact ⟨(q : ℝ), by rw [hq]; simp⟩

private lemma q8_not_conj_real : ¬ IsConjugableInto ℝ q8Rep := by
  let I : repAlgebra ℝ q8Rep := ⟨(q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ),
    Algebra.subset_adjoin ⟨QuaternionGroup.a 1, rfl⟩⟩
  let J : repAlgebra ℝ q8Rep := ⟨(q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ),
    Algebra.subset_adjoin ⟨QuaternionGroup.xa 0, rfl⟩⟩
  have hv1 : (1 : ZMod (2 * 2)).val = 1 := rfl
  have hI2 : I * I = algebraMap ℝ (repAlgebra ℝ q8Rep) (-1) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [I, q8Rep, q8Mat, hv1]
  have hJ2 : J * J = algebraMap ℝ (repAlgebra ℝ q8Rep) (-1) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [J, q8Rep, q8Mat]
  have hIJ : I * J = -(J * I) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_mul]
    ext r c
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [I, J, q8Rep, q8Mat, hv1]
  rw [part3a q8Rep (-1) (-1) (by norm_num) (by norm_num) (by norm_num) q8_absIrred q8_hasTraceIn_real I J hI2 hJ2 hIJ]
  rintro ⟨x, y, hxy⟩
  nlinarith [sq_nonneg x, sq_nonneg y]

private lemma q8_not_conj_rat : ¬ IsConjugableInto ℚ q8Rep := by
  let I : repAlgebra ℚ q8Rep := ⟨(q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ),
    Algebra.subset_adjoin ⟨QuaternionGroup.a 1, rfl⟩⟩
  let J : repAlgebra ℚ q8Rep := ⟨(q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ),
    Algebra.subset_adjoin ⟨QuaternionGroup.xa 0, rfl⟩⟩
  have hv1 : (1 : ZMod (2 * 2)).val = 1 := rfl
  have hI2 : I * I = algebraMap ℚ (repAlgebra ℚ q8Rep) (-1) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [I, q8Rep, q8Mat, hv1]
  have hJ2 : J * J = algebraMap ℚ (repAlgebra ℚ q8Rep) (-1) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [J, q8Rep, q8Mat]
  have hIJ : I * J = -(J * I) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_mul]
    ext r c
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [I, J, q8Rep, q8Mat, hv1]
  rw [part3a q8Rep (-1) (-1) (by norm_num) (by norm_num) (by norm_num) q8_absIrred q8_hasTraceIn_rat I J hI2 hJ2 hIJ]
  rintro ⟨x, y, hxy⟩
  nlinarith [sq_nonneg x, sq_nonneg y]

private lemma zmod_conic_odd_prime (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ x y : ZMod p, (-1) * x ^ 2 + (-1) * y ^ 2 = 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => -1 - y ^ 2)
  have hS_card : p < 2 * S.card := by
    -- Every element of S has at most 2 preimages in ZMod p, and 0 has only 1 preimage!
    have hcard_sum : ∑ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card = p := by
      rw [← Finset.card_biUnion]
      · have : S.biUnion (fun z => Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)) = Finset.univ := by
          ext x; simp [S]
        rw [this, Finset.card_univ, ZMod.card]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
        exact hab (hxa.symm.trans hxb)
    have h0_mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have h0_card : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p))).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p)) = {0} := by
        ext x; simp
      rw [this, Finset.card_singleton]
    have hle2 : ∀ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card ≤ 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) ⊆ {a, -a} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsum_le : ∑ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card ≤
        1 + 2 * (S.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0_mem, h0_card]
      have h1 : ∑ z ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card ≤
          ∑ _z ∈ S.erase 0, 2 :=
        Finset.sum_le_sum fun z hz => hle2 z (Finset.mem_of_mem_erase hz)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0_mem] at h1
      omega
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
    omega
  have hT_card : T.card = S.card := by
    have hTeq : T = S.image (fun z => -1 - z) := by
      ext w; simp [S, T]
    rw [hTeq, Finset.card_image_of_injective]
    intro a b h; linear_combination -h
  have hnot_disj : ¬ Disjoint S T := by
    intro hdisj
    have hle : (S ∪ T).card ≤ p := by
      calc (S ∪ T).card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = p := ZMod.card p
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzS, hzT⟩
  rcases Finset.mem_image.mp hzS with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hzT with ⟨y, _, hy⟩
  refine ⟨x, y, ?_⟩
  linear_combination hy

private lemma zmod8_no_conic : ∀ x y : ZMod 8, (-1) * x ^ 2 + (-1) * y ^ 2 ≠ 1 := by
  decide

end OMA.S_mo_342482.Proof

theorem OMA.solution : type_of% @OMA.S_mo_342482.main :=
  ⟨fun n E L G _ _ _ _ ρ hirr =>
    ⟨OMA.S_mo_342482.Proof.hasTraceIn_of_isConjugableInto ρ,
     fun htr =>
       ⟨OMA.S_mo_342482.Proof.finrank_repAlgebra ρ hirr htr,
        OMA.S_mo_342482.Proof.center_repAlgebra ρ hirr htr,
        ⟨OMA.S_mo_342482.Proof.algEquiv_of_isConjugableInto ρ hirr,
         fun ⟨φ⟩ => OMA.S_mo_342482.Proof.isConjugableInto_of_algEquiv ρ φ⟩⟩⟩,
   ⟨fun n E L G _ _ _ _ ρ hirr htr ⟨e, he_mem, he_rk1⟩ =>
      OMA.S_mo_342482.Proof.isConjugableInto_of_rankOneIdempotent ρ hirr htr e he_mem he_rk1,
    fun E L G _ _ _ _ ρ h2 hirr htr ⟨c, hc2, hctr⟩ =>
      OMA.S_mo_342482.Proof.part2b ρ h2 hirr htr c hc2 hctr,
    fun Λ G _ E L _ _ _ ρ h2 hirr htr ⟨c, hc⟩ => by
      ext l
      simp only [OMA.S_mo_342482.obstructionSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact OMA.S_mo_342482.Proof.part2b (ρ l) (h2 l) (hirr l) (htr l) c (hc l).1 (hc l).2⟩,
   ⟨fun E L G _ _ _ _ ρ a b h2 ha hb hirr htr ⟨I, J, hI2, hJ2, hIJ⟩ =>
      OMA.S_mo_342482.Proof.part3a ρ a b h2 ha hb hirr htr I J hI2 hJ2 hIJ,
    fun Λ G _ E L _ _ _ ρ a b h2 ha hb hirr htr hIJ => by
      have heq : OMA.S_mo_342482.obstructionSet E L ρ =
          {l : Λ | ∀ x y : E l, a l * x ^ 2 + b l * y ^ 2 ≠ 1} := by
        ext l
        rcases hIJ l with ⟨I, J, hI2, hJ2, hIJl⟩
        simp only [OMA.S_mo_342482.obstructionSet, Set.mem_setOf_eq,
          OMA.S_mo_342482.Proof.part3a (ρ l) (a l) (b l) (h2 l) (ha l) (hb l) (hirr l) (htr l) I J hI2 hJ2 hIJl]
        push_neg; rfl
      exact ⟨heq, fun hfin => heq ▸ hfin⟩⟩,
   ⟨OMA.S_mo_342482.Proof.q8_absIrred,
    OMA.S_mo_342482.Proof.q8_hasTraceIn_rat,
    OMA.S_mo_342482.Proof.q8_hasTraceIn_real,
    OMA.S_mo_342482.Proof.q8_not_conj_real,
    OMA.S_mo_342482.Proof.q8_not_conj_rat,
    OMA.S_mo_342482.Proof.zmod_conic_odd_prime,
    OMA.S_mo_342482.Proof.zmod8_no_conic⟩⟩
