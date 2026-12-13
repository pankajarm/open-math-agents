import OMAStatements.S_mo_407995
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct
open OMA.S_mo_407995

theorem x212d_repr_comm {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) (z : V ⊗[ZMod 2] V) (q : ι × ι) :
    (b.tensorProduct b).repr (TensorProduct.comm (ZMod 2) V V z) q =
      (b.tensorProduct b).repr z q.swap := by
  classical
  have h : (Finsupp.lapply q ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ
      (TensorProduct.comm (ZMod 2) V V).toLinearMap) =
      Finsupp.lapply q.swap ∘ₗ (b.tensorProduct b).repr.toLinearMap := by
    refine (b.tensorProduct b).ext fun p => ?_
    obtain ⟨i, j⟩ := p
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Module.Basis.tensorProduct_apply, TensorProduct.comm_tmul, Finsupp.lapply_apply]
    rw [← Module.Basis.tensorProduct_apply, ← Module.Basis.tensorProduct_apply,
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    obtain ⟨k, l⟩ := q
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2]
  exact LinearMap.congr_fun h z

theorem x212d_diag {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) :
    diagSubmodule b = Submodule.span (ZMod 2) ((b.tensorProduct b) '' {p | p.1 = p.2}) := by
  unfold diagSubmodule; congr 1; ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨(i, i), rfl, by simp⟩
  · rintro ⟨⟨i, j⟩, h, rfl⟩; simp only at h; subst h; exact ⟨i, by simp⟩

theorem x212d_off {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (b : Module.Basis ι (ZMod 2) V) :
    offDiagSubmodule b = Submodule.span (ZMod 2) ((b.tensorProduct b) '' {p | p.1 ≠ p.2}) := by
  unfold offDiagSubmodule; congr 1; ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, j, h, rfl⟩; exact ⟨(i, j), h, by simp⟩
  · rintro ⟨⟨i, j⟩, h, rfl⟩; exact ⟨i, j, h, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_407995.main := by
  intro ι V _ _ _ b
  set B := b.tensorProduct b with hB
  set T : V ⊗[ZMod 2] V →ₗ[ZMod 2] V ⊗[ZMod 2] V :=
    LinearMap.id + (TensorProduct.comm (ZMod 2) V V).toLinearMap with hT
  refine ⟨?_, ?_, ?_⟩
  · rw [x212d_diag, x212d_off]
    exact B.linearIndependent.isCompl_span_image B.span_eq isCompl_compl
  · intro x hx
    have : diagSubmodule b ≤ LinearMap.eqLocus (TensorProduct.comm (ZMod 2) V V).toLinearMap
        LinearMap.id := by
      unfold diagSubmodule
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    exact this hx
  · ext x
    simp only [Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hc⟩
      set c := B.repr x with hc_def
      have hdiag : ∀ i, c (i, i) = 0 := by
        intro i
        rw [x212d_off, Module.Basis.mem_span_image] at hx
        by_contra hne
        have := hx (Finsupp.mem_support_iff.mpr hne)
        exact this rfl
      have hsym : ∀ q, c q.swap = c q := by
        intro q
        have := x212d_repr_comm b x q
        rw [hc] at this
        exact this.symm
      set y := B.repr.symm (c.filter (fun p => p.1 < p.2)) with hy
      have hyrepr : B.repr y = c.filter (fun p => p.1 < p.2) := by simp [hy]
      have hymem : y ∈ Submodule.span (ZMod 2) (B '' {p | p.1 < p.2}) := by
        rw [Module.Basis.mem_span_image, hyrepr, Finsupp.support_filter]
        intro p hp
        simp only [Finset.coe_filter] at hp
        exact hp.2
      have hxT : x = T y := by
        apply B.repr.injective
        ext q
        simp only [hT, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_add,
          Finsupp.add_apply]
        rw [x212d_repr_comm, hyrepr, Finsupp.filter_apply, Finsupp.filter_apply]
        rw [← hc_def]
        obtain ⟨k, l⟩ := q
        simp only [Prod.swap_prod_mk]
        rcases lt_trichotomy k l with h | h | h
        · simp [h, not_lt.mpr h.le]
        · subst h; simp [hdiag]
        · have := hsym (l, k)
          simp only [Prod.swap_prod_mk] at this
          simp [h, not_lt.mpr h.le, this]
      rw [hxT]
      have hmap : Submodule.map T (Submodule.span (ZMod 2) (B '' {p | p.1 < p.2})) ≤
          symOffDiagSubmodule b := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨i, j⟩, hij, rfl⟩, rfl⟩
        apply Submodule.subset_span
        refine ⟨i, j, hij, ?_⟩
        simp [hT, hB]
      exact hmap (Submodule.mem_map_of_mem hymem)
    · intro hx
      refine ⟨?_, ?_⟩
      · have : symOffDiagSubmodule b ≤ offDiagSubmodule b := by
          unfold symOffDiagSubmodule
          rw [Submodule.span_le]
          rintro _ ⟨i, j, hij, rfl⟩
          refine add_mem (Submodule.subset_span ⟨i, j, hij.ne, rfl⟩)
            (Submodule.subset_span ⟨j, i, hij.ne', rfl⟩)
        exact this hx
      · have : symOffDiagSubmodule b ≤ LinearMap.eqLocus
            (TensorProduct.comm (ZMod 2) V V).toLinearMap LinearMap.id := by
          unfold symOffDiagSubmodule
          rw [Submodule.span_le]
          rintro _ ⟨i, j, hij, rfl⟩
          simp [add_comm]
        exact this hx
