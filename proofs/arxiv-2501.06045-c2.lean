import OMAStatements.S_arxiv_2501_06045_c2
import Mathlib

namespace Tk
open OMA.S_arxiv_2501_06045_c2 TensorProduct Coalgebra Module

variable {k H C N ι : Type} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup C] [Module k C]
    [Coalgebra k C] [AddCommGroup N] [Module k N]

lemma coord_left (b : Basis ι k C) (s : Finset ι) (u v : ι → N)
    (h : ∑ i ∈ s, b i ⊗ₜ[k] u i = ∑ i ∈ s, b i ⊗ₜ[k] v i) : ∀ i ∈ s, u i = v i := by
  classical
  intro i hi
  have h1 := congrArg (fun t => TensorProduct.lid k N ((b.coord i).rTensor N t)) h
  simpa [map_sum, Finsupp.single_apply, Finset.sum_ite_eq', hi, ite_smul] using h1

lemma coord_right (b : Basis ι k C) (s : Finset ι) (u v : ι → N)
    (h : ∑ i ∈ s, u i ⊗ₜ[k] b i = ∑ i ∈ s, v i ⊗ₜ[k] b i) : ∀ i ∈ s, u i = v i := by
  classical
  intro i hi
  have h1 := congrArg (fun t => TensorProduct.rid k N ((b.coord i).lTensor N t)) h
  simpa [map_sum, Finsupp.single_apply, Finset.sum_ite_eq', hi, ite_smul] using h1

lemma span_left (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (M : LeftComodule k C N) (n : N) :
    n ∈ Submodule.span k {m | ∃ i, M.coact m = b i ⊗ₜ m} := by
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b (M.coact n)
  have h1 := M.coassoc n
  have h2 := M.counit n
  rw [← hc] at h1 h2
  simp only [Finsupp.sum, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, (hb _).comul_eq_tmul_self,
    (hb _).counit_eq_one, TensorProduct.assoc_tmul, TensorProduct.lid_tmul, one_smul] at h1 h2
  have h3 := coord_left b c.support _ _ h1
  rw [← h2]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, (h3 i hi).symm⟩

/-- The right coaction of `C` on `H`. -/
noncomputable def rho (π : H →ₗc[k] C) : H →ₗ[k] H ⊗[k] C := (π.toLinearMap.lTensor H) ∘ₗ comul

lemma rho_coassoc (π : H →ₗc[k] C) (h : H) : TensorProduct.assoc k H C C ((rho π).rTensor C (rho π h)) =
    (comul (R := k) (A := C)).lTensor H (rho π h) := by
  have e1 : (TensorProduct.assoc k H C C).toLinearMap ∘ₗ (rho π).rTensor C ∘ₗ π.toLinearMap.lTensor H =
      ((TensorProduct.map π.toLinearMap π.toLinearMap).lTensor H) ∘ₗ
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (comul (R := k) (A := H)).rTensor H := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, rho,
      LinearEquiv.coe_coe]
    induction comul (R := k) x with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  have e2 : (comul (R := k) (A := C)) ∘ₗ π.toLinearMap =
      (TensorProduct.map π.toLinearMap π.toLinearMap) ∘ₗ comul := π.map_comp_comul.symm
  have h1 := LinearMap.congr_fun e1 (comul (R := k) h)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [Coalgebra.coassoc_apply] at h1
  change TensorProduct.assoc k H C C ((rho π).rTensor C (π.toLinearMap.lTensor H (comul h))) =
    (comul (R := k) (A := C)).lTensor H (π.toLinearMap.lTensor H (comul h))
  rw [h1, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, e2]

lemma rho_counit (π : H →ₗc[k] C) (h : H) :
    TensorProduct.rid k H ((counit (R := k) (A := C)).lTensor H (rho π h)) = h := by
  have e : (counit (R := k) (A := C)) ∘ₗ π.toLinearMap = counit := π.counit_comp
  unfold rho
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, e,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

lemma span_right (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C) (h : H) :
    h ∈ Submodule.span k {m | ∃ i, rho π m = m ⊗ₜ b i} := by
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right b (rho π h)
  have h1 := rho_coassoc π h
  have h2 := rho_counit π h
  rw [← hc] at h1 h2
  simp only [Finsupp.sum, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, (hb _).comul_eq_tmul_self,
    (hb _).counit_eq_one, TensorProduct.rid_tmul, one_smul] at h1 h2
  have h1' : ∑ i ∈ c.support, rho π (c i) ⊗ₜ[k] b i = ∑ i ∈ c.support, (c i ⊗ₜ[k] b i) ⊗ₜ[k] b i := by
    apply (TensorProduct.assoc k H C C).injective
    simpa only [map_sum, TensorProduct.assoc_tmul] using h1
  have h3 := coord_right b c.support _ _ h1'
  rw [← h2]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, h3 i hi⟩

/-- Linear identities on `H ⊗ N` can be checked on homogeneous tensors. -/
lemma hom_ind (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C)
    (M : LeftComodule k C N) (P : Submodule k (H ⊗[k] N))
    (h : ∀ i j h n, rho π h = h ⊗ₜ b i → M.coact n = b j ⊗ₜ n → h ⊗ₜ n ∈ P) : ∀ t, t ∈ P := by
  intro t
  induction t with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | tmul x n =>
    have h1 := span_right b hb π x
    induction h1 using Submodule.span_induction with
    | zero => rw [TensorProduct.zero_tmul]; exact P.zero_mem
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact P.add_mem hx hy
    | smul a x _ hx => rw [← TensorProduct.smul_tmul']; exact P.smul_mem a hx
    | mem x hx =>
      obtain ⟨i, hi⟩ := hx
      have h2 := span_left b hb M n
      induction h2 using Submodule.span_induction with
      | zero => rw [TensorProduct.tmul_zero]; exact P.zero_mem
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact P.add_mem hx hy
      | smul a x _ hx => rw [TensorProduct.tmul_smul]; exact P.smul_mem a hx
      | mem n hn =>
        obtain ⟨j, hj⟩ := hn
        exact h i j x n hi hj

/-- The homogeneous part of degree `b i` of an element of `H`. -/
noncomputable def q (b : Basis ι k C) (π : H →ₗc[k] C) (i : ι) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ (b.coord i).lTensor H ∘ₗ rho π

lemma q_apply [DecidableEq ι] (b : Basis ι k C) (π : H →ₗc[k] C) (i j : ι) (h : H)
    (hh : rho π h = h ⊗ₜ b i) : q b π j h = if i = j then h else 0 := by
  simp [q, hh, Finsupp.single_apply]

noncomputable def Phi (b : Basis ι k C) (π : H →ₗc[k] C) (N : Type) [AddCommGroup N] [Module k N] :
    H ⊗[k] (C ⊗[k] N) →ₗ[k] H ⊗[k] N :=
  ((TensorProduct.lift (b.constr k (q b π)).flip).rTensor N) ∘ₗ (TensorProduct.assoc k H C N).symm.toLinearMap

lemma Phi_apply (b : Basis ι k C) (π : H →ₗc[k] C) (i : ι) (h : H) (n : N) :
    Phi b π N (h ⊗ₜ (b i ⊗ₜ n)) = q b π i h ⊗ₜ n := by
  simp [Phi, Basis.constr_basis]

/-- The projection of `H ⊗ N` onto the cotensor product. -/
noncomputable def E (b : Basis ι k C) (π : H →ₗc[k] C) (M : LeftComodule k C N) :
    H ⊗[k] N →ₗ[k] H ⊗[k] N := Phi b π N ∘ₗ M.coact.lTensor H

lemma E_apply [DecidableEq ι] (b : Basis ι k C) (π : H →ₗc[k] C) (M : LeftComodule k C N) (i j : ι) (h : H) (n : N)
    (hh : rho π h = h ⊗ₜ b i) (hn : M.coact n = b j ⊗ₜ n) :
    E b π M (h ⊗ₜ n) = if i = j then h ⊗ₜ n else 0 := by
  rw [E, LinearMap.comp_apply, LinearMap.lTensor_tmul, hn, Phi_apply, q_apply b π i j h hh]
  split <;> simp

lemma mem_cot (π : H →ₗc[k] C) (M : LeftComodule k C N) (t : H ⊗[k] N) : t ∈ cotensor π M ↔
    TensorProduct.assoc k H C N ((rho π).rTensor N t) = M.coact.lTensor H t := Iff.rfl

lemma homog_mem (b : Basis ι k C) (π : H →ₗc[k] C) (M : LeftComodule k C N) (i : ι) (h : H) (n : N)
    (hh : rho π h = h ⊗ₜ b i) (hn : M.coact n = b i ⊗ₜ n) : h ⊗ₜ n ∈ cotensor π M := by
  rw [mem_cot, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hh, hn, TensorProduct.assoc_tmul]

lemma E_mem (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C)
    (M : LeftComodule k C N) (t : H ⊗[k] N) : E b π M t ∈ cotensor π M := by
  classical
  refine hom_ind b hb π M ((cotensor π M).comap (E b π M)) ?_ t
  intro i j h n hh hn
  rw [Submodule.mem_comap, E_apply b π M i j h n hh hn]
  split
  · next hij => subst hij; exact homog_mem b π M i h n hh hn
  · exact Submodule.zero_mem _

lemma E_fix (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C)
    (M : LeftComodule k C N) (t : H ⊗[k] N) (ht : t ∈ cotensor π M) : E b π M t = t := by
  classical
  rw [mem_cot] at ht
  rw [E, LinearMap.comp_apply, ← ht]
  refine hom_ind b hb π M (LinearMap.eqLocus (Phi b π N ∘ₗ (TensorProduct.assoc k H C N).toLinearMap ∘ₗ
    (rho π).rTensor N) LinearMap.id) ?_ t
  intro i j h n hh _
  rw [LinearMap.mem_eqLocus]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hh, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, Phi_apply, LinearMap.id_apply]
  rw [q_apply b π i i h hh, if_pos rfl]

lemma E_nat (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C) {N' : Type}
    [AddCommGroup N'] [Module k N'] (M : LeftComodule k C N) (M' : LeftComodule k C N') (f : N →ₗ[k] N')
    (hf : ∀ n, M'.coact (f n) = f.lTensor C (M.coact n)) (t : H ⊗[k] N) :
    f.lTensor H (E b π M t) = E b π M' (f.lTensor H t) := by
  classical
  refine hom_ind b hb π M (LinearMap.eqLocus (f.lTensor H ∘ₗ E b π M) (E b π M' ∘ₗ f.lTensor H)) ?_ t
  intro i j h n hh hn
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, E_apply b π M i j h n hh hn,
    LinearMap.lTensor_tmul, E_apply b π M' i j h (f n) hh (by rw [hf, hn, LinearMap.lTensor_tmul])]
  split <;> simp

lemma exists_homog (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C)
    (hπ : Function.Surjective π) (i : ι) : ∃ h : H, h ≠ 0 ∧ rho π h = h ⊗ₜ b i := by
  classical
  obtain ⟨x, hx⟩ := hπ (b i)
  by_contra hcon
  push_neg at hcon
  have h1 : ∀ y : H, b.coord i (π y) = 0 := by
    intro y
    have h2 := span_right b hb π y
    induction h2 using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    | mem y hy =>
      obtain ⟨j, hj⟩ := hy
      have h3 : π y = counit (R := k) y • b j := by
        have h4 := congrArg (fun t => TensorProduct.lid k C ((counit (R := k) (A := H)).rTensor C t)) hj
        simp only [rho, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h4
        rw [← h4, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
        simp
      by_cases hij : j = i
      · subst hij
        have h5 : y = 0 := by
          by_contra hy0
          exact hcon y hy0 hj
        rw [h5]; simp
      · rw [h3]; simp [Finsupp.single_apply, hij]
  have h2 := h1 x
  rw [hx] at h2
  simp at h2

theorem ff_basis (b : Basis ι k C) (hb : ∀ i, IsGroupLikeElem k (b i)) (π : H →ₗc[k] C)
    (hπ : Function.Surjective π) : FaithfullyCoflat π := by
  refine ⟨?_, ?_⟩
  · intro N N' _ _ _ _ M M' f hf hs t' ht'
    obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective H hs t'
    exact ⟨E b π M t, E_mem b hb π M t, by rw [E_nat b hb π M M' f hf, E_fix b hb π M' _ ht']⟩
  · intro N _ _ M h0
    by_contra hN
    have h1 : ∃ n : N, n ≠ 0 ∧ ∃ i, M.coact n = b i ⊗ₜ n := by
      by_contra hcon
      push_neg at hcon
      apply hN
      have h2 : ∀ n : N, n = 0 := by
        intro n
        have h3 := span_left b hb M n
        have h4 : Submodule.span k {m | ∃ i, M.coact m = b i ⊗ₜ m} ≤ ⊥ := by
          rw [Submodule.span_le]
          rintro m ⟨i, hi⟩
          by_contra hm
          exact hcon m hm i hi
        exact (Submodule.mem_bot k).1 (h4 h3)
      exact ⟨fun a b => by rw [h2 a, h2 b]⟩
    obtain ⟨n, hn, i, hi⟩ := h1
    obtain ⟨h, hh, hi'⟩ := exists_homog b hb π hπ i
    have h2 := homog_mem b π M i h n hi' hi
    rw [h0, Submodule.mem_bot] at h2
    apply hn
    rw [← Module.forall_dual_apply_eq_zero_iff k n]
    intro φ
    have h3 := congrArg (fun t => TensorProduct.rid k H (φ.lTensor H t)) h2
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h3
    exact (smul_eq_zero.1 h3).resolve_right hh

theorem ff (π : H →ₗc[k] C) (hπ : Function.Surjective π)
    (hC : Submodule.span k {c : C | IsGroupLikeElem k c} = ⊤) : FaithfullyCoflat π := by
  let b : Basis (GroupLike k C) k C := Basis.mk linearIndep_groupLikeVal (by
    rw [← hC]
    exact Submodule.span_mono fun c hc => ⟨⟨c, hc⟩, rfl⟩)
  have hb : ∀ i, IsGroupLikeElem k (b i) := fun i => by
    rw [Basis.mk_apply]; exact i.isGroupLikeElem_val
  exact ff_basis b hb π hπ

end Tk

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045_c2.main := by
  refine ⟨fun k H C _ _ _ _ _ _ π hπ hC => Tk.ff π hπ hC, fun k G C _ _ _ _ _ π hπ => Tk.ff π hπ ?_⟩
  rw [eq_top_iff]
  rintro c -
  obtain ⟨x, rfl⟩ := hπ c
  have hx : x ∈ Submodule.span k (Set.range fun g : G => (MonoidAlgebra.single g 1 : MonoidAlgebra k G)) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | single g a =>
      have : (MonoidAlgebra.single g a : MonoidAlgebra k G) = a • MonoidAlgebra.single g 1 := by simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact Submodule.subset_span ((MonoidAlgebra.isGroupLikeElem_single_one g).map π)
