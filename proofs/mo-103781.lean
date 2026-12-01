import OMAStatements.S_mo_103781
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.LinearAlgebra.TensorProduct.Tower

open scoped TensorProduct

namespace OMA.S_mo_103781

universe uR uS uM uI uN

private noncomputable def coeffMap {R : Type uR} [CommRing R] {M : Type uM}
    {Q : Type*} [AddCommGroup Q] [Module R Q] (m : M) :
    (M →₀ R) ⊗[R] Q →ₗ[R] Q :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun (f : M →₀ R) (q : Q) => f m • q)
      (fun f₁ f₂ q => add_smul (f₁ m) (f₂ m) q)
      (fun r f q => mul_smul r (f m) q)
      (fun f q₁ q₂ => smul_add (f m) q₁ q₂)
      (fun r f q => smul_comm (f m) r q))

@[simp]
private lemma coeffMap_tmul {R : Type uR} [CommRing R] {M : Type uM}
    {Q : Type*} [AddCommGroup Q] [Module R Q] (m : M) (f : M →₀ R) (q : Q) :
    coeffMap m (f ⊗ₜ[R] q) = f m • q := rfl

private lemma coeffMap_lTensor {R : Type uR} [CommRing R] {M : Type uM}
    {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]
    (m : M) (h : Q₁ →ₗ[R] Q₂) (z : (M →₀ R) ⊗[R] Q₁) :
    coeffMap m (LinearMap.lTensor (M →₀ R) h z) = h (coeffMap m z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f q => simp
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem sol_main :
    ∀ (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] [Algebra R S]
      [Module.FaithfullyFlat R S] (M : Type uM) [AddCommGroup M] [Module R M],
      IsMittagLeffler.{uS, max uS uM, uI, max uS uN} S (S ⊗[R] M) →
      IsMittagLeffler.{uR, uM, uI, uN} R M := by
  intro R S _ _ _ _ M _ _ hS ι N _ _
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  let α : (∀ i, N i) →ₗ[R] (∀ i, S ⊗[R] N i) :=
    { toFun := fun f i => (1 : S) ⊗ₜ[R] f i
      map_add' := fun f g => by ext i; simp [TensorProduct.tmul_add]
      map_smul' := fun r f => by ext i; simp [TensorProduct.tmul_smul] }
  let β : M ⊗[R] (∀ i, N i) →ₗ[R] (S ⊗[R] M) ⊗[S] (∀ i, S ⊗[R] N i) :=
    TensorProduct.lift
      (LinearMap.mk₂ R (fun m f => ((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] α f)
        (fun m₁ m₂ f => by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
        (fun r m f => by
          change ((1 : S) ⊗ₜ[R] (r • m)) ⊗ₜ[S] α f = r • (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] α f)
          rw [TensorProduct.tmul_smul]
          exact TensorProduct.smul_tmul' r ((1 : S) ⊗ₜ[R] m) (α f))
        (fun m f₁ f₂ => by simp [TensorProduct.tmul_add])
        (fun r m f => by
          change ((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] α (r • f) = r • (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] α f)
          rw [map_smul, TensorProduct.tmul_smul]))
  have hβ_pi : TensorProduct.piRightHom S S (S ⊗[R] M) (fun i => S ⊗[R] N i) (β x) = 0 := by
    ext i
    let γ : M ⊗[R] N i →ₗ[R] (S ⊗[R] M) ⊗[S] (S ⊗[R] N i) :=
      TensorProduct.lift
        (LinearMap.mk₂ R (fun m n => ((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] n))
          (fun m₁ m₂ n => by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun r m n => by
            change ((1 : S) ⊗ₜ[R] (r • m)) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] n) =
              r • (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] n))
            rw [TensorProduct.tmul_smul]
            exact TensorProduct.smul_tmul' r ((1 : S) ⊗ₜ[R] m) ((1 : S) ⊗ₜ[R] n))
          (fun m n₁ n₂ => by simp [TensorProduct.tmul_add])
          (fun r m n => by
            change ((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (r • n)) =
              r • (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] n))
            rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]))
    have hcomm : ∀ z : M ⊗[R] (∀ j, N j),
        TensorProduct.piRightHom S S (S ⊗[R] M) (fun j => S ⊗[R] N j) (β z) i =
        γ (TensorProduct.piRightHom R R M N z i) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m f => simp [β, γ, α]
      | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
    rw [hcomm x, hx]
    simp
  have hβ0 : β x = 0 := (injective_iff_map_eq_zero _).mp (hS ι (fun i => S ⊗[R] N i)) (β x) hβ_pi
  let cancel : (S ⊗[R] M) ⊗[S] (∀ i, S ⊗[R] N i) →ₗ[R] M ⊗[R] (∀ i, S ⊗[R] N i) :=
    (TensorProduct.comm R (∀ i, S ⊗[R] N i) M).toLinearMap.comp
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange R S S (∀ i, S ⊗[R] N i) M).toLinearMap.restrictScalars R).comp
        ((TensorProduct.comm S (S ⊗[R] M) (∀ i, S ⊗[R] N i)).toLinearMap.restrictScalars R))
  have hlTensor_eq : ∀ z : M ⊗[R] (∀ i, N i),
      LinearMap.lTensor M α z = cancel (β z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m f => simp [cancel, β]
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
  have hαx : LinearMap.lTensor M α x = 0 := by rw [hlTensor_eq x, hβ0, map_zero]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  let G : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hG_surj : Function.Surjective G := fun m => ⟨Finsupp.single m 1, by simp [G]⟩
  let z₀ : (M →₀ R) ⊗[R] (∀ i, N i) := ∑ p ∈ s, (Finsupp.single p.1 1) ⊗ₜ[R] p.2
  have hz₀_G : G.rTensor (∀ i, N i) z₀ = x := by
    rw [hs]
    simp [z₀, G]
  let z₁ : (M →₀ R) ⊗[R] (∀ i, S ⊗[R] N i) := LinearMap.lTensor (M →₀ R) α z₀
  have hz₁_G : G.rTensor (∀ i, S ⊗[R] N i) z₁ = 0 := by
    have hcomm : ∀ z : (M →₀ R) ⊗[R] (∀ i, N i),
        G.rTensor (∀ i, S ⊗[R] N i) (LinearMap.lTensor (M →₀ R) α z) =
        LinearMap.lTensor M α (G.rTensor (∀ i, N i) z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul f g => simp
      | add a b iha ihb => simp [iha, ihb]
    rw [hcomm z₀, hz₀_G, hαx]
  have hex := rTensor_exact (M := ↥(LinearMap.ker G)) (∀ i, S ⊗[R] N i) G.exact_subtype_ker_map hG_surj
  have hz₁_range : z₁ ∈ LinearMap.range ((LinearMap.ker G).subtype.rTensor (∀ i, S ⊗[R] N i)) := by
    rw [← hex.linearMap_ker_eq]
    exact hz₁_G
  obtain ⟨kn, hkn⟩ := hz₁_range
  obtain ⟨t_kn, ht_kn⟩ := TensorProduct.exists_finset kn
  let T : Finset M := s.image Prod.fst ∪ t_kn.biUnion (fun q => (q.1 : M →₀ R).support)
  have hcoeff : ∀ m : M,
      α (coeffMap m z₀) = ∑ q ∈ t_kn, (q.1 : M →₀ R) m • q.2 := by
    intro m
    have h1 := congr_arg (coeffMap m) hkn
    rw [ht_kn, coeffMap_lTensor] at h1
    simpa [z₁] using h1.symm
  have hsolve : ∀ i : ι, ∃ w : t_kn → N i, ∀ m : T,
      coeffMap m.1 z₀ i = ∑ q : t_kn, (q.1.1 : M →₀ R) m.1 • w q := by
    intro i
    let B : (t_kn → N i) →ₗ[R] (T → N i) :=
      { toFun := fun w m => ∑ q : t_kn, (q.1.1 : M →₀ R) m.1 • w q
        map_add' := fun w₁ w₂ => by ext m; simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          ext m; dsimp; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun q _ => smul_comm ((q.1.1 : M →₀ R) m.1) r (w q) }
    let Q := (T → N i) ⧸ LinearMap.range B
    let v₀ : T → N i := fun m => coeffMap m.1 z₀ i
    let ψ : (T → S ⊗[R] N i) →ₗ[R] S ⊗[R] Q :=
      { toFun := fun g => ∑ m : T,
          LinearMap.lTensor S ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m)) (g m)
        map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
        map_smul' := fun r g => by simp [Finset.smul_sum] }
    have hψ_lhs : ψ (fun m => (1 : S) ⊗ₜ[R] v₀ m) = (1 : S) ⊗ₜ[R] (LinearMap.range B).mkQ v₀ := by
      have hv : ∑ m : T, LinearMap.single R (fun _ : T => N i) m (v₀ m) = v₀ := by
        ext m
        simp [LinearMap.single_apply]
      calc ψ (fun m => (1 : S) ⊗ₜ[R] v₀ m)
          = ∑ m : T, (1 : S) ⊗ₜ[R] (LinearMap.range B).mkQ (LinearMap.single R (fun _ : T => N i) m (v₀ m)) := by
            simp [ψ]
        _ = (1 : S) ⊗ₜ[R] (LinearMap.range B).mkQ (∑ m : T, LinearMap.single R (fun _ : T => N i) m (v₀ m)) := by
            rw [map_sum, TensorProduct.tmul_sum]
        _ = (1 : S) ⊗ₜ[R] (LinearMap.range B).mkQ v₀ := by rw [hv]
    have hψ_rhs : ψ (fun m => (1 : S) ⊗ₜ[R] v₀ m) = 0 := by
      have hcoord : ∀ m : T, (1 : S) ⊗ₜ[R] v₀ m =
          ∑ q : t_kn, (q.1.1 : M →₀ R) m.1 • (q.1.2 i) := by
        intro m
        have hm := congr_fun (hcoeff m.1) i
        rw [Finset.univ_eq_attach, Finset.sum_attach t_kn (fun q => (q.1 : M →₀ R) m.1 • q.2 i)]
        simpa [α, v₀, Finset.sum_apply] using hm
      have hrewrite : ψ (fun m => (1 : S) ⊗ₜ[R] v₀ m) =
          ∑ q : t_kn, ∑ m : T, (q.1.1 : M →₀ R) m.1 •
            LinearMap.lTensor S ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m)) (q.1.2 i) := by
        calc ψ (fun m => (1 : S) ⊗ₜ[R] v₀ m)
            = ∑ m : T, LinearMap.lTensor S ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m))
                (∑ q : t_kn, (q.1.1 : M →₀ R) m.1 • (q.1.2 i)) :=
              Finset.sum_congr rfl fun m _ => congr_arg _ (hcoord m)
          _ = ∑ m : T, ∑ q : t_kn, (q.1.1 : M →₀ R) m.1 •
                LinearMap.lTensor S ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m)) (q.1.2 i) :=
              Finset.sum_congr rfl fun m _ => by
                rw [map_sum]
                exact Finset.sum_congr rfl fun q _ => map_smul _ _ _
          _ = _ := Finset.sum_comm
      rw [hrewrite]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hmap_zero : (∑ m : T, (q.1.1 : M →₀ R) m.1 •
          ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m))) = 0 := by
        ext n
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.zero_apply]
        simp_rw [← map_smul]
        rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨Pi.single q n, ?_⟩
        ext m
        simp [B, Pi.single_apply, LinearMap.single_apply]
      have hlin : ∀ u : S ⊗[R] N i,
          ∑ m : T, (q.1.1 : M →₀ R) m.1 •
            LinearMap.lTensor S ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m)) u =
          LinearMap.lTensor S (∑ m : T, (q.1.1 : M →₀ R) m.1 •
            ((LinearMap.range B).mkQ.comp (LinearMap.single R (fun _ : T => N i) m))) u := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul s' n => simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
        | add u₁ u₂ ih₁ ih₂ =>
          simp only [map_add, smul_add, Finset.sum_add_distrib]
          rw [ih₁, ih₂]
      rw [hlin, hmap_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]
    have hq0 : (1 : S) ⊗ₜ[R] (LinearMap.range B).mkQ v₀ = 0 := hψ_lhs.symm.trans hψ_rhs
    have hv0_mkQ : (LinearMap.range B).mkQ v₀ = 0 :=
      (Module.FaithfullyFlat.one_tmul_eq_zero_iff R Q ((LinearMap.range B).mkQ v₀)).mp hq0
    have hv0_mem : v₀ ∈ LinearMap.range B := (Submodule.Quotient.mk_eq_zero _).mp hv0_mkQ
    obtain ⟨w, hw⟩ := hv0_mem
    exact ⟨w, fun m => (congr_fun hw m).symm⟩
  choose W hW using hsolve
  have hx_eq : x = ∑ m ∈ T, m ⊗ₜ[R] coeffMap m z₀ := by
    have hterm : ∀ p ∈ s, ∑ m ∈ T, m ⊗ₜ[R] (Finsupp.single p.1 (1 : R) m • p.2) = p.1 ⊗ₜ[R] p.2 := by
      intro p hp
      have hpT : p.1 ∈ T := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro b _ hb
        rw [Finsupp.single_eq_of_ne hb, zero_smul, TensorProduct.tmul_zero]
      · intro hnot; exact (hnot hpT).elim
    calc x = ∑ p ∈ s, p.1 ⊗ₜ[R] p.2 := hs
      _ = ∑ p ∈ s, ∑ m ∈ T, m ⊗ₜ[R] (Finsupp.single p.1 (1 : R) m • p.2) :=
          Finset.sum_congr rfl fun p hp => (hterm p hp).symm
      _ = ∑ m ∈ T, ∑ p ∈ s, m ⊗ₜ[R] (Finsupp.single p.1 (1 : R) m • p.2) := Finset.sum_comm
      _ = ∑ m ∈ T, m ⊗ₜ[R] coeffMap m z₀ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [z₀, TensorProduct.tmul_sum]
  rw [hx_eq]
  have hW_eq : ∀ m : T, coeffMap m.1 z₀ = ∑ q : t_kn, (q.1.1 : M →₀ R) m.1 • (fun i => W i q) := by
    intro m
    ext i
    simpa [Finset.sum_apply] using hW i m
  rw [← Finset.sum_attach T (fun m => m ⊗ₜ[R] coeffMap m z₀)]
  conv_lhs =>
    arg 2; ext m
    rw [hW_eq m, TensorProduct.tmul_sum]
  simp_rw [← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← TensorProduct.sum_tmul]
  have hker : ∑ a ∈ T.attach, (q.1.1 : M →₀ R) a.1 • a.1 = 0 := by
    have hsub : (q.1.1 : M →₀ R).support ⊆ T :=
      (Finset.subset_biUnion_of_mem (fun r : ↥(LinearMap.ker G) × (∀ i, S ⊗[R] N i) => (r.1 : M →₀ R).support) q.2).trans
        Finset.subset_union_right
    have hG0 : (q.1.1 : M →₀ R).sum (fun m r => r • m) = 0 := by
      have hmem : Finsupp.linearCombination R (id : M → M) (q.1.1 : M →₀ R) = 0 :=
        LinearMap.mem_ker.mp q.1.1.2
      rw [Finsupp.linearCombination_apply] at hmem
      exact hmem
    rw [Finset.sum_attach T (fun m => (q.1.1 : M →₀ R) m • m)]
    rw [← Finset.sum_subset hsub (fun m _ hm => by
      simp [Finsupp.notMem_support_iff.mp hm])]
    exact hG0
  rw [hker, TensorProduct.zero_tmul]

end OMA.S_mo_103781

theorem OMA.solution : type_of% @OMA.S_mo_103781.main := OMA.S_mo_103781.sol_main
