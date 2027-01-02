import OMAStatements.S_mo_483253_c2
import Mathlib

namespace W483253
open OMA.S_mo_483253_c2
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sum_of_dec (K : Submodule ℝ X) (h : Decomposable (X ⧸ K)) : IsSumOfInfiniteCodim X := by
  obtain ⟨A, B, hA, hB, iA, iB, hc⟩ := h
  have hcont : Continuous (K.mkQ) := continuous_quot_mk
  have key : ∀ A B : Submodule ℝ (X ⧸ K), IsCompl A B → ¬ FiniteDimensional ℝ B →
      ¬ FiniteDimensional ℝ (X ⧸ A.comap K.mkQ) := by
    intro A B hc iB hf
    apply iB
    have hs : Function.Surjective ((A.comap K.mkQ).mapQ A K.mkQ le_rfl) := by
      intro y
      obtain ⟨z, rfl⟩ := A.mkQ_surjective y
      obtain ⟨x, rfl⟩ := K.mkQ_surjective z
      exact ⟨(A.comap K.mkQ).mkQ x, rfl⟩
    have := Module.Finite.of_surjective _ hs
    exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl A B hc)
  refine ⟨A.comap K.mkQ, B.comap K.mkQ, hA.preimage hcont, hB.preimage hcont,
    key A B hc iB, key B A hc.symm iA, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : K.mkQ x ∈ A ⊔ B := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y, rfl⟩ := K.mkQ_surjective a
  refine Submodule.mem_sup.2 ⟨y, ha, x - y, ?_, by abel⟩
  show K.mkQ (x - y) ∈ B
  rw [map_sub, ← hab, add_sub_cancel_left]; exact hb

theorem dec_of_sum (h : IsSumOfInfiniteCodim X) :
    ∃ K : Submodule ℝ X, IsClosed (K : Set X) ∧ Decomposable (X ⧸ K) := by
  obtain ⟨M, N, hM, hN, iM, iN, hs⟩ := h
  refine ⟨M ⊓ N, hM.inter hN, M.map (M ⊓ N).mkQ, N.map (M ⊓ N).mkQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have q : Topology.IsQuotientMap ((M ⊓ N).mkQ) := isQuotientMap_quot_mk
    rw [← q.isClosed_preimage]
    have : (M ⊓ N).mkQ ⁻¹' (M.map (M ⊓ N).mkQ : Set (X ⧸ (M ⊓ N))) = (M : Set X) := by
      have := Submodule.comap_map_mkQ (M ⊓ N) M
      rw [sup_eq_right.2 inf_le_left] at this
      exact congrArg (fun S : Submodule ℝ X => (S : Set X)) this
    rw [this]; exact hM
  · have q : Topology.IsQuotientMap ((M ⊓ N).mkQ) := isQuotientMap_quot_mk
    rw [← q.isClosed_preimage]
    have : (M ⊓ N).mkQ ⁻¹' (N.map (M ⊓ N).mkQ : Set (X ⧸ (M ⊓ N))) = (N : Set X) := by
      have := Submodule.comap_map_mkQ (M ⊓ N) N
      rw [sup_eq_right.2 inf_le_right] at this
      exact congrArg (fun S : Submodule ℝ X => (S : Set X)) this
    rw [this]; exact hN
  · intro hf
    apply iN
    refine Module.Finite.of_surjective
      (((M ⊓ N).mapQ N LinearMap.id inf_le_right).comp (M.map (M ⊓ N).mkQ).subtype) ?_
    intro y
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 (show x ∈ M ⊔ N by rw [hs]; trivial)
    refine ⟨⟨(M ⊓ N).mkQ m, Submodule.mem_map_of_mem hm⟩, ?_⟩
    show N.mkQ m = N.mkQ (m + n)
    rw [map_add, (Submodule.Quotient.mk_eq_zero N).2 hn |> (fun h => (h : N.mkQ n = 0)), add_zero]
  · intro hf
    apply iM
    refine Module.Finite.of_surjective
      (((M ⊓ N).mapQ M LinearMap.id inf_le_left).comp (N.map (M ⊓ N).mkQ).subtype) ?_
    intro y
    obtain ⟨x, rfl⟩ := M.mkQ_surjective y
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 (show x ∈ M ⊔ N by rw [hs]; trivial)
    refine ⟨⟨(M ⊓ N).mkQ n, Submodule.mem_map_of_mem hn⟩, ?_⟩
    show M.mkQ n = M.mkQ (m + n)
    rw [map_add, (Submodule.Quotient.mk_eq_zero M).2 hm |> (fun h => (h : M.mkQ m = 0)), zero_add]
  · rw [Submodule.disjoint_def]
    rintro x ⟨m, hm, rfl⟩ ⟨n, hn, hmn⟩
    have h1 : n - m ∈ M ⊓ N := (Submodule.Quotient.eq _).1 hmn
    have h2 : m ∈ N := by
      have := N.sub_mem hn h1.2
      simpa using this
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨hm, h2⟩
  · rw [codisjoint_iff, ← Submodule.map_sup, hs, Submodule.map_top, Submodule.range_mkQ]

/-- The functionals vanishing on `M`. -/
def ann (M : Submodule ℝ X) : Submodule ℝ (StrongDual ℝ X) where
  carrier := {f | ∀ x ∈ M, f x = 0}
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  zero_mem' := fun x _ => rfl
  smul_mem' := fun c f hf x hx => by simp [hf x hx]

theorem ann_closed (M : Submodule ℝ X) : IsClosed (ann M : Set (StrongDual ℝ X)) := by
  have : (ann M : Set (StrongDual ℝ X)) = ⋂ x ∈ M, {f | f x = 0} := by
    ext f; simp [ann]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_eq (by fun_prop) continuous_const

theorem fd_gen {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (L : E →ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (h : FiniteDimensional ℝ V) :
    FiniteDimensional ℝ (E ⧸ LinearMap.ker L) :=
  Module.Finite.equiv L.quotKerEquivRange.symm

theorem fd_gen2 {E D : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
    (B : E →ₗ[ℝ] (D →ₗ[ℝ] ℝ)) (P : Submodule ℝ D) (K : Submodule ℝ E)
    (hK : ∀ x, x ∈ K ↔ ∀ f ∈ P, B x f = 0) (h : FiniteDimensional ℝ P) :
    FiniteDimensional ℝ (E ⧸ K) := by
  have e : LinearMap.ker ((LinearMap.lcomp ℝ ℝ P.subtype).comp B) = K := by
    ext x
    rw [LinearMap.mem_ker, hK]
    constructor
    · intro hx f hf
      exact congrArg (fun l : P →ₗ[ℝ] ℝ => l ⟨f, hf⟩) hx
    · intro hx
      ext f
      exact hx f f.2
  rw [← e]
  exact fd_gen _ h

/-- Evaluation as a bilinear map. -/
def evB (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗ[ℝ] (StrongDual ℝ X →ₗ[ℝ] ℝ) where
  toFun x :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' y z := LinearMap.ext fun f => map_add f y z
  map_smul' c z := LinearMap.ext fun f => map_smul f c z

theorem mem_iff (M : Submodule ℝ X) (hM : IsClosed (M : Set X)) (x : X) :
    x ∈ M ↔ ∀ f ∈ ann M, evB X x f = 0 := by
  have : IsClosed (M : Set X) := hM
  constructor
  · intro hx f hf
    exact hf x hx
  · intro hx
    refine (Submodule.Quotient.mk_eq_zero M).1 ?_
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) (M.mkQL x)).2 fun g => ?_
    have hg : g.comp M.mkQL ∈ ann M := fun y hy => by
      have : M.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero M).2 hy
      simp [this]
    exact hx _ hg

theorem ann_inf (M : Submodule ℝ X) (hM : IsClosed (M : Set X))
    (h : ¬ FiniteDimensional ℝ (X ⧸ M)) : ¬ FiniteDimensional ℝ (ann M) := fun hf =>
  h (fd_gen2 (evB X) (ann M) M (mem_iff M hM) hf)

theorem closed_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P Q : Submodule ℝ E) (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set E)) (C : ℝ)
    (hC : 0 < C) (est : ∀ f ∈ P, ∀ g ∈ Q, ‖f‖ ≤ C * ‖f + g‖) :
    IsClosed ((P ⊔ Q : Submodule ℝ E) : Set E) := by
  have := hP.completeSpace_coe
  have := hQ.completeSpace_coe
  let T : (P × Q) →L[ℝ] E := P.subtypeL.coprod Q.subtypeL
  have hT : AntilipschitzWith (Real.toNNReal (C + (C + 1))) T := by
    refine AddMonoidHomClass.antilipschitz_of_bound T fun p => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    obtain ⟨f, g⟩ := p
    have a := est f f.2 g g.2
    have e : T (f, g) = (f : E) + g := rfl
    have b : ‖(g : E)‖ ≤ ‖(f : E) + g‖ + ‖(f : E)‖ := by
      have := norm_sub_le ((f : E) + g) f
      rwa [add_sub_cancel_left] at this
    rw [e]
    have c0 := norm_nonneg ((f : E) + g)
    have c1 := mul_nonneg hC.le c0
    refine max_le ?_ ?_
    · show ‖(f : E)‖ ≤ _
      nlinarith
    · show ‖(g : E)‖ ≤ _
      nlinarith
  have hU : UniformContinuous T := T.uniformContinuous
  have hr : IsClosed (Set.range T) := hT.isClosed_range hU
  convert hr using 1
  ext f
  simp only [SetLike.mem_coe, Submodule.mem_sup, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a, a.2, b, b.2, rfl⟩

theorem not_sum [CompleteSpace X] (h : HereditarilyIndecomposable (StrongDual ℝ X)) :
    ¬ IsSumOfInfiniteCodim X := by
  rintro ⟨M, N, hM, hN, iM, iN, hs⟩
  apply h
  have := hM.completeSpace_coe
  have := hN.completeSpace_coe
  let S : (M × N) →L[ℝ] X := M.subtypeL.coprod N.subtypeL
  have hS : Function.Surjective S := by
    intro x
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 (show x ∈ M ⊔ N by rw [hs]; trivial)
    exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩
  obtain ⟨C, hC, hb⟩ := S.exists_preimage_norm_le hS
  have est : ∀ f ∈ ann M, ∀ g ∈ ann N, ‖f‖ ≤ C * ‖f + g‖ := by
    intro f hf g hg
    refine f.opNorm_le_bound (by positivity) fun x => ?_
    obtain ⟨⟨m, n⟩, rfl, hmn⟩ := hb x
    have e1 : f (S (m, n)) = (f + g) n := by
      show f ((m : X) + n) = f n + g n
      rw [map_add, hf _ m.2, hg _ n.2]; ring
    rw [e1]
    calc ‖(f + g) n‖ ≤ ‖f + g‖ * ‖(n : X)‖ := (f + g).le_opNorm _
      _ ≤ ‖f + g‖ * (C * ‖S (m, n)‖) := by
          gcongr
          exact (le_trans (by exact norm_snd_le (m, n)) hmn)
      _ = _ := by ring
  refine ⟨ann M, ann N, ann_closed M, ann_closed N, ann_inf M hM iM, ann_inf N hN iN, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro f ⟨hf, hg⟩
    have := est f hf (-f) ((ann N).neg_mem hg)
    simpa using this
  · exact closed_sup _ _ (ann_closed M) (ann_closed N) C hC est

end W483253

theorem OMA.solution : type_of% @OMA.S_mo_483253_c2.main := by
  intro X _ _ _
  refine ⟨⟨fun h K _ hd => h (W483253.sum_of_dec K hd), fun h hs => ?_⟩, W483253.not_sum⟩
  obtain ⟨K, hK, hd⟩ := W483253.dec_of_sum hs
  exact h K hK hd
