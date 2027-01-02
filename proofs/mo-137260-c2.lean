import OMAStatements.S_mo_137260_c2
import Mathlib

namespace P137260
open OMA.S_mo_137260_c2

variable {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M]

theorem artin (hf : ∀ h : M, FiniteDimensional k (Submodule.span k (Set.range fun a : A => a • h))) (h : M) :
    IsArtinianRing (A ⧸ Ideal.torsionOf A M h) := by
  have := hf h
  let g : A →ₗ[k] M := (LinearMap.toSpanSingleton A M h).restrictScalars k
  have h1 : LinearMap.range g ≤ Submodule.span k (Set.range fun a : A => a • h) := by
    rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨a, rfl⟩
  have h2 : FiniteDimensional k (LinearMap.range g) := Submodule.finiteDimensional_of_le h1
  have h3 : FiniteDimensional k (A ⧸ LinearMap.ker g) :=
    LinearEquiv.finiteDimensional g.quotKerEquivRange.symm
  let e : (A ⧸ LinearMap.ker g) →ₗ[k] (A ⧸ Ideal.torsionOf A M h) :=
    (LinearMap.ker g).liftQ ((Ideal.Quotient.mkₐ k (Ideal.torsionOf A M h)).toLinearMap) (by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 (show a • h = 0 from ha))
  have he : Function.Surjective e := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(LinearMap.ker g).mkQ a, rfl⟩
  have h4 : Module.Finite k (A ⧸ Ideal.torsionOf A M h) := Module.Finite.of_surjective e he
  exact IsArtinianRing.of_finite k _

theorem maxmod_of_max {J : Ideal A} (h : IsModular M J) (hJ : J.IsMaximal) : IsMaximalModular M J := by
  refine ⟨h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hle
  refine (hJ.eq_of_le ?_ hle).symm
  rwa [Ne, Ideal.torsionOf_eq_top_iff]

theorem max_of_maxmod (hf : ∀ h : M, FiniteDimensional k (Submodule.span k (Set.range fun a : A => a • h)))
    {J : Ideal A} (hJ : IsMaximalModular M J) : J.IsMaximal := by
  obtain ⟨⟨h, h0, rfl⟩, hm⟩ := hJ
  have := artin hf h
  have hp : (Ideal.torsionOf A M h).IsPrime := by
    refine ⟨by rwa [Ne, Ideal.torsionOf_eq_top_iff], fun {a b} hab => ?_⟩
    by_cases hb : b • h = 0
    · exact Or.inr hb
    · left
      have h1 := hm _ ⟨b • h, hb, rfl⟩ (fun r hr => by
        have : r • h = 0 := hr
        show r • b • h = 0
        rw [smul_comm, this, smul_zero])
      rw [← h1]
      show a • b • h = 0
      rw [smul_smul]; exact hab
  have hd : IsDomain (A ⧸ Ideal.torsionOf A M h) := Ideal.Quotient.isDomain _
  exact Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)

theorem modular_of_tors {J : Ideal A} (hJ : J.IsMaximal) : ∀ (n : ℕ) (x : M), x ≠ 0 →
    (∀ a ∈ J ^ n, a • x = 0) → IsModular M J := by
  intro n
  induction n with
  | zero => intro x hx h; exact absurd (by simpa using h 1 (by simp)) hx
  | succ n ih =>
    intro x hx h
    by_cases hc : ∀ a ∈ J ^ n, a • x = 0
    · exact ih x hx hc
    · push Not at hc
      obtain ⟨a, ha, hax⟩ := hc
      refine ⟨a • x, hax, hJ.eq_of_le ?_ fun r hr => ?_⟩
      · rwa [Ne, Ideal.torsionOf_eq_top_iff]
      · show r • a • x = 0
        rw [smul_smul]
        exact h _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hr ha)

theorem exists_inf (I : Ideal A) [IsArtinianRing (A ⧸ I)] : ∃ n : ℕ,
    (⨅ m ∈ (Set.finite_univ (α := MaximalSpectrum (A ⧸ I))).toFinset,
      (m.asIdeal.comap (Ideal.Quotient.mk I)) ^ n) ≤ I := by
  classical
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A ⧸ I)
  refine ⟨n, ?_⟩
  have hcop : ∀ i j : MaximalSpectrum (A ⧸ I), i ≠ j →
      IsCoprime ((i.asIdeal.comap (Ideal.Quotient.mk I))^n) ((j.asIdeal.comap (Ideal.Quotient.mk I))^n) := by
    intro i j hij
    refine IsCoprime.pow ?_
    have := i.isMaximal; have := j.isMaximal
    have a1 := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (K := i.asIdeal)
    have a2 := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (K := j.asIdeal)
    refine Ideal.isCoprime_of_isMaximal fun he => hij ?_
    exact MaximalSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective he)
  rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij => hcop i j hij), Finset.prod_pow]
  have h1 : Ideal.map (Ideal.Quotient.mk I) ((∏ m ∈ (Set.finite_univ (α := MaximalSpectrum (A ⧸ I))).toFinset,
      m.asIdeal.comap (Ideal.Quotient.mk I)) ^ n) ≤ ⊥ := by
    rw [Ideal.map_pow]
    have h2 : Ideal.map (Ideal.Quotient.mk I) (∏ m ∈ (Set.finite_univ (α := MaximalSpectrum (A ⧸ I))).toFinset,
        m.asIdeal.comap (Ideal.Quotient.mk I)) ≤ Ideal.jacobson ⊥ := by
      refine le_sInf fun m hm => ?_
      rw [Ideal.map_le_iff_le_comap]
      exact Ideal.prod_le_inf.trans (Finset.inf_le (b := (⟨m, hm.2⟩ : MaximalSpectrum (A ⧸ I))) (by simp))
    exact (Ideal.pow_right_mono h2 n).trans hn.le
  rw [Ideal.map_le_iff_le_comap] at h1
  refine h1.trans fun a ha => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using ha)

theorem span_top (hf : ∀ h : M, FiniteDimensional k (Submodule.span k (Set.range fun a : A => a • h))) :
    ⨆ J : {J : Ideal A // IsMaximalModular M J}, primary k M J.1 = ⊤ := by
  rw [eq_top_iff]
  rintro h -
  have := artin hf h
  obtain ⟨n, hn⟩ := exists_inf (Ideal.torsionOf A M h)
  set I := Ideal.torsionOf A M h
  have hmax : ∀ i : MaximalSpectrum (A ⧸ I), (i.asIdeal.comap (Ideal.Quotient.mk I)).IsMaximal := fun i => by
    have := i.isMaximal
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have h1 : h ∈ ⨆ m ∈ (Set.finite_univ (α := MaximalSpectrum (A ⧸ I))).toFinset,
      Submodule.torsionBySet A M (((m.asIdeal.comap (Ideal.Quotient.mk I)) ^ n : Ideal A) : Set A) := by
    rw [Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf, Submodule.mem_torsionBySet_iff]
    · rintro ⟨a, ha⟩
      exact hn ha
    · intro i _ j _ hij
      have := hmax i; have := hmax j
      refine Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.pow (Ideal.isCoprime_of_isMaximal fun he => hij ?_))
      exact MaximalSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective he)
  have key : ∀ m : MaximalSpectrum (A ⧸ I), ∀ x ∈ Submodule.torsionBySet A M
      (((m.asIdeal.comap (Ideal.Quotient.mk I)) ^ n : Ideal A) : Set A),
      x ∈ ⨆ J : {J : Ideal A // IsMaximalModular M J}, primary k M J.1 := by
    intro m x hx
    rw [Submodule.mem_torsionBySet_iff] at hx
    have hx' : ∀ a ∈ (m.asIdeal.comap (Ideal.Quotient.mk I)) ^ n, a • x = 0 := fun a ha => hx ⟨a, ha⟩
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem
        (⟨_, maxmod_of_max (modular_of_tors (hmax m) n x h0 hx') (hmax m)⟩ : {J : Ideal A // IsMaximalModular M J})
        (show x ∈ primary k M _ from ⟨n, hx'⟩)
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ ⨆ J : {J : Ideal A // IsMaximalModular M J},
    primary k M J.1) h1 (fun m x hx => ?_) (zero_mem _) fun x y hx hy => add_mem hx hy
  refine key m x ?_
  simpa using hx

theorem indep (hf : ∀ h : M, FiniteDimensional k (Submodule.span k (Set.range fun a : A => a • h))) :
    iSupIndep fun J : {J : Ideal A // IsMaximalModular M J} => primary k M J.1 := by
  intro J
  rw [Submodule.disjoint_def]
  intro x ⟨n, hn⟩ hx
  have hJ := max_of_maxmod hf J.2
  have h1 : ∃ I : Ideal A, IsCoprime I J.1 ∧ ∀ a ∈ I, a • x = 0 := by
    rw [iSup_subtype'] at hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ I : Ideal A, IsCoprime I J.1 ∧ ∀ a ∈ I, a • x = 0)
      hx ?_ ?_ ?_
    · rintro ⟨K, hK⟩ y ⟨m, hm⟩
      have hK' := max_of_maxmod hf K.2
      have hne : K.1 ≠ J.1 := fun he => hK (Subtype.ext he)
      have hc : IsCoprime K.1 J.1 := Ideal.isCoprime_of_isMaximal hne
      exact ⟨K.1 ^ m, IsCoprime.pow_left hc, hm⟩
    · exact ⟨⊤, Ideal.isCoprime_iff_sup_eq.2 (by simp), fun a _ => smul_zero a⟩
    · rintro y z ⟨I₁, c₁, h₁⟩ ⟨I₂, c₂, h₂⟩
      refine ⟨I₁ * I₂, c₁.mul_left c₂, fun a ha => ?_⟩
      have hi : a ∈ I₁ ⊓ I₂ := Ideal.mul_le_inf ha
      rw [smul_add, h₁ a hi.1, h₂ a hi.2, add_zero]
  obtain ⟨I, hI, hI0⟩ := h1
  have h2 := Ideal.isCoprime_iff_exists.1 (hI.pow_right (n := n))
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  rw [← one_smul A x, ← hab, add_smul, hI0 a ha, hn b hb, add_zero]

end P137260

open P137260 OMA.S_mo_137260_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_137260_c2.main := by
  intro k A M _ _ _ _ _ _ _ hf
  refine ⟨fun J => ⟨fun h => ⟨h.1, max_of_maxmod hf h⟩, fun h => maxmod_of_max h.1 h.2⟩, ?_, ?_, ?_⟩
  · exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (indep hf) (span_top hf)
  · rintro J ⟨⟨h, h0, rfl⟩, -⟩ hb
    refine h0 ((Submodule.mem_bot k).1 (hb ▸ (⟨1, fun a ha => ?_⟩ : h ∈ primary k M (Ideal.torsionOf A M h))))
    rw [pow_one] at ha; exact ha
  · intro W hW hall
    choose v hv using fun J : {J : Ideal A // IsMaximalModular M J} => hall J.1 J.2
    have hli : LinearIndependent k v := (indep (k := k) hf).linearIndependent _ (fun J => ⟨1, fun a ha => by
      rw [pow_one, (hv J).2.2] at ha; exact ha⟩) (fun J => (hv J).2.1)
    have hli' : LinearIndependent k (fun J => (⟨v J, (hv J).1⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have hfin : Finite {J : Ideal A // IsMaximalModular M J} := hli'.finite
    exact Set.finite_coe_iff.1 hfin
