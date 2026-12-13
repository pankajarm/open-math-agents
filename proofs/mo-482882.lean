import OMAStatements.S_mo_482882
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w8A

open OMA.S_mo_482882

theorem perfect_of_surj {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hA : commutator A = ⊤) : commutator B = ⊤ := by
  have h1 : (⊤ : Subgroup A).map f = ⊤ := by
    rw [← MonoidHom.range_eq_map]; exact MonoidHom.range_eq_top.mpr hf
  unfold commutator at *
  rw [← h1, ← Subgroup.map_commutator, hA]

theorem simple_quot_iff {A : Type} [Group A] (M N : Subgroup A) [M.Normal] [N.Normal]
    (h : M = N) : IsSimpleGroup (A ⧸ M) ↔ IsSimpleGroup (A ⧸ N) :=
  (QuotientGroup.quotientMulEquivOfEq h).isSimpleGroup_congr

theorem key {G : Type} [Group G] (G₀ : Subgroup G) [hG₀ : G₀.Normal]
    (hperf : commutator G₀ = ⊤) (N : Subgroup G) [N.Normal]
    (hN : N = Subgroup.centralizer (G₀ : Set G))
    (hs : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀)) :
    IsAlmostSimpleGroup (G ⧸ N) := by
  let f : G₀ →* G ⧸ N := (QuotientGroup.mk' N).comp G₀.subtype
  have hrange : f.range = G₀.map (QuotientGroup.mk' N) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : f.ker = Subgroup.center G₀ := by
    ext h
    simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.coe_subtype, hN, Subgroup.mem_centralizer_iff,
      Subgroup.mem_center_iff]
    constructor
    · intro H g
      exact Subtype.ext (H g.1 g.2)
    · intro H g hg
      exact congrArg Subtype.val (H ⟨g, hg⟩)
  refine ⟨G₀.map (QuotientGroup.mk' N), Subgroup.Normal.map hG₀ _ (QuotientGroup.mk'_surjective N), ?_, ?_, ?_⟩
  · have e : G₀ ⧸ Subgroup.center G₀ ≃* G₀.map (QuotientGroup.mk' N) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange))
    exact e.symm.isSimpleGroup
  · have hsurj : Function.Surjective (f.rangeRestrict) := MonoidHom.rangeRestrict_surjective f
    have h2 := perfect_of_surj _ hsurj hperf
    exact (perfect_of_surj (MulEquiv.subgroupCongr hrange).toMonoidHom
      (MulEquiv.subgroupCongr hrange).surjective h2)
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [Subgroup.mem_centralizer_iff] at hx
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hN,
      Subgroup.mem_centralizer_iff]
    have hc : ∀ h ∈ G₀, g⁻¹ * h⁻¹ * g * h ∈ N := by
      intro h hh
      have := hx (QuotientGroup.mk' N h) ⟨h, hh, rfl⟩
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq] at this
      have e : (h * g)⁻¹ * (g * h) = g⁻¹ * h⁻¹ * g * h := by group
      rwa [e] at this
    have hcN : ∀ h ∈ G₀, ∀ k ∈ G₀, k * (g⁻¹ * h⁻¹ * g * h) = (g⁻¹ * h⁻¹ * g * h) * k := by
      intro h hh k hk
      have := hc h hh
      rw [hN, Subgroup.mem_centralizer_iff] at this
      exact this k hk
    have hconj : ∀ h ∈ G₀, g⁻¹ * h⁻¹ * g ∈ G₀ := by
      intro h hh
      have := hG₀.conj_mem h⁻¹ (G₀.inv_mem hh) g⁻¹
      simpa using this
    have hcG : ∀ h ∈ G₀, g⁻¹ * h⁻¹ * g * h ∈ G₀ := fun h hh => G₀.mul_mem (hconj h hh) hh
    let ψ : G₀ →* Subgroup.center G₀ := MonoidHom.mk' (fun h =>
      ⟨⟨g⁻¹ * h.1⁻¹ * g * h.1, hcG h.1 h.2⟩, by
        rw [Subgroup.mem_center_iff]
        intro k
        exact Subtype.ext (hcN h.1 h.2 k.1 k.2)⟩) (by
        intro h1 h2
        apply Subtype.ext; apply Subtype.ext
        simp only [Subgroup.coe_mul]
        have comm := hcN h1.1 h1.2 _ (hconj h2.1 h2.2)
        calc g⁻¹ * (h1.1 * h2.1)⁻¹ * g * (h1.1 * h2.1)
            = (g⁻¹ * h2.1⁻¹ * g) * (g⁻¹ * h1.1⁻¹ * g * h1.1) * h2.1 := by group
          _ = (g⁻¹ * h1.1⁻¹ * g * h1.1) * (g⁻¹ * h2.1⁻¹ * g) * h2.1 := by rw [comm]
          _ = (g⁻¹ * h1.1⁻¹ * g * h1.1) * (g⁻¹ * h2.1⁻¹ * g * h2.1) := by group)
    have hk : commutator G₀ ≤ ψ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro x ⟨p, q, rfl⟩
      have hpq : ψ p * ψ q = ψ q * ψ p := by
        have := (ψ q).2
        rw [Subgroup.mem_center_iff] at this
        exact Subtype.ext (this (ψ p).1)
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
      rw [hpq]; group
    rw [hperf] at hk
    intro h hh
    have h1 : ψ ⟨h, hh⟩ = 1 := hk (Subgroup.mem_top _)
    have h2 : g⁻¹ * h⁻¹ * g * h = 1 := congrArg (fun z => z.1.1) h1
    calc h * g = h * g * (g⁻¹ * h⁻¹ * g * h) := by rw [h2, mul_one]
      _ = g * h := by group

theorem perfT (G : Type) [Group G] :
    commutator (⊤ : Subgroup G) = ⊤ ↔ commutator G = ⊤ :=
  ⟨fun h => perfect_of_surj (Subgroup.topEquiv (G := G)).toMonoidHom
      (Subgroup.topEquiv (G := G)).surjective h,
   fun h => perfect_of_surj (Subgroup.topEquiv (G := G)).symm.toMonoidHom
      (Subgroup.topEquiv (G := G)).symm.surjective h⟩

theorem centT (G : Type) [Group G] :
    Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = centerSubgroup ⊤ := by
  ext x
  simp only [centerSubgroup, Subgroup.mem_centralizer_iff, Subgroup.coe_top, Set.mem_univ,
    true_implies, Subgroup.mem_map, Subgroup.mem_center_iff, Subgroup.coe_subtype]
  constructor
  · intro H
    exact ⟨⟨x, Subgroup.mem_top x⟩, fun k => Subtype.ext (H k.1), rfl⟩
  · rintro ⟨y, hy, rfl⟩ g
    exact congrArg Subtype.val (hy ⟨g, Subgroup.mem_top g⟩)

theorem centEq (G : Type) [Group G] :
    (Subgroup.center (⊤ : Subgroup G)).map (Subgroup.topEquiv (G := G)).toMonoidHom
      = Subgroup.center G := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ g
    exact congrArg Subtype.val (hy ⟨g, Subgroup.mem_top g⟩)
  · intro H
    exact ⟨⟨x, Subgroup.mem_top x⟩, fun k => Subtype.ext (H k.1), rfl⟩

theorem simpT (G : Type) [Group G] :
    IsSimpleGroup ((⊤ : Subgroup G) ⧸ Subgroup.center (⊤ : Subgroup G)) ↔
      IsSimpleGroup (G ⧸ Subgroup.center G) :=
  (QuotientGroup.congr _ _ (Subgroup.topEquiv (G := G)) (centEq G)).isSimpleGroup_congr

theorem part1 (G : Type) [Group G] :
    IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  unfold IsNearlySimple IsQuasisimple
  rw [perfT, simpT]
  constructor
  · rintro ⟨-, h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨inferInstance, h1, centT G, h2⟩

theorem part2 (G : Type) [Group G] (G₀ : Subgroup G) (hc : Subgroup.center G₀ = ⊥) :
    (IsNearlySimple G₀ ↔
      G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧
      Subgroup.centralizer (G₀ : Set G) = ⊥) := by
  have h1 : centerSubgroup G₀ = ⊥ := by
    unfold centerSubgroup; rw [hc, Subgroup.map_bot]
  have h2 : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀) ↔ IsSimpleGroup G₀ :=
    ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).isSimpleGroup_congr
  unfold IsNearlySimple
  rw [h1, h2]
  tauto

theorem part3 (G : Type) [Group G] (G₀ : Subgroup G) (H : IsNearlySimple G₀) :
    (centerSubgroup G₀).Normal ∧
    Subgroup.center G ≤ centerSubgroup G₀ ∧
    ∀ [hN : (centerSubgroup G₀).Normal],
      IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀) := by
  obtain ⟨hn, hp, hcz, hs⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcz]; infer_instance
  · rw [← hcz]; exact Subgroup.center_le_centralizer _
  · intro _hN
    exact key G₀ hp (centerSubgroup G₀) hcz.symm hs

theorem part4 (G : Type) [Group G] (H : IsQuasisimple G) :
    ¬ (∀ x y : G, x * y = y * x) ∧
    IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  have H' := (part1 G).mpr H
  obtain ⟨hn, hp, hcz, hs⟩ := H'
  obtain ⟨hperf, hsimp⟩ := H
  refine ⟨?_, ?_⟩
  · intro hab
    obtain ⟨x, hx⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
    apply hx
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro k; exact hab k g
  · refine key (⊤ : Subgroup G) hp (Subgroup.center G) ?_ hs
    rw [Subgroup.coe_top, Subgroup.centralizer_univ]

end OMA.X224w8A

theorem OMA.solution : type_of% @OMA.S_mo_482882.main :=
  ⟨OMA.X224w8A.part1, OMA.X224w8A.part2, OMA.X224w8A.part3, OMA.X224w8A.part4⟩
