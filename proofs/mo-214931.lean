import OMAStatements.S_mo_214931
import Mathlib

namespace W21mo214931

open OMA.S_mo_214931

section
variable {G H : Type} [Group G] [Group H] (α β : H →* G)

noncomputable def liftH {K : Type} [Group K] (f : G →* K) (t : K)
    (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) : HNNExt α β →* K :=
  QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowersHom K t)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    simp [MonoidHom.mem_ker, ht])

lemma liftH_inl {K : Type} [Group K] (f : G →* K) (t : K)
    (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) (g : G) :
    liftH α β f t ht (hnnInl α β g) = f g := by
  simp [liftH, hnnInl]

lemma liftH_stable {K : Type} [Group K] (f : G →* K) (t : K)
    (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    liftH α β f t ht (hnnStable α β) = t := by
  simp [liftH, hnnStable]

lemma hnn_ext {K : Type} [Group K] {Φ₁ Φ₂ : HNNExt α β →* K}
    (h1 : ∀ g, Φ₁ (hnnInl α β g) = Φ₂ (hnnInl α β g))
    (h2 : Φ₁ (hnnStable α β) = Φ₂ (hnnStable α β)) : Φ₁ = Φ₂ := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · ext g; exact h1 g
  · apply MonoidHom.ext_mint; exact h2

lemma rel (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  have hr : (QuotientGroup.mk' (hnnRel α β))
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl (α h) *
        (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ * (Monoid.Coprod.inl (β h))⁻¹) = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨h, rfl⟩
  simp only [map_mul, map_inv] at hr
  exact mul_inv_eq_one.1 hr

end

section
variable {G H : Type} [Group G] [Group H] {α β : H →* G}
  (hα : Function.Injective α) (hβ : Function.Injective β)

noncomputable def phiE : α.range ≃* β.range :=
  (MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ)

lemma phiE_apply (h : H) : (phiE hα hβ ⟨α h, h, rfl⟩ : G) = β h := by
  have : (MonoidHom.ofInjective hα).symm ⟨α h, h, rfl⟩ = h := by
    rw [MulEquiv.symm_apply_eq]; ext; simp [MonoidHom.ofInjective_apply]
  simp [phiE, this, MonoidHom.ofInjective_apply]

lemma psi_rel (h : H) :
    (HNNExtension.t : HNNExtension G α.range β.range (phiE hα hβ)) * HNNExtension.of (α h) *
      HNNExtension.t⁻¹ = HNNExtension.of (β h) := by
  have := HNNExtension.t_mul_of (φ := phiE hα hβ) ⟨α h, h, rfl⟩
  rw [phiE_apply] at this
  simp only at this
  rw [this, mul_inv_cancel_right]

noncomputable def Psi : HNNExt α β →* HNNExtension G α.range β.range (phiE hα hβ) :=
  liftH α β HNNExtension.of HNNExtension.t (psi_rel hα hβ)

lemma Psi_inl (g : G) : Psi hα hβ (hnnInl α β g) = HNNExtension.of g := by
  simp [Psi, liftH_inl]

lemma Psi_stable : Psi hα hβ (hnnStable α β) = HNNExtension.t := by
  simp [Psi, liftH_stable]

lemma Psi_eval (w : List (Bool × G)) :
    Psi hα hβ (evalHNNTail α β w) =
      (w.map (fun x => (HNNExtension.t : HNNExtension G α.range β.range (phiE hα hβ)) ^
        (((if x.1 then (1:ℤˣ) else -1 : ℤˣ)) : ℤ) * HNNExtension.of x.2)).prod := by
  induction w with
  | nil => simp [evalHNNTail]
  | cons x rest ih =>
    obtain ⟨b, g⟩ := x
    cases b <;> simp [evalHNNTail, ih, Psi_inl, Psi_stable, mul_assoc]

lemma chain_of_pinchFree : ∀ w : List (Bool × G), IsPinchFree α β w →
    (w.map (fun x => ((if x.1 then (1:ℤˣ) else -1 : ℤˣ), x.2))).IsChain
      (fun a b => a.2 ∈ HNNExtension.toSubgroup α.range β.range a.1 → a.1 = b.1)
  | [], _ => by simp
  | [_], _ => by simp
  | (true, g) :: (false, g') :: rest, h => by
      simp only [IsPinchFree] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, by simpa using chain_of_pinchFree ((false, g') :: rest) h.2⟩
      intro hm
      exact absurd (by simpa using hm) h.1
  | (false, g) :: (true, g') :: rest, h => by
      simp only [IsPinchFree] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, by simpa using chain_of_pinchFree ((true, g') :: rest) h.2⟩
      intro hm
      exact absurd (by simpa using hm) h.1
  | (true, g) :: (true, g') :: rest, h => by
      simp only [IsPinchFree] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨by simp, by simpa using chain_of_pinchFree ((true, g') :: rest) h⟩
  | (false, g) :: (false, g') :: rest, h => by
      simp only [IsPinchFree] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨by simp, by simpa using chain_of_pinchFree ((false, g') :: rest) h⟩

end

end W21mo214931

open OMA.S_mo_214931 W21mo214931 in
theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H _ _ α β
    refine ⟨rel α β, ?_⟩
    intro K _ f t ht
    refine ⟨liftH α β f t ht, ⟨?_, liftH_stable α β f t ht⟩, ?_⟩
    · ext g; exact liftH_inl α β f t ht g
    · rintro Φ ⟨h1, h2⟩
      apply hnn_ext α β
      · intro g
        rw [liftH_inl]
        exact congrArg (fun F : G →* K => F g) h1
      · rw [liftH_stable]; exact h2
  · intro G H _ _ α β hα hβ
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg (Psi hα hβ) hxy
      simp only [Psi_inl] at this
      exact HNNExtension.of_injective (phiE hα hβ) this
    · intro g₀ w hw hpf hmem
      obtain ⟨g, hg⟩ := hmem
      let rw' : HNNExtension.NormalWord.ReducedWord G α.range β.range :=
        { head := g₀
          toList := w.map (fun x => ((if x.1 then (1:ℤˣ) else -1 : ℤˣ), x.2))
          chain := chain_of_pinchFree w hpf }
      have hprod : rw'.prod (phiE hα hβ) = Psi hα hβ (hnnInl α β g₀ * evalHNNTail α β w) := by
        rw [map_mul, Psi_eval]
        simp [rw', HNNExtension.NormalWord.ReducedWord.prod, Psi_inl, List.map_map,
          Function.comp_def]
      have hin : rw'.prod (phiE hα hβ) ∈ (HNNExtension.of.range :
          Subgroup (HNNExtension G α.range β.range (phiE hα hβ))) :=
        ⟨g, by rw [hprod, ← hg]; simp [Psi_inl]⟩
      have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (phiE hα hβ) rw' hin
      simp [rw'] at this
      exact hw this
  · intro G H _ _ α β
    have ht : ∀ h : H, Multiplicative.ofAdd (1:ℤ) * (1 : G →* Multiplicative ℤ) (α h) *
        (Multiplicative.ofAdd (1:ℤ))⁻¹ = (1 : G →* Multiplicative ℤ) (β h) := by
      intro h; simp
    let π := liftH α β (1 : G →* Multiplicative ℤ) (Multiplicative.ofAdd (1:ℤ)) ht
    have hπt : ∀ n : ℤ, π (hnnStable α β ^ n) = Multiplicative.ofAdd n := by
      intro n
      rw [map_zpow, liftH_stable]
      rw [← ofAdd_zsmul]; simp
    refine ⟨⟨π, ?_, ?_, liftH_stable α β _ _ ht⟩, ?_⟩
    · intro y
      exact ⟨hnnStable α β ^ (Multiplicative.toAdd y), by rw [hπt]; rfl⟩
    · intro g; rw [liftH_inl]; rfl
    · intro _ _ n
      constructor
      · rintro ⟨g, hg⟩
        have h1 := congrArg π hg
        rw [liftH_inl, hπt] at h1
        have h2 := congrArg Multiplicative.toAdd h1
        simpa using h2.symm
      · rintro rfl
        exact ⟨1, by simp⟩
  · intro G _
    have hc : ∀ (g : G) (n : Multiplicative ℤ),
        Commute (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)
          (zpowersHom _ (hnnStable (MonoidHom.id G) (MonoidHom.id G)) n) := by
      intro g n
      have h0 : Commute (hnnStable (MonoidHom.id G) (MonoidHom.id G))
          (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) := by
        have := rel (MonoidHom.id G) (MonoidHom.id G) g
        simp only [MonoidHom.id_apply] at this
        exact (mul_inv_eq_iff_eq_mul.1 this)
      rw [zpowersHom_apply]
      exact (h0.zpow_left _).symm
    have ht : ∀ h : G, ((1 : G), Multiplicative.ofAdd (1:ℤ)) *
        (MonoidHom.inl G (Multiplicative ℤ)) ((MonoidHom.id G) h) *
        ((1 : G), Multiplicative.ofAdd (1:ℤ))⁻¹ =
          (MonoidHom.inl G (Multiplicative ℤ)) ((MonoidHom.id G) h) := by
      intro h; ext <;> simp
    let F := liftH (MonoidHom.id G) (MonoidHom.id G) (MonoidHom.inl G (Multiplicative ℤ))
      ((1 : G), Multiplicative.ofAdd (1:ℤ)) ht
    let Gm : G × Multiplicative ℤ →* HNNExt (MonoidHom.id G) (MonoidHom.id G) :=
      MonoidHom.noncommCoprod (hnnInl (MonoidHom.id G) (MonoidHom.id G))
        (zpowersHom _ (hnnStable (MonoidHom.id G) (MonoidHom.id G))) hc
    refine ⟨MonoidHom.toMulEquiv F Gm ?_ ?_⟩
    · apply hnn_ext
      · intro g
        simp [F, Gm, liftH_inl]
      · simp [F, Gm, liftH_stable]
    · ext x
      · simp [F, Gm, liftH_inl, liftH_stable]
      · simp [F, Gm, liftH_inl, liftH_stable]
