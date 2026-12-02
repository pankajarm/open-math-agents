import OMAStatements.S_mo_349714
import Mathlib

namespace OMA.P349714

universe u

variable {G : Type u} [Group G]

def Fit : ℕ → Subgroup G
  | 0 => ⊤
  | (i + 1) =>
    { carrier := {g | ∃ hg : g ∈ Fit i, ∀ (Q : Type u) [Group Q] [Finite Q] [Group.IsNilpotent Q]
          (φ : (Fit i) →* Q), φ ⟨g, hg⟩ = 1}
      mul_mem' := by
        rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
        refine ⟨(Fit i).mul_mem ha hb, fun Q _ _ _ φ => ?_⟩
        have e : (⟨a * b, (Fit i).mul_mem ha hb⟩ : Fit i) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [e, map_mul, hA Q φ, hB Q φ, mul_one]
      one_mem' := ⟨(Fit i).one_mem, fun Q _ _ _ φ => map_one φ⟩
      inv_mem' := by
        rintro a ⟨ha, hA⟩
        refine ⟨(Fit i).inv_mem ha, fun Q _ _ _ φ => ?_⟩
        have e : (⟨a⁻¹, (Fit i).inv_mem ha⟩ : Fit i) = (⟨a, ha⟩)⁻¹ := rfl
        rw [e, map_inv, hA Q φ, inv_one] }

theorem mem_succ {i : ℕ} {g : G} : g ∈ Fit (i + 1) ↔ ∃ hg : g ∈ Fit i,
    ∀ (Q : Type u) [Group Q] [Finite Q] [Group.IsNilpotent Q]
      (φ : (Fit i) →* Q), φ ⟨g, hg⟩ = 1 := Iff.rfl

theorem succ_le (i : ℕ) : Fit (G := G) (i + 1) ≤ Fit i := fun _ hg => (mem_succ.mp hg).1

theorem fit_aut (i : ℕ) : ∀ (σ : G ≃* G) (g : G), g ∈ Fit i → σ g ∈ Fit i := by
  induction i with
  | zero => intro σ g _; trivial
  | succ i ih =>
    intro σ g hg
    obtain ⟨hg, hA⟩ := mem_succ.mp hg
    refine mem_succ.mpr ⟨ih σ g hg, fun Q _ _ _ φ => ?_⟩
    let ψ : (Fit (G := G) i) →* (Fit (G := G) i) :=
      { toFun := fun x => ⟨σ x, ih σ x x.2⟩
        map_one' := by ext; simp
        map_mul' := by intro x y; ext; simp }
    exact hA Q (φ.comp ψ)

instance fit_char (i : ℕ) : (Fit (G := G) i).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro σ
  rintro _ ⟨g, hg, rfl⟩
  exact fit_aut i σ g hg

end OMA.P349714

theorem OMA.solution : type_of% @OMA.S_mo_349714.main := by
  intro G _ h _ hRFS hfin
  refine ⟨OMA.P349714.Fit, rfl, ?_, fun i _ => OMA.P349714.fit_char i, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨N, hN, hNfin, _, hxN⟩ := hRFS x hne
    let _ := hN
    obtain ⟨_, D, hD0, hDh, _, hDf⟩ := hfin N hN hNfin
    have key : ∀ i, i ≤ h → ∀ g : G, g ∈ OMA.P349714.Fit i → (g : G ⧸ N) ∈ D i := by
      intro i
      induction i with
      | zero => intro _ g _; rw [hD0]; trivial
      | succ i ih =>
        intro hi g hg
        obtain ⟨hg, hA⟩ := OMA.P349714.mem_succ.mp hg
        obtain ⟨_, hnorm, hQfin, hQnil⟩ := hDf i (by omega)
        let _ := hnorm
        let ψ : (OMA.P349714.Fit (G := G) i) →* D i :=
          MonoidHom.codRestrict ((QuotientGroup.mk' N).comp (OMA.P349714.Fit i).subtype) (D i)
            (fun y => ih (by omega) y y.2)
        have h1 := hA (D i ⧸ (D (i + 1)).subgroupOf (D i)) ((QuotientGroup.mk' _).comp ψ)
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
          Subgroup.mem_subgroupOf] at h1
        exact h1
    have := key h le_rfl x hx
    rw [hDh, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at this
    exact hxN this
  · intro i _
    refine ⟨OMA.P349714.succ_le i, Subgroup.normal_subgroupOf, ?_⟩
    intro a ha
    have : ¬ ∀ (Q : Type _) [Group Q] [Finite Q] [Group.IsNilpotent Q]
        (φ : (OMA.P349714.Fit (G := G) i) →* Q), φ ⟨(a : G), a.2⟩ = 1 :=
      fun hall => ha (OMA.P349714.mem_succ.mpr ⟨a.2, hall⟩)
    push Not at this
    obtain ⟨Q, _, _, _, φ, hφ⟩ := this
    refine ⟨Q, inferInstance, inferInstance, inferInstance, φ, ?_, hφ⟩
    intro b hb
    rw [Subgroup.mem_subgroupOf] at hb
    obtain ⟨_, hB⟩ := OMA.P349714.mem_succ.mp hb
    exact hB Q φ
