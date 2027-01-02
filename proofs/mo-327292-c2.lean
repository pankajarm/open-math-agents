import OMAStatements.S_mo_327292_c2
import Mathlib

namespace mo_327292_c2_proof

open scoped TensorProduct
open OMA.S_mo_327292_c2

theorem gen {k A B : Type} [Field k] [TopologicalSpace A] [TopologicalSpace B] [Subsingleton A]
    [Subsingleton B] [Nonempty A] [Nonempty B] (z : LocallyConstant A k ⊗[k] LocallyConstant B k) :
    ∃ r : k, z = r • ((1 : LocallyConstant A k) ⊗ₜ[k] (1 : LocallyConstant B k)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul u v =>
    refine ⟨u a * v b, ?_⟩
    have hu : u = u a • (1 : LocallyConstant A k) := by
      ext y; rw [Subsingleton.elim y a]; simp
    have hv : v = v b • (1 : LocallyConstant B k) := by
      ext y; rw [Subsingleton.elim y b]; simp
    conv_lhs => rw [hu, hv]
    rw [TensorProduct.smul_tmul_smul]
  | add u v hu hv =>
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    exact ⟨r + s, by rw [hr, hs, add_smul]⟩

theorem sub (g : ℂ → ℂ) (x ε t) : Subsingleton (milnor (graph g) x ε t) :=
  ⟨fun a b => Subtype.ext (by have h1 : a.1 = g t := a.2.1; have h2 : b.1 = g t := b.2.1; rw [h1, h2])⟩

theorem cup_one (k : Type) [Field k] (Z Z' x ε t) :
    cup k Z Z' x ε t ((1 : LocallyConstant _ k) ⊗ₜ[k] (1 : LocallyConstant _ k)) = 1 := by
  ext y; simp [cup]

theorem empt (k : Type) [Field k] (Z Z' : Set (ℂ × ℂ)) (x ε t)
    (h : IsEmpty (milnor Z x ε t) ∨ IsEmpty (milnor Z' x ε t)) :
    Function.Bijective (cup k Z Z' x ε t) := by
  have hs : ∀ (A : Type) [TopologicalSpace A] [IsEmpty A], Subsingleton (LocallyConstant A k) :=
    fun A _ _ => ⟨fun a b => by ext y; exact isEmptyElim y⟩
  have hC : IsEmpty (milnor (Z ∩ Z') x ε t) := by
    rcases h with h | h
    · exact ⟨fun y => h.elim ⟨y.1, y.2.1.1, y.2.2⟩⟩
    · exact ⟨fun y => h.elim ⟨y.1, y.2.1.2, y.2.2⟩⟩
  have hC' := hs (milnor (Z ∩ Z') x ε t)
  have hT : Subsingleton (LocallyConstant (milnor Z x ε t) k ⊗[k] LocallyConstant (milnor Z' x ε t) k) := by
    rcases h with h | h
    · have := hs (milnor Z x ε t); infer_instance
    · have := hs (milnor Z' x ε t); infer_instance
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ b⟩⟩

theorem full (k : Type) [Field k] (g h : ℂ → ℂ) (x ε t) (h1 : ‖g t - x‖ < ε) (h2 : ‖h t - x‖ < ε) :
    Function.Bijective (cup k (graph g) (graph h) x ε t) ↔ g t = h t := by
  have i1 := sub g x ε t
  have i2 := sub h x ε t
  have n1 : Nonempty (milnor (graph g) x ε t) := ⟨⟨g t, rfl, h1⟩⟩
  have n2 : Nonempty (milnor (graph h) x ε t) := ⟨⟨h t, rfl, h2⟩⟩
  constructor
  · intro hb
    by_contra hne
    have hC : IsEmpty (milnor (graph g ∩ graph h) x ε t) :=
      ⟨fun y => hne ((show y.1 = g t from y.2.1.1).symm.trans (show y.1 = h t from y.2.1.2))⟩
    have e : (1 : LocallyConstant (milnor (graph g) x ε t) k) ⊗ₜ[k]
        (1 : LocallyConstant (milnor (graph h) x ε t) k) = 0 :=
      hb.1 (by ext y; exact hC.elim y)
    have := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
      (LocallyConstant.evalₗ k n1.some) (LocallyConstant.evalₗ k n2.some))) e
    simp at this
  · intro he
    let c : milnor (graph g ∩ graph h) x ε t := ⟨g t, ⟨rfl, he⟩, h1⟩
    have hs : Subsingleton (milnor (graph g ∩ graph h) x ε t) :=
      ⟨fun a b => Subtype.ext ((show a.1 = g t from a.2.1.1).trans (show b.1 = g t from b.2.1.1).symm)⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨r, rfl⟩ := gen z
      rw [map_smul, cup_one] at hz
      have := DFunLike.congr_fun hz c
      have hr : r = 0 := by simpa using this
      rw [hr, zero_smul]
    · intro F
      refine ⟨F c • (1 ⊗ₜ 1), ?_⟩
      rw [map_smul, cup_one]
      ext y; rw [Subsingleton.elim y c]; simp

theorem near {g : ℂ → ℂ} (hg : ContinuousAt g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ → ‖g t - g 0‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg ε hε
  exact ⟨δ, hδ, fun t ht => by simpa [dist_eq_norm] using h (by simpa [dist_eq_norm] using ht)⟩

theorem away (k : Type) [Field k] {g h : ℂ → ℂ} {x : ℂ} (hg : ContinuousAt g 0) (hh : ContinuousAt h 0)
    (hx : x ≠ g 0 ∨ x ≠ h 0) : IsoAt k (graph g) (graph h) x := by
  have key : ∀ u : ℂ → ℂ, ContinuousAt u 0 → x ≠ u 0 → ∃ ε₀ > 0, ∀ ε, ε < ε₀ → ∃ δ > 0, ∀ t : ℂ,
      ‖t‖ < δ → IsEmpty (milnor (graph u) x ε t) := by
    intro u hu hxu
    have hp : 0 < ‖u 0 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu.symm)
    refine ⟨‖u 0 - x‖ / 2, by positivity, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := near hu (half_pos hp)
    refine ⟨δ, hδ, fun t ht => ⟨fun y => ?_⟩⟩
    have h1 := hd t ht
    have h2 : ‖u t - x‖ < ε := by
      have := y.2.2; rwa [show y.1 = u t from y.2.1] at this
    have h3 : ‖u 0 - x‖ ≤ ‖u t - u 0‖ + ‖u t - x‖ := by
      have := norm_sub_le (u t - x) (u t - u 0)
      rw [show u t - x - (u t - u 0) = u 0 - x by ring] at this
      linarith
    linarith
  rcases hx with hx | hx
  · obtain ⟨e, he, H⟩ := key g hg hx
    refine ⟨e, he, fun ε _ hε => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := H ε hε
    exact ⟨δ, hδ, fun t _ ht => empt k _ _ _ _ _ (Or.inl (hd t ht))⟩
  · obtain ⟨e, he, H⟩ := key h hh hx
    refine ⟨e, he, fun ε _ hε => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := H ε hε
    exact ⟨δ, hδ, fun t _ ht => empt k _ _ _ _ _ (Or.inr (hd t ht))⟩

theorem crit : ∀ (k : Type) [Field k] (g h : ℂ → ℂ), AnalyticAt ℂ g 0 → AnalyticAt ℂ h 0 →
    (∀ x, x ≠ g 0 ∨ x ≠ h 0 → IsoAt k (graph g) (graph h) x) ∧
    ((∀ x, IsoAt k (graph g) (graph h) x) ↔ (g 0 ≠ h 0 ∨ ∀ᶠ t in nhds 0, g t = h t)) := by
  intro k _ g h hg hh
  have cg := hg.continuousAt
  have ch := hh.continuousAt
  refine ⟨fun x hx => away k cg ch hx, ?_, ?_⟩
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hne⟩ := hcon
    rcases hg.eventually_eq_or_eventually_ne hh with h1 | h1
    · exact hne (h1.mono fun _ h' hn => hn h')
    · obtain ⟨e, he, H⟩ := H (g 0)
      obtain ⟨δ, hδ, hd⟩ := H (e / 2) (by positivity) (by linarith)
      obtain ⟨δ1, hδ1, hd1⟩ := near cg (half_pos he)
      obtain ⟨δ2, hδ2, hd2⟩ := near ch (half_pos he)
      have ev : ∀ᶠ t in nhdsWithin (0:ℂ) {0}ᶜ, ‖t‖ < min δ (min δ1 δ2) :=
        nhdsWithin_le_nhds (by
          filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min hδ (lt_min hδ1 hδ2))] with w hw
          simpa [dist_eq_norm] using hw)
      obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and ev).and self_mem_nhdsWithin).exists
      have ht0' : t ≠ 0 := ht0
      rw [lt_min_iff, lt_min_iff] at ht2
      exact ht1 ((full k g h (g 0) (e / 2) t (hd1 t ht2.2.1) (by rw [h0]; exact hd2 t ht2.2.2)).mp
        (hd t ht0' ht2.1))
  · intro H x
    by_cases hx : x ≠ g 0 ∨ x ≠ h 0
    · exact away k cg ch hx
    · push Not at hx
      obtain ⟨hx1, hx2⟩ := hx
      rcases H with H | H
      · exact absurd (hx1.symm.trans hx2) H
      · obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp H
        refine ⟨1, one_pos, fun ε hε _ => ?_⟩
        obtain ⟨δ1, hδ1, hd1⟩ := near cg hε
        refine ⟨min δ δ1, lt_min hδ hδ1, fun t _ ht => ?_⟩
        rw [lt_min_iff] at ht
        have e : g t = h t := hd (by simpa [dist_eq_norm] using ht.1)
        have a : ‖g t - x‖ < ε := by rw [hx1]; exact hd1 t ht.2
        exact (full k g h x ε t a (e ▸ a)).mpr e

end mo_327292_c2_proof

open scoped TensorProduct
open OMA.S_mo_327292_c2
open mo_327292_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_327292_c2.main := by
  refine ⟨crit, fun k _ H => ?_⟩
  obtain ⟨h1, h2⟩ := crit k (fun t => t) (fun t => 2 * t) analyticAt_id
    (analyticAt_const.mul analyticAt_id)
  have : ∀ x, IsoAt k (graph fun t => t) (graph fun t => 2 * t) x := by
    intro x
    by_cases hx : x = 0
    · rw [hx]; exact H
    · exact h1 x (Or.inl hx)
  rcases h2.mp this with h | h
  · simp at h
  · obtain ⟨t, ht, ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ)))).exists
    apply ht0
    have : t = 2 * t := ht
    show t = 0
    linear_combination -this
