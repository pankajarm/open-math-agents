import OMAStatements.S_mo_219890
import Mathlib

namespace OMA.P219890

open OMA.S_mo_219890

theorem coset_mul {G : Type*} [Group G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) (q : Cosets H) (h : H) : coset H (h.val * b q) = q := by
  conv_rhs => rw [← hb q]
  unfold coset
  apply Quotient.sound
  show QuotientGroup.rightRel H _ _
  rw [QuotientGroup.rightRel_apply]
  simp

theorem mem_of_coset {G : Type*} [Group G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) (g : G) : g * (b (coset H g))⁻¹ ∈ H := by
  have h1 : coset H (b (coset H g)) = coset H g := hb _
  unfold coset at h1
  have h2 := Quotient.exact h1
  change QuotientGroup.rightRel H _ _ at h2
  rw [QuotientGroup.rightRel_apply] at h2
  exact h2

/-- the canonical H-component -/
def hc {G : Type*} [Group G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) (g : G) : H :=
  ⟨g * (b (coset H g))⁻¹, mem_of_coset H b hb g⟩

theorem decomp {G : Type*} [Group G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) (g : G) : (hc H b hb g).val * b (coset H g) = g := by
  simp [hc]

theorem hc_mul {G : Type*} [Group G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) (q : Cosets H) (h : H) : hc H b hb (h.val * b q) = h := by
  apply Subtype.ext
  simp [hc, coset_mul H b hb q h]

theorem eqv_apply {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    (f : EquivariantMaps H Y) (g : G) :
    f.val g = hc H b hb g • f.val (b (coset H g)) := by
  conv_lhs => rw [← decomp H b hb g]
  exact f.2 _ _

theorem mapsTo_iff {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) (b : Cosets H → G)
    (hb : ∀ q, coset H (b q) = q) {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    (f : EquivariantMaps H Y) (K : Set G) (U : Set Y) :
    (∀ (q : Cosets H) (h : H), h.val * b q ∈ K → h • f.val (b q) ∈ U) ↔ Set.MapsTo f.val K U := by
  constructor
  · intro H1 g hg
    rw [eqv_apply H b hb f g]
    apply H1
    rw [decomp H b hb g]; exact hg
  · intro H1 q h hK
    rw [← f.2 h (b q)]
    exact H1 hK

end OMA.P219890

open OMA.S_mo_219890 OMA.P219890 in
theorem OMA.solution : type_of% @OMA.S_mo_219890.main := by
  intro n G _ _ _ _ _ _ _ H _ Y _ _ _ b hb
  constructor
  · intro y
    -- the candidate function
    let F : G → Y := fun g => hc H b hb g • y (coset H g)
    have hF : ∀ (q : Cosets H) (h : H), F (h.val * b q) = h • y q := by
      intro q h
      simp only [F, hc_mul H b hb q h, coset_mul H b hb q h]
    have hset : ∀ U : Set Y,
        {g : G | ∃ (q : Cosets H) (h : H), g = h.val * b q ∧ h • y q ∈ U} = F ⁻¹' U := by
      intro U
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · rintro ⟨q, h, rfl, hU⟩
        rw [hF]; exact hU
      · intro hU
        exact ⟨coset H g, hc H b hb g, (decomp H b hb g).symm, hU⟩
    constructor
    · rintro ⟨f, hf, -⟩ U hU
      have hfF : ∀ g, f.val g = F g := by
        intro g
        rw [eqv_apply H b hb f g, hf]
      rw [hset U]
      have : F ⁻¹' U = f.val ⁻¹' U := by
        ext g; simp [hfF]
      rw [this]
      exact hU.preimage f.val.continuous
    · intro hU
      have hcont : Continuous F := by
        rw [continuous_def]
        intro U hUo
        rw [← hset U]
        exact hU U hUo
      have heq : ∀ (h : H) (g : G), F (h.val * g) = h • F g := by
        intro h g
        conv_lhs => rw [← decomp H b hb g, ← mul_assoc]
        have := hF (coset H g) (h * hc H b hb g)
        rw [Subgroup.coe_mul] at this
        rw [this, mul_smul]
      refine ⟨⟨⟨F, hcont⟩, heq⟩, ?_, ?_⟩
      · intro q
        show F (b q) = y q
        have := hF q 1
        simpa using this
      · intro f' hf'
        apply Subtype.ext
        ext g
        show f'.val g = F g
        rw [eqv_apply H b hb f' g, hf']
  · intro T l F f
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    apply forall_congr'; intro K
    apply forall_congr'; intro _
    apply forall_congr'; intro U
    apply forall_congr'; intro _
    rw [mapsTo_iff H b hb f K U]
    apply imp_congr_right; intro _
    apply Filter.eventually_congr
    exact Filter.Eventually.of_forall (fun t => (mapsTo_iff H b hb (F t) K U).symm)

