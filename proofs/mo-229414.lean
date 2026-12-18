import OMAStatements.S_mo_229414
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

namespace MO229414Proof

open OMA.S_mo_229414 Classical
open scoped BigOperators

-- Helper: Subrepresentation equivalence with IsComplemented / projections.
section Part1

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

-- Build a Subrepresentation from a G-invariant Submodule.
private def mkSubrep (U : Submodule k V) (hU : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) :
    Subrepresentation ρ where
  toSubmodule := U
  apply_mem_toSubmodule g v hv := hU g v hv

private lemma isSemisimple_iff_isComplemented :
    Representation.IsSemisimpleRepresentation ρ ↔
      ∀ W : Subrepresentation ρ, ∃ W' : Subrepresentation ρ, IsCompl W W' :=
  ⟨fun h => h.exists_isCompl, fun h => ⟨h⟩⟩

private lemma isSemisimple_iff_exists_proj :
    Representation.IsSemisimpleRepresentation ρ ↔
      ∀ W : Subrepresentation ρ,
        ∃ π : V →ₗ[k] V,
          (∀ v : V, π v ∈ W) ∧
          (∀ w : V, w ∈ W → π w = w) ∧
          (∀ (g : G) (v : V), π (ρ g v) = ρ g (π v)) := by
  rw [isSemisimple_iff_isComplemented]
  constructor
  · intro hcomp W
    obtain ⟨W', hdisj, hcodisj⟩ := hcomp W
    -- V = W ⊕ W' as k-vector spaces; define projection onto W along W'.
    have hsup : W.toSubmodule ⊔ W'.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule hcodisj.eq_top
    have hinf : W.toSubmodule ⊓ W'.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule hdisj.eq_bot
    have huniq : ∀ v : V, ∃! p : W.toSubmodule × W'.toSubmodule, p.1.1 + p.2.1 = v := by
      intro v
      have hv : v ∈ W.toSubmodule ⊔ W'.toSubmodule := by rw [hsup]; trivial
      rw [Submodule.mem_sup] at hv
      rcases hv with ⟨w, hw, w', hw', hww'⟩
      refine ⟨(⟨w, hw⟩, ⟨w', hw'⟩), hww', ?_⟩
      rintro ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ huu'
      have hdiff : u - w = w' - u' := by
        have : u + u' = w + w' := huu'.trans hww'.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [this, add_comm w w'])
      have hmem : u - w ∈ W.toSubmodule ⊓ W'.toSubmodule :=
        ⟨W.toSubmodule.sub_mem hu hw, by rw [hdiff]; exact W'.toSubmodule.sub_mem hw' hu'⟩
      rw [hinf, Submodule.mem_bot] at hmem
      have huw : u = w := sub_eq_zero.mp hmem
      have huw' : u' = w' := (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
      exact Prod.ext (Subtype.ext huw) (Subtype.ext huw')
    let proj : V → W.toSubmodule := fun v => (Classical.choose (huniq v)).1
    have hproj_spec : ∀ v : V, ∃ w' ∈ W'.toSubmodule, (proj v : V) + w' = v := fun v =>
      ⟨(Classical.choose (huniq v)).2.1, (Classical.choose (huniq v)).2.2,
        (Classical.choose_spec (huniq v)).1⟩
    have hproj_eq : ∀ (v : V) (w : W.toSubmodule) (w' : W'.toSubmodule),
        (w : V) + (w' : V) = v → (proj v : V) = (w : V) := by
      intro v w w' hww'
      have heq := (Classical.choose_spec (huniq v)).2 (w, w') hww'
      exact congrArg (fun p => (p.1 : V)) heq.symm
    let π : V →ₗ[k] V :=
      { toFun := fun v => (proj v : V)
        map_add' := fun u v => by
          obtain ⟨u', hu', h1⟩ := hproj_spec u
          obtain ⟨v', hv', h2⟩ := hproj_spec v
          exact hproj_eq (u + v) (proj u + proj v) ⟨u' + v', W'.toSubmodule.add_mem hu' hv'⟩
            (by
              change (proj u : V) + (proj v : V) + (u' + v') = u + v
              calc (proj u : V) + (proj v : V) + (u' + v')
                  = ((proj u : V) + u') + ((proj v : V) + v') := by abel
                _ = u + v := by rw [h1, h2])
        map_smul' := fun c v => by
          obtain ⟨v', hv', h1⟩ := hproj_spec v
          exact hproj_eq (c • v) (c • proj v) ⟨c • v', W'.toSubmodule.smul_mem c hv'⟩
            (by change c • (proj v : V) + c • v' = c • v; rw [← smul_add, h1]) }
    refine ⟨π, fun v => (proj v).2, fun w hw => ?_, fun g v => ?_⟩
    · exact hproj_eq w ⟨w, hw⟩ 0 (by simp)
    · obtain ⟨v', hv', h1⟩ := hproj_spec v
      have hgv : (⟨ρ g (proj v : V), W.apply_mem_toSubmodule g (proj v).2⟩ : W.toSubmodule).1 +
          (⟨ρ g v', W'.apply_mem_toSubmodule g hv'⟩ : W'.toSubmodule).1 = ρ g v := by
        change ρ g (proj v : V) + ρ g v' = ρ g v
        rw [← map_add, h1]
      exact hproj_eq (ρ g v) ⟨ρ g (proj v : V), W.apply_mem_toSubmodule g (proj v).2⟩
        ⟨ρ g v', W'.apply_mem_toSubmodule g hv'⟩ hgv
  · intro hproj W
    obtain ⟨π, hmem, hid, heqv⟩ := hproj W
    let W' : Subrepresentation ρ :=
      mkSubrep ρ (LinearMap.ker π) (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [heqv, hv, map_zero])
    refine ⟨W', ?_, ?_⟩
    · rw [disjoint_iff]
      apply Subrepresentation.ext
      change W.toSubmodule ⊓ W'.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro v ⟨hvW, hvW'⟩
      rw [Submodule.mem_bot]
      have h1 : π v = v := hid v hvW
      have h2 : π v = 0 := hvW'
      exact h1.symm.trans h2
    · rw [codisjoint_iff]
      apply Subrepresentation.ext
      change W.toSubmodule ⊔ W'.toSubmodule = ⊤
      rw [eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨π v, hmem v, v - π v, ?_, add_sub_cancel _ _⟩
      change π (v - π v) = 0
      rw [map_sub, hid (π v) (hmem v), sub_self]

private lemma isSemisimple_subrep (hρ : Representation.IsSemisimpleRepresentation ρ)
    (W : Subrepresentation ρ) :
    Representation.IsSemisimpleRepresentation W.toRepresentation := by
  rw [isSemisimple_iff_exists_proj] at hρ ⊢
  intro U
  let U_V : Subrepresentation ρ :=
    mkSubrep ρ (U.toSubmodule.map W.toSubmodule.subtype) (fun g v hv => by
      rcases hv with ⟨u, huU, rfl⟩
      exact ⟨⟨ρ g u.1, W.apply_mem_toSubmodule g u.2⟩, U.apply_mem_toSubmodule g huU, rfl⟩)
  obtain ⟨π, hmem, hid, heqv⟩ := hρ U_V
  have hπW : ∀ w : W.toSubmodule, π w.1 ∈ W.toSubmodule := fun w => by
    rcases hmem w.1 with ⟨u, _, hu⟩
    rw [← hu]
    exact u.2
  let πW : W.toSubmodule →ₗ[k] W.toSubmodule :=
    { toFun := fun w => ⟨π w.1, hπW w⟩
      map_add' := fun u v => Subtype.ext (map_add π u.1 v.1)
      map_smul' := fun c w => Subtype.ext (map_smul π c w.1) }
  refine ⟨πW, ?_, ?_, ?_⟩
  · intro w
    rcases hmem w.1 with ⟨u, huU, hu⟩
    have heq : πW w = u := Subtype.ext hu.symm
    rw [heq]
    exact huU
  · intro u huU
    apply Subtype.ext
    exact hid u.1 ⟨u, huU, rfl⟩
  · intro g w
    apply Subtype.ext
    exact heqv g w.1

end Part1

-- Part 2: Weight-space independence, subrepresentation splitting, and torus semisimplicity.
section Part2

variable {k T V : Type*} [Field k] [Group T] [AddCommGroup V] [Module k V]
  (ρ : Representation k T V)

-- Helper: linear independence of finite sums of weight vectors.
private lemma weightSpace_sum_eq_zero_imp :
    ∀ (n : ℕ) (S : Finset (T →* kˣ)) (f : (T →* kˣ) → V),
      S.card = n →
      (∀ χ ∈ S, f χ ∈ weightSpace ρ χ) →
      ∑ χ ∈ S, f χ = 0 →
      ∀ χ ∈ S, f χ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S f hcard hf hsum χ₀ hχ₀
    by_cases h1 : S.card ≤ 1
    · have hS : S = {χ₀} := Finset.card_le_one.mp h1 |> fun h =>
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hχ₀, fun χ hχ => h χ hχ χ₀ hχ₀⟩
      rw [hS, Finset.sum_singleton] at hsum
      exact hsum
    · -- Pick another character χ₁ ∈ S with χ₁ ≠ χ₀
      have hex : ∃ χ₁ ∈ S, χ₁ ≠ χ₀ := by
        by_contra hall
        push Not at hall
        have hsub : S ⊆ {χ₀} := fun χ hχ => Finset.mem_singleton.mpr (hall χ hχ)
        have hle := Finset.card_le_card hsub
        simp at hle
        omega
      rcases hex with ⟨χ₁, hχ₁, hne⟩
      -- Pick t : T with χ₁ t ≠ χ₀ t
      have ht_ex : ∃ t : T, (χ₁ t : k) ≠ (χ₀ t : k) := by
        by_contra hall
        push Not at hall
        apply hne
        ext t
        exact hall t
      rcases ht_ex with ⟨t, ht⟩
      -- Apply (ρ t - (χ₁ t : k) • id) to ∑_{χ ∈ S} f χ = 0
      let S' := S.erase χ₁
      let f' : (T →* kˣ) → V := fun χ => ((χ t : k) - (χ₁ t : k)) • f χ
      have hcard' : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hχ₁
      have hf' : ∀ χ ∈ S', f' χ ∈ weightSpace ρ χ := fun χ hχ =>
        (weightSpace ρ χ).smul_mem _ (hf χ (Finset.mem_of_mem_erase hχ))
      have hsum' : ∑ χ ∈ S', f' χ = 0 := by
        have h0 : ρ t (∑ χ ∈ S, f χ) - (χ₁ t : k) • (∑ χ ∈ S, f χ) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h0
        have hrew : ∑ χ ∈ S, (ρ t (f χ) - (χ₁ t : k) • f χ) = ∑ χ ∈ S, f' χ := by
          refine Finset.sum_congr rfl fun χ hχ => ?_
          rw [hf χ hχ t, ← sub_smul]
        rw [hrew, ← Finset.add_sum_erase _ _ hχ₁] at h0
        have hχ₁_zero : f' χ₁ = 0 := by simp [f']
        rwa [hχ₁_zero, zero_add] at h0
      have hmem' : χ₀ ∈ S' := Finset.mem_erase.mpr ⟨hne.symm, hχ₀⟩
      have h0' := ih S'.card hcard' S' f' rfl hf' hsum' χ₀ hmem'
      have hcoef : (χ₀ t : k) - (χ₁ t : k) ≠ 0 := sub_ne_zero.mpr ht.symm
      exact (smul_eq_zero.mp h0').resolve_left hcoef

-- Direct proof of iSupIndep without needing any extra lemma name:
private lemma weightSpace_iSupIndep' : iSupIndep (weightSpace ρ) := by
  rw [iSupIndep_def]
  intro χ₀
  rw [Submodule.disjoint_def]
  intro v hv0 hvsup
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hvsup
  rcases hvsup with ⟨g, hg, rfl⟩
  -- g : (T →* kˣ) →₀ V with g χ ∈ ⨆ (_ : χ ≠ χ₀), weightSpace ρ χ, and g.sum (fun _ x => x) = v
  have hg_mem : ∀ χ, g χ ∈ weightSpace ρ χ := by
    intro χ
    have h := hg χ
    by_cases hne : χ ≠ χ₀
    · simpa [hne] using h
    · have hbot : (⨆ (_ : χ ≠ χ₀), weightSpace ρ χ) = ⊥ := by simp [hne]
      rw [hbot, Submodule.mem_bot] at h
      rw [h]
      exact (weightSpace ρ χ).zero_mem
  have hg_χ₀ : g χ₀ = 0 := by
    have h := hg χ₀
    simpa using h
  let S : Finset (T →* kˣ) := insert χ₀ g.support
  let f : (T →* kˣ) → V := fun χ => if χ = χ₀ then -(g.sum fun _ x => x) else g χ
  have hf : ∀ χ ∈ S, f χ ∈ weightSpace ρ χ := by
    intro χ _
    dsimp only [f]
    split_ifs with h
    · rw [h]; exact (weightSpace ρ χ₀).neg_mem hv0
    · exact hg_mem χ
  have hsum : ∑ χ ∈ S, f χ = 0 := by
    have hnot : χ₀ ∉ g.support := by simp [Finsupp.mem_support_iff, hg_χ₀]
    rw [Finset.sum_insert hnot]
    simp only [f, ↓reduceIte]
    have hrest : ∑ χ ∈ g.support, (if χ = χ₀ then -(g.sum fun _ x => x) else g χ) =
        g.sum fun _ x => x := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have hne : χ ≠ χ₀ := fun h => hnot (h ▸ hχ)
      simp [hne]
    rw [hrest, neg_add_cancel]
  have h0 := weightSpace_sum_eq_zero_imp ρ S.card S f rfl hf hsum χ₀ (Finset.mem_insert_self χ₀ _)
  simp only [f, ↓reduceIte, neg_eq_zero] at h0
  exact h0

private lemma subrep_weight_split (hdec : IsWeightDecomposable ρ) (W : Subrepresentation ρ) :
    W.toSubmodule = ⨆ χ : T →* kˣ, W.toSubmodule ⊓ weightSpace ρ χ := by
  apply le_antisymm _ (iSup_le fun _ => inf_le_left)
  -- First prove: if ∑_{χ ∈ S} f χ ∈ W with f χ ∈ weightSpace ρ χ, then f χ ∈ W for all χ ∈ S.
  have hcomp_mem : ∀ (n : ℕ) (S : Finset (T →* kˣ)) (f : (T →* kˣ) → V),
      S.card = n →
      (∀ χ ∈ S, f χ ∈ weightSpace ρ χ) →
      (∑ χ ∈ S, f χ) ∈ W.toSubmodule →
      ∀ χ ∈ S, f χ ∈ W.toSubmodule := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S f hcard hf hsum χ₀ hχ₀
      by_cases h1 : S.card ≤ 1
      · have hS : S = {χ₀} := Finset.card_le_one.mp h1 |> fun h =>
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hχ₀, fun χ hχ => h χ hχ χ₀ hχ₀⟩
        rw [hS, Finset.sum_singleton] at hsum
        exact hsum
      · have hex : ∃ χ₁ ∈ S, χ₁ ≠ χ₀ := by
          by_contra hall
          push Not at hall
          have hsub : S ⊆ {χ₀} := fun χ hχ => Finset.mem_singleton.mpr (hall χ hχ)
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        rcases hex with ⟨χ₁, hχ₁, hne⟩
        have ht_ex : ∃ t : T, (χ₁ t : k) ≠ (χ₀ t : k) := by
          by_contra hall
          push Not at hall
          apply hne
          ext t
          exact hall t
        rcases ht_ex with ⟨t, ht⟩
        let S' := S.erase χ₁
        let f' : (T →* kˣ) → V := fun χ => ((χ t : k) - (χ₁ t : k)) • f χ
        have hcard' : S'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hχ₁
        have hf' : ∀ χ ∈ S', f' χ ∈ weightSpace ρ χ := fun χ hχ =>
          (weightSpace ρ χ).smul_mem _ (hf χ (Finset.mem_of_mem_erase hχ))
        have hsum' : (∑ χ ∈ S', f' χ) ∈ W.toSubmodule := by
          have hW : ρ t (∑ χ ∈ S, f χ) - (χ₁ t : k) • (∑ χ ∈ S, f χ) ∈ W.toSubmodule :=
            W.toSubmodule.sub_mem (W.apply_mem_toSubmodule t hsum)
              (W.toSubmodule.smul_mem _ hsum)
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hW
          have hrew : ∑ χ ∈ S, (ρ t (f χ) - (χ₁ t : k) • f χ) = ∑ χ ∈ S, f' χ :=
            Finset.sum_congr rfl fun χ hχ => by rw [hf χ hχ t, ← sub_smul]
          rw [hrew, ← Finset.add_sum_erase _ _ hχ₁] at hW
          have hχ₁_zero : f' χ₁ = 0 := by simp [f']
          rwa [hχ₁_zero, zero_add] at hW
        have hmem' : χ₀ ∈ S' := Finset.mem_erase.mpr ⟨hne.symm, hχ₀⟩
        have h0' := ih S'.card hcard' S' f' rfl hf' hsum' χ₀ hmem'
        have hcoef : (χ₀ t : k) - (χ₁ t : k) ≠ 0 := sub_ne_zero.mpr ht.symm
        have hinv := W.toSubmodule.smul_mem ((χ₀ t : k) - (χ₁ t : k))⁻¹ h0'
        rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at hinv
  intro w hw
  have hw_top : w ∈ ⨆ χ : T →* kˣ, weightSpace ρ χ := by rw [hdec]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hw_top
  rcases hw_top with ⟨g, hg, rfl⟩
  have hmem_all : ∀ χ ∈ g.support, g χ ∈ W.toSubmodule :=
    hcomp_mem g.support.card g.support g rfl (fun χ _ => hg χ) hw
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun χ hχ => ?_
  exact Submodule.mem_iSup_of_mem χ ⟨hmem_all χ hχ, hg χ⟩

private lemma isSemisimple_of_weightDecomposable (hdec : IsWeightDecomposable ρ) :
    Representation.IsSemisimpleRepresentation ρ := by
  rw [isSemisimple_iff_isComplemented]
  intro W
  have hcomp_each : ∀ χ : T →* kˣ,
      ∃ C : Submodule k V, C ≤ weightSpace ρ χ ∧
        (W.toSubmodule ⊓ weightSpace ρ χ) ⊔ C = weightSpace ρ χ ∧
        (W.toSubmodule ⊓ weightSpace ρ χ) ⊓ C = ⊥ := by
    intro χ
    let U : Submodule k (weightSpace ρ χ) :=
      (W.toSubmodule ⊓ weightSpace ρ χ).comap (weightSpace ρ χ).subtype
    obtain ⟨C₀, hdisj, hcodisj⟩ := Submodule.exists_isCompl U
    let C : Submodule k V := C₀.map (weightSpace ρ χ).subtype
    refine ⟨C, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · apply le_antisymm (sup_le inf_le_right (Submodule.map_subtype_le _ _))
      intro v hv
      have h1 : (⟨v, hv⟩ : weightSpace ρ χ) ∈ U ⊔ C₀ := by
        rw [hcodisj.eq_top]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨u, huU, c, hcC, huc⟩
      rw [Submodule.mem_sup]
      exact ⟨u.1, huU, c.1, ⟨c, hcC, rfl⟩, congrArg Subtype.val huc⟩
    · rw [eq_bot_iff]
      intro v ⟨⟨hvW, hvχ⟩, ⟨c, hcC, hcv⟩⟩
      change c.1 = v at hcv
      rw [Submodule.mem_bot]
      have hcU : c ∈ U := by
        show c.1 ∈ W.toSubmodule ⊓ weightSpace ρ χ
        rw [hcv]
        exact ⟨hvW, hvχ⟩
      have hc0 : c ∈ U ⊓ C₀ := ⟨hcU, hcC⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hc0
      rw [← hcv, hc0]
      rfl
  choose C hCle hCsup hCinf using hcomp_each
  let W' : Subrepresentation ρ :=
    mkSubrep ρ (⨆ χ : T →* kˣ, C χ) (fun t v hv => by
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hv
      rcases hv with ⟨g, hg, rfl⟩
      rw [Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun χ _ => ?_
      have hgt : ρ t (g χ) = (χ t : k) • g χ := hCle χ (hg χ) t
      rw [hgt]
      exact Submodule.mem_iSup_of_mem χ ((C χ).smul_mem _ (hg χ)))
  refine ⟨W', ?_, ?_⟩
  · rw [disjoint_iff]
    apply Subrepresentation.ext
    change W.toSubmodule ⊓ W'.toSubmodule = ⊥
    rw [eq_bot_iff]
    intro v ⟨hvW, hvW'⟩
    rw [Submodule.mem_bot]
    change v ∈ W.toSubmodule at hvW
    rw [subrep_weight_split ρ hdec W, Submodule.mem_iSup_iff_exists_finsupp] at hvW
    rcases hvW with ⟨g₁, hg₁, hsum₁⟩
    change v ∈ ⨆ χ, C χ at hvW'
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hvW'
    rcases hvW' with ⟨g₂, hg₂, hsum₂⟩
    let S : Finset (T →* kˣ) := g₁.support ∪ g₂.support
    let f : (T →* kˣ) → V := fun χ => g₁ χ - g₂ χ
    have hf : ∀ χ ∈ S, f χ ∈ weightSpace ρ χ := fun χ _ =>
      (weightSpace ρ χ).sub_mem (hg₁ χ).2 (hCle χ (hg₂ χ))
    have hsum0 : ∑ χ ∈ S, f χ = 0 := by
      simp only [f, Finset.sum_sub_distrib]
      have h1 : ∑ χ ∈ S, g₁ χ = v := by
        rw [← hsum₁, Finsupp.sum]
        symm
        exact Finset.sum_subset Finset.subset_union_left fun χ _ hnot =>
          Finsupp.notMem_support_iff.mp hnot
      have h2 : ∑ χ ∈ S, g₂ χ = v := by
        rw [← hsum₂, Finsupp.sum]
        symm
        exact Finset.sum_subset Finset.subset_union_right fun χ _ hnot =>
          Finsupp.notMem_support_iff.mp hnot
      rw [h1, h2, sub_self]
    have hall0 := weightSpace_sum_eq_zero_imp ρ S.card S f rfl hf hsum0
    rw [← hsum₁, Finsupp.sum]
    refine Finset.sum_eq_zero fun χ hχ => ?_
    have heq : g₁ χ = g₂ χ := sub_eq_zero.mp (hall0 χ (Finset.mem_union_left _ hχ))
    have hmem : g₁ χ ∈ (W.toSubmodule ⊓ weightSpace ρ χ) ⊓ C χ :=
      ⟨hg₁ χ, heq ▸ hg₂ χ⟩
    rw [hCinf χ, Submodule.mem_bot] at hmem
    exact hmem
  · rw [codisjoint_iff]
    apply Subrepresentation.ext
    change W.toSubmodule ⊔ W'.toSubmodule = ⊤
    rw [eq_top_iff, ← hdec]
    refine iSup_le fun χ => ?_
    rw [← hCsup χ]
    exact sup_le (le_trans inf_le_left le_sup_left) (le_trans (le_iSup C χ) le_sup_right)

end Part2

-- Part 3: Reductive assembly in characteristic zero.
section Part3

variable {k G V : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

-- (3a) Descent from finite-index normal subgroup N ⊴ G via coset Reynolds averaging.
private lemma descent_normal (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (hN : Representation.IsSemisimpleRepresentation (ρ.comp N.subtype)) :
    Representation.IsSemisimpleRepresentation ρ := by
  rw [isSemisimple_iff_exists_proj] at hN ⊢
  intro W
  let W_N : Subrepresentation (ρ.comp N.subtype) :=
    mkSubrep (ρ.comp N.subtype) W.toSubmodule (fun n v hv => W.apply_mem_toSubmodule n.1 hv)
  obtain ⟨π₀, hmem₀, hid₀, heqv₀⟩ := hN W_N
  -- For g : G, define avgTerm g v = ρ g (π₀ (ρ g⁻¹ v)), which depends only on the coset g N.
  let avgTerm : G → (V →ₗ[k] V) := fun g =>
    (ρ g).comp (π₀.comp (ρ g⁻¹))
  have hcoset : ∀ g₁ g₂ : G, (g₁ : G ⧸ N) = (g₂ : G ⧸ N) → avgTerm g₁ = avgTerm g₂ := by
    intro g₁ g₂ hq
    rw [QuotientGroup.eq] at hq
    obtain ⟨n, rfl⟩ : ∃ n : N, g₂ = g₁ * n.1 := ⟨⟨g₁⁻¹ * g₂, hq⟩, by simp⟩
    ext v
    simp only [avgTerm, LinearMap.comp_apply]
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have h1 : π₀ (ρ n.1⁻¹ (ρ g₁⁻¹ v)) = ρ n.1⁻¹ (π₀ (ρ g₁⁻¹ v)) :=
      heqv₀ n⁻¹ (ρ g₁⁻¹ v)
    rw [h1]
    have h2 : ρ n.1 (ρ n.1⁻¹ (π₀ (ρ g₁⁻¹ v))) = π₀ (ρ g₁⁻¹ v) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [h2]
  let avgQuot : G ⧸ N → (V →ₗ[k] V) := Quotient.lift avgTerm (fun g₁ g₂ h =>
    hcoset g₁ g₂ (Quotient.sound h))
  have hcard_ne : (Fintype.card (G ⧸ N) : k) ≠ 0 := by
    have hpos : 0 < Fintype.card (G ⧸ N) := Fintype.card_pos
    exact_mod_cast hpos.ne'
  let π : V →ₗ[k] V := (Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, avgQuot q
  refine ⟨π, ?_, ?_, ?_⟩
  · intro v
    simp only [π, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
    refine W.toSubmodule.smul_mem _ (Submodule.sum_mem _ fun q _ => ?_)
    rcases Quotient.exists_rep q with ⟨g, rfl⟩
    change ρ g (π₀ (ρ g⁻¹ v)) ∈ W.toSubmodule
    exact W.apply_mem_toSubmodule g (hmem₀ (ρ g⁻¹ v))
  · intro w hw
    simp only [π, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
    have hsum : ∑ q : G ⧸ N, avgQuot q w = ∑ _ : G ⧸ N, w := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases Quotient.exists_rep q with ⟨g, rfl⟩
      change ρ g (π₀ (ρ g⁻¹ w)) = w
      rw [hid₀ (ρ g⁻¹ w) (W.apply_mem_toSubmodule g⁻¹ hw),
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  · intro h v
    simp only [π, LinearMap.smul_apply, map_smul, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    congr 1
    -- Reindex the sum by q ↦ h * q
    let e : G ⧸ N ≃ G ⧸ N := Equiv.mulLeft (h : G ⧸ N)
    rw [← Equiv.sum_comp e (fun q => avgQuot q (ρ h v))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases Quotient.exists_rep q with ⟨g, rfl⟩
    change avgQuot ((h * g : G) : G ⧸ N) (ρ h v) = ρ h (avgQuot (g : G ⧸ N) v)
    change ρ (h * g) (π₀ (ρ (h * g)⁻¹ (ρ h v))) = ρ h (ρ g (π₀ (ρ g⁻¹ v)))
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

-- (3b) Central-torus × semisimple product (G = T · S).
private lemma product_torus_semisimple (T S : Subgroup G)
    (hgen : T ⊔ S = ⊤)
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, t * s = s * t)
    (hT : IsWeightDecomposable (ρ.comp T.subtype))
    (hS : Representation.IsSemisimpleRepresentation (ρ.comp S.subtype)) :
    Representation.IsSemisimpleRepresentation ρ := by
  rw [isSemisimple_iff_isComplemented]
  intro W
  let ρT := ρ.comp T.subtype
  let ρS := ρ.comp S.subtype
  let W_T : Subrepresentation ρT :=
    mkSubrep ρT W.toSubmodule (fun t v hv => W.apply_mem_toSubmodule t.1 hv)
  -- Each weightSpace ρT χ is S-invariant because T and S commute.
  have hVχ_S : ∀ χ : T →* kˣ, ∀ (s : S) (v : V), v ∈ weightSpace ρT χ → ρS s v ∈ weightSpace ρT χ := by
    intro χ s v hv t
    change ρ t.1 (ρ s.1 v) = (χ t : k) • ρ s.1 v
    rw [← Module.End.mul_apply, ← map_mul, hcomm t.1 t.2 s.1 s.2, map_mul, Module.End.mul_apply]
    have hvt : ρ t.1 v = (χ t : k) • v := hv t
    rw [hvt, map_smul]
  -- For each χ, W ⊓ weightSpace ρT χ has an S-invariant complement C χ ≤ weightSpace ρT χ.
  have hcomp_each : ∀ χ : T →* kˣ,
      ∃ C : Submodule k V, C ≤ weightSpace ρT χ ∧
        (∀ (s : S) (v : V), v ∈ C → ρS s v ∈ C) ∧
        (W.toSubmodule ⊓ weightSpace ρT χ) ⊔ C = weightSpace ρT χ ∧
        (W.toSubmodule ⊓ weightSpace ρT χ) ⊓ C = ⊥ := by
    intro χ
    let Vχ : Subrepresentation ρS := mkSubrep ρS (weightSpace ρT χ) (hVχ_S χ)
    have hVχ_ss : Representation.IsSemisimpleRepresentation Vχ.toRepresentation :=
      isSemisimple_subrep ρS hS Vχ
    rw [isSemisimple_iff_isComplemented] at hVχ_ss
    let U : Subrepresentation Vχ.toRepresentation :=
      mkSubrep Vχ.toRepresentation
        ((W.toSubmodule ⊓ weightSpace ρT χ).comap (weightSpace ρT χ).subtype)
        (fun s v hv => ⟨W.apply_mem_toSubmodule s.1 hv.1, hVχ_S χ s v.1 hv.2⟩)
    obtain ⟨C₀, hdisj, hcodisj⟩ := hVχ_ss U
    let C : Submodule k V := C₀.toSubmodule.map (weightSpace ρT χ).subtype
    refine ⟨C, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
    · intro s v hv
      rcases hv with ⟨c, hcC, rfl⟩
      exact ⟨⟨ρS s c.1, hVχ_S χ s c.1 c.2⟩, C₀.apply_mem_toSubmodule s hcC, rfl⟩
    · apply le_antisymm (sup_le inf_le_right (Submodule.map_subtype_le _ _))
      intro v hv
      have h1 : (⟨v, hv⟩ : Vχ.toSubmodule) ∈ U.toSubmodule ⊔ C₀.toSubmodule := by
        have htop : U.toSubmodule ⊔ C₀.toSubmodule = ⊤ :=
          congrArg Subrepresentation.toSubmodule hcodisj.eq_top
        rw [htop]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨u, huU, c, hcC, huc⟩
      rw [Submodule.mem_sup]
      exact ⟨u.1, huU, c.1, ⟨c, hcC, rfl⟩, congrArg Subtype.val huc⟩
    · rw [eq_bot_iff]
      intro v ⟨⟨hvW, hvχ⟩, ⟨c, hcC, hcv⟩⟩
      change c.1 = v at hcv
      rw [Submodule.mem_bot]
      have hcU : (c : Vχ.toSubmodule) ∈ U.toSubmodule := by
        show c.1 ∈ W.toSubmodule ⊓ weightSpace ρT χ
        rw [hcv]; exact ⟨hvW, hvχ⟩
      have hbot : U.toSubmodule ⊓ C₀.toSubmodule = ⊥ :=
        congrArg Subrepresentation.toSubmodule hdisj.eq_bot
      have hc0 : (c : Vχ.toSubmodule) = 0 := by
        have hmem : (c : Vχ.toSubmodule) ∈ (⊥ : Submodule k Vχ.toSubmodule) := by
          rw [← hbot]; exact ⟨hcU, hcC⟩
        exact (Submodule.mem_bot k).mp hmem
      rw [← hcv, hc0]; rfl
  choose C hCle hCS hCsup hCinf using hcomp_each
  let U : Submodule k V := ⨆ χ : T →* kˣ, C χ
  have hUT : ∀ t ∈ T, ∀ v ∈ U, ρ t v ∈ U := by
    intro t ht v hv
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hv
    rcases hv with ⟨g, hg, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun χ _ => ?_
    have hgt : ρ t (g χ) = (χ ⟨t, ht⟩ : k) • g χ := hCle χ (hg χ) ⟨t, ht⟩
    rw [hgt]
    exact Submodule.mem_iSup_of_mem χ ((C χ).smul_mem _ (hg χ))
  have hUS : ∀ s ∈ S, ∀ v ∈ U, ρ s v ∈ U := by
    intro s hs v hv
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hv
    rcases hv with ⟨g, hg, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun χ _ => ?_
    exact Submodule.mem_iSup_of_mem χ (hCS χ ⟨s, hs⟩ (g χ) (hg χ))
  have hUG : ∀ g : G, ∀ v ∈ U, ρ g v ∈ U := by
    -- The stabilizer {g : G | ∀ v ∈ U, ρ g v ∈ U ∧ ρ g⁻¹ v ∈ U} is a subgroup containing T and S!
    let H : Subgroup G :=
      { carrier := {g : G | (∀ v ∈ U, ρ g v ∈ U) ∧ (∀ v ∈ U, ρ g⁻¹ v ∈ U)}
        mul_mem' := fun ha hb =>
          ⟨fun v hv => by rw [map_mul]; exact ha.1 _ (hb.1 v hv),
           fun v hv => by rw [mul_inv_rev, map_mul]; exact hb.2 _ (ha.2 v hv)⟩
        one_mem' := ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
        inv_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩ }
    have hTH : T ≤ H := fun t ht => ⟨hUT t ht, hUT t⁻¹ (T.inv_mem ht)⟩
    have hSH : S ≤ H := fun s hs => ⟨hUS s hs, hUS s⁻¹ (S.inv_mem hs)⟩
    have hHtop : H = ⊤ := eq_top_iff.mpr (hgen ▸ sup_le hTH hSH)
    intro g v hv
    have hgH : g ∈ H := by rw [hHtop]; trivial
    exact hgH.1 v hv
  let W' : Subrepresentation ρ := mkSubrep ρ U hUG
  refine ⟨W', ?_, ?_⟩
  · rw [disjoint_iff]
    apply Subrepresentation.ext
    change W.toSubmodule ⊓ W'.toSubmodule = ⊥
    rw [eq_bot_iff]
    intro v ⟨hvW, hvW'⟩
    rw [Submodule.mem_bot]
    have hvWT : v ∈ W_T.toSubmodule := hvW
    rw [subrep_weight_split ρT hT W_T, Submodule.mem_iSup_iff_exists_finsupp] at hvWT
    rcases hvWT with ⟨g₁, hg₁, hsum₁⟩
    change v ∈ ⨆ χ, C χ at hvW'
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hvW'
    rcases hvW' with ⟨g₂, hg₂, hsum₂⟩
    let S' : Finset (T →* kˣ) := g₁.support ∪ g₂.support
    let f : (T →* kˣ) → V := fun χ => g₁ χ - g₂ χ
    have hf : ∀ χ ∈ S', f χ ∈ weightSpace ρT χ := fun χ _ =>
      (weightSpace ρT χ).sub_mem (hg₁ χ).2 (hCle χ (hg₂ χ))
    have hsum0 : ∑ χ ∈ S', f χ = 0 := by
      simp only [f, Finset.sum_sub_distrib]
      have h1 : ∑ χ ∈ S', g₁ χ = v := by
        rw [← hsum₁, Finsupp.sum]
        symm
        exact Finset.sum_subset Finset.subset_union_left fun χ _ hnot =>
          Finsupp.notMem_support_iff.mp hnot
      have h2 : ∑ χ ∈ S', g₂ χ = v := by
        rw [← hsum₂, Finsupp.sum]
        symm
        exact Finset.sum_subset Finset.subset_union_right fun χ _ hnot =>
          Finsupp.notMem_support_iff.mp hnot
      rw [h1, h2, sub_self]
    have hall0 := weightSpace_sum_eq_zero_imp ρT S'.card S' f rfl hf hsum0
    rw [← hsum₁, Finsupp.sum]
    refine Finset.sum_eq_zero fun χ hχ => ?_
    have heq : g₁ χ = g₂ χ := sub_eq_zero.mp (hall0 χ (Finset.mem_union_left _ hχ))
    have hmem : g₁ χ ∈ (W.toSubmodule ⊓ weightSpace ρT χ) ⊓ C χ :=
      ⟨hg₁ χ, heq ▸ hg₂ χ⟩
    rw [hCinf χ, Submodule.mem_bot] at hmem
    exact hmem
  · rw [codisjoint_iff]
    apply Subrepresentation.ext
    change W.toSubmodule ⊔ W'.toSubmodule = ⊤
    rw [eq_top_iff, ← hT]
    refine iSup_le fun χ => ?_
    rw [← hCsup χ]
    exact sup_le (le_trans inf_le_left le_sup_left) (le_trans (le_iSup C χ) le_sup_right)

end Part3

-- Part 4: Essentiality of characteristic zero.
private theorem part4 (p : ℕ) [hp : Fact (Nat.Prime p)] (k : Type) [Field k] [CharP k p] :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (ρ : Representation k G (k × k)),
      ¬ Representation.IsSemisimpleRepresentation ρ := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let G := Multiplicative (ZMod p)
  -- Upper triangular unipotent representation: g • (x, y) = (x + (g.toAdd.val : k) * y, y)
  let action : G → (k × k →ₗ[k] k × k) := fun g =>
    { toFun := fun v => (v.1 + ((Multiplicative.toAdd g).val : k) * v.2, v.2)
      map_add' := fun u v => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c v => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hcast_add : ∀ a b : ZMod p, (((a + b).val : ℕ) : k) = (a.val : k) + (b.val : k) := by
    intro a b
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    have hdiv : a.val + b.val = (a.val + b.val) % p + p * ((a.val + b.val) / p) :=
      (Nat.mod_add_div (a.val + b.val) p).symm
    have hcast : ((a.val + b.val : ℕ) : k) =
        (((a.val + b.val) % p + p * ((a.val + b.val) / p) : ℕ) : k) :=
      congrArg (Nat.cast : ℕ → k) hdiv
    push_cast at hcast
    rw [CharP.cast_eq_zero k p, zero_mul, add_zero] at hcast
    rw [hmod, ← hcast]
  let ρ : Representation k G (k × k) :=
    { toFun := action
      map_one' := by
        apply LinearMap.ext
        rintro ⟨x, y⟩
        ext <;> simp [action]
      map_mul' := fun g h => by
        apply LinearMap.ext
        rintro ⟨x, y⟩
        ext
        · change x + (((Multiplicative.toAdd g + Multiplicative.toAdd h).val : ℕ) : k) * y =
            (x + ((Multiplicative.toAdd h).val : k) * y) + ((Multiplicative.toAdd g).val : k) * y
          rw [hcast_add]
          ring
        · rfl }
  refine ⟨G, inferInstance, Fintype.ofEquiv (ZMod p) Multiplicative.ofAdd, ρ, fun hss => ?_⟩
  rw [isSemisimple_iff_exists_proj] at hss
  let W : Subrepresentation ρ :=
    mkSubrep ρ (LinearMap.ker (LinearMap.snd k k k)) (fun g v hv => by
      change v.2 = 0 at hv
      change v.2 = 0
      exact hv)
  obtain ⟨π, hmem, hid, heqv⟩ := hss W
  let g1 : G := Multiplicative.ofAdd (1 : ZMod p)
  have hg1_val : ((Multiplicative.toAdd g1).val : k) = 1 := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [g1, h1]
  have h01 : ρ g1 (0, 1) = (1, 0) + (0, 1) := by
    ext
    · change 0 + ((Multiplicative.toAdd g1).val : k) * 1 = 1 + 0
      rw [hg1_val]; ring
    · simp [ρ, action]
  have h10_mem : ((1, 0) : k × k) ∈ W.toSubmodule := rfl
  have hπ_10 : π (1, 0) = (1, 0) := hid (1, 0) h10_mem
  have hπ_01_2 : (π (0, 1)).2 = 0 := hmem (0, 1)
  have heq1 : π (ρ g1 (0, 1)) = (1, 0) + π (0, 1) := by
    rw [h01, map_add, hπ_10]
  have heq2 : ρ g1 (π (0, 1)) = π (0, 1) := by
    ext
    · change (π (0, 1)).1 + ((Multiplicative.toAdd g1).val : k) * (π (0, 1)).2 = (π (0, 1)).1
      rw [hπ_01_2, mul_zero, add_zero]
    · rfl
  have hcontra : (1 : k) + (π (0, 1)).1 = (π (0, 1)).1 := by
    have h := congrArg Prod.fst (heq1.symm.trans ((heqv g1 (0, 1)).trans heq2))
    exact h
  have h10 : (1 : k) = 0 := by
    have := add_right_cancel (by simpa using hcontra : (1 : k) + (π (0, 1)).1 = 0 + (π (0, 1)).1)
    exact this
  exact one_ne_zero h10

theorem main_proof : type_of% @OMA.S_mo_229414.main := by
  refine ⟨?_, ?_, ?_, part4⟩
  · intro k G V _ _ _ _ ρ
    exact ⟨isSemisimple_iff_exists_proj ρ, isSemisimple_subrep ρ⟩
  · intro k T V _ _ _ _ ρ
    exact ⟨weightSpace_iSupIndep' ρ, fun hdec =>
      ⟨subrep_weight_split ρ hdec, isSemisimple_of_weightDecomposable ρ hdec⟩⟩
  · intro k G V _ _ _ _ _ ρ
    refine ⟨fun N _ _ hN => descent_normal ρ N hN,
      fun T S hgen hcomm hT hS => product_torus_semisimple ρ T S hgen hcomm hT hS,
      fun G₀ _ _ T S hgen hcomm hT hS =>
        descent_normal ρ G₀ (product_torus_semisimple (ρ.comp G₀.subtype) T S hgen hcomm hT hS)⟩

end MO229414Proof

theorem OMA.solution : type_of% @OMA.S_mo_229414.main := MO229414Proof.main_proof
