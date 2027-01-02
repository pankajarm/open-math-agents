import OMAStatements.S_mo_140595_c2
import Mathlib

namespace W140595

open Cardinal Ordinal Filter Topology OMA.S_mo_140595_c2

abbrev W : Type := (ω₁ : Ordinal.{0}).ToType

theorem mk_W : #W = ℵ₁ := by
  rw [mk_toType, card_omega]

theorem bound_of_countable (S : Set W) (hS : S.Countable) : ∃ a : W, ∀ b ∈ S, b < a := by
  rw [← not_isCofinal_iff]
  intro hcof
  have h1 : Order.cof W ≤ #S := Order.cof_le hcof
  have h2 : Order.cof W = ℵ₁ := by
    rw [cof_toType, cof_omega_one]
  have h3 : #S < ℵ₁ := (Cardinal.countable_iff_lt_aleph_one S).1 hS
  rw [h2] at h1
  exact absurd (lt_of_le_of_lt h1 h3) (lt_irrefl _)

instance : Nonempty W := by
  obtain ⟨a, -⟩ := bound_of_countable ∅ Set.countable_empty
  exact ⟨a⟩

theorem psiAt_le {X : Type} [TopologicalSpace X] [T1Space X] (Y : Set X) (y : X) (hy : y ∈ Y)
    (hY : #Y ≤ ℵ₁) : psiAt Y y ≤ ℵ₁ := by
  let 𝒰 : Set (Set X) := (fun z : X => ({z}ᶜ : Set X)) '' (Y \ {y})
  have hmem : #𝒰 ∈ {κ | ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ y ∈ U) ∧
      ⋂₀ 𝒰 ∩ Y = {y} ∧ #𝒰 = κ} := by
    refine ⟨𝒰, ?_, ?_, rfl⟩
    · rintro U ⟨z, ⟨hzY, hzy⟩, rfl⟩
      refine ⟨isOpen_compl_singleton, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hzy (h ▸ rfl)
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, hwY⟩
        by_contra hne
        have := hw {w}ᶜ ⟨w, ⟨hwY, hne⟩, rfl⟩
        exact this rfl
      · rintro rfl
        refine ⟨?_, hy⟩
        rintro U ⟨z, ⟨hzY, hzy⟩, rfl⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact fun h => hzy (h ▸ rfl)
  have hle : #𝒰 ≤ ℵ₁ := by
    calc #𝒰 ≤ #(Y \ {y} : Set X) := mk_image_le
      _ ≤ #Y := mk_le_mk_of_subset Set.sdiff_subset
      _ ≤ ℵ₁ := hY
  exact (csInf_le' hmem).trans hle

theorem le_psiAt {X : Type} [TopologicalSpace X] (s : W → X) (x : X)
    (hx : x ∉ Set.range s) (hs : Tendsto s atTop (𝓝 x)) (hne : ∃ κ, κ ∈ {κ | ∃ 𝒰 : Set (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ x ∈ U) ∧ ⋂₀ 𝒰 ∩ insert x (Set.range s) = {x} ∧ #𝒰 = κ}) :
    ℵ₁ ≤ psiAt (insert x (Set.range s)) x := by
  apply le_csInf hne
  rintro κ ⟨𝒰, hU, hI, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have hc : 𝒰.Countable := (Cardinal.countable_iff_lt_aleph_one 𝒰).2 hlt
  have hev : ∀ U : 𝒰, ∃ β : W, ∀ α, β ≤ α → s α ∈ (U : Set X) := by
    intro U
    have hUn : (U : Set X) ∈ 𝓝 x := (hU U U.2).1.mem_nhds (hU U U.2).2
    exact mem_atTop_sets.1 (hs hUn)
  choose β hβ using hev
  have : Countable 𝒰 := hc.to_subtype
  obtain ⟨a, ha⟩ := bound_of_countable (Set.range β) (Set.countable_range β)
  have hin : s a ∈ ⋂₀ 𝒰 ∩ insert x (Set.range s) := by
    refine ⟨?_, Set.mem_insert_of_mem _ ⟨a, rfl⟩⟩
    intro U hUm
    exact hβ ⟨U, hUm⟩ a (ha _ ⟨⟨U, hUm⟩, rfl⟩).le
  rw [hI] at hin
  exact hx ⟨a, hin⟩

theorem card_Y {X : Type} (s : W → X) (x : X) (hinj : Function.Injective s)
    (hx : x ∉ Set.range s) : #(insert x (Set.range s) : Set X) = ℵ₁ := by
  rw [mk_insert hx, mk_range_eq s hinj, mk_W]
  exact add_one_of_aleph0_le aleph0_lt_aleph_one.le

end W140595

open W140595 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_140595_c2.main := by
  intro X _ _ _ s x hinj hx hs
  have hcard := card_Y s x hinj hx
  refine ⟨hcard, ?_⟩
  set Y : Set X := insert x (Set.range s) with hYdef
  have hle : ∀ y : Y, OMA.S_mo_140595_c2.psiAt Y (y : X) ≤ ℵ₁ :=
    fun y => psiAt_le Y y y.2 hcard.le
  have hne : ∃ κ, κ ∈ {κ | ∃ 𝒰 : Set (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ x ∈ U) ∧ ⋂₀ 𝒰 ∩ Y = {x} ∧ Cardinal.mk 𝒰 = κ} := by
    let 𝒰 : Set (Set X) := (fun z : X => ({z}ᶜ : Set X)) '' (Y \ {x})
    refine ⟨Cardinal.mk 𝒰, 𝒰, ?_, ?_, rfl⟩
    · rintro U ⟨z, ⟨hzY, hzy⟩, rfl⟩
      refine ⟨isOpen_compl_singleton, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hzy (h ▸ rfl)
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, hwY⟩
        by_contra hne
        exact (hw {w}ᶜ ⟨w, ⟨hwY, hne⟩, rfl⟩) rfl
      · rintro rfl
        refine ⟨?_, Set.mem_insert _ _⟩
        rintro U ⟨z, ⟨hzY, hzy⟩, rfl⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact fun h => hzy (h ▸ rfl)
  have hge : ℵ₁ ≤ OMA.S_mo_140595_c2.psiAt Y x := le_psiAt s x hx hs hne
  apply le_antisymm
  · exact ciSup_le' hle
  · have hbdd : BddAbove (Set.range fun y : Y => OMA.S_mo_140595_c2.psiAt Y (y : X)) :=
      ⟨ℵ₁, by rintro _ ⟨y, rfl⟩; exact hle y⟩
    exact le_ciSup_of_le hbdd ⟨x, Set.mem_insert _ _⟩ hge
