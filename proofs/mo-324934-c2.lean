import OMAStatements.S_mo_324934_c2
import Mathlib

namespace P1Q
open OMA.S_mo_324934_c2 Cardinal

theorem card_le {X : Set ℝ} (h : QSet X) : 2 ^ #X ≤ 𝔠 := by
  choose C hC hCX using fun A : Set.powerset X => h A.1 A.2
  have hmeas : ∀ A, MeasurableSet (C A) := by
    intro A
    obtain ⟨K, hK, e⟩ := hC A
    rw [e]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hinj : Function.Injective (fun A => (⟨C A, hmeas A⟩ : {t : Set ℝ | MeasurableSet t})) := by
    intro A B hAB
    have : C A = C B := congrArg Subtype.val hAB
    apply Subtype.ext
    rw [← hCX A, ← hCX B, this]
  have h1 := mk_le_of_injective hinj
  rw [mk_powerset] at h1
  refine h1.trans ?_
  obtain ⟨b, hb, hgen⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
  have := MeasurableSpace.cardinal_measurableSet_le_continuum (hb.le_aleph0.trans aleph0_le_continuum)
  rw [← hgen] at this
  exact this

theorem sigma_of_countable {P : Type} [TopologicalSpace P] {A : Set P} (hA : A.Countable) :
    OMA.S_mo_324934_c2.IsSigmaCompact A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp⟩
  · obtain ⟨g, rfl⟩ := hA.exists_eq_range hne
    exact ⟨fun n => {g n}, fun _ => isCompact_singleton, by ext; simp [eq_comm]⟩

theorem univ_of_countable {X : Set ℝ} (hX : X.Countable) : UniversalQSet X := by
  intro P _ _ f _ hf A hA
  exact ⟨A, sigma_of_countable ((hX.preimage hf).mono hA), Set.inter_eq_left.mpr hA⟩

theorem strong_of_univ {X : Set ℝ} (h : UniversalQSet X) : StrongQSet X := by
  intro P hP A hA
  exact h P Subtype.val continuous_subtype_val Subtype.val_injective A hA

theorem q_of_strong {X : Set ℝ} (h : StrongQSet X) : QSet X := by
  intro A hA
  obtain ⟨C, ⟨K, hK, rfl⟩, e⟩ := h Set.univ isClosed_univ.polishSpace (Subtype.val ⁻¹' A)
    (Set.preimage_mono hA)
  refine ⟨Subtype.val '' ⋃ n, K n, ⟨fun n => Subtype.val '' K n,
    fun n => (hK n).image continuous_subtype_val, Set.image_iUnion⟩, ?_⟩
  ext x
  have := Set.ext_iff.mp e ⟨x, trivial⟩
  simpa using this

theorem bound_mono {Φ Ψ : Set ℝ → Prop} (h : ∀ X, Φ X → Ψ X) : bound Φ ≤ bound Ψ := by
  have hne : {κ : Cardinal.{0} | ∀ X : Set ℝ, κ ≤ #X → ¬ Ψ X}.Nonempty := by
    refine ⟨Order.succ 𝔠, fun X hX => absurd hX (not_le.mpr ?_)⟩
    exact Order.lt_succ_of_le ((mk_set_le X).trans mk_real.le)
  exact csInf_le' fun X hX hΦ => csInf_mem hne X hX (h X hΦ)

theorem countable_of_q (hc : (𝔠 : Cardinal.{0}) < 2 ^ (ℵ₁ : Cardinal.{0})) {X : Set ℝ} (h : QSet X) : X.Countable := by
  by_contra hX
  have h1 : ℵ₁ ≤ #X := by
    rw [← succ_aleph0, Order.succ_le_iff, ← not_le]
    exact fun h => hX (le_aleph0_iff_set_countable.mp h)
  exact absurd (card_le h) (not_le.mpr (hc.trans_le (power_le_power_left two_ne_zero h1)))

theorem bound_eq (Φ : Set ℝ → Prop) (h1 : ∀ X : Set ℝ, X.Countable → Φ X)
    (h2 : ∀ X, Φ X → X.Countable) : bound Φ = ℵ₁ := by
  have hmem : ∀ X : Set ℝ, ℵ₁ ≤ #X → ¬ Φ X := by
    intro X hX hΦ
    have := le_aleph0_iff_set_countable.mpr (h2 X hΦ)
    exact absurd (hX.trans this) (not_le.mpr aleph0_lt_aleph_one)
  refine le_antisymm (csInf_le' (s := {κ : Cardinal.{0} | ∀ X : Set ℝ, κ ≤ #X → ¬ Φ X}) hmem) ?_
  refine le_csInf ⟨_, hmem⟩ fun κ hκ => ?_
  by_contra hlt
  rw [not_le, ← succ_aleph0, Order.lt_succ_iff] at hlt
  have hcount : (Set.range ((↑) : ℕ → ℝ)).Countable := Set.countable_range _
  refine hκ _ ?_ (h1 _ hcount)
  rwa [mk_range_eq _ Nat.cast_injective, mk_nat]

theorem q0_eq (hc : (𝔠 : Cardinal.{0}) < 2 ^ (ℵ₁ : Cardinal.{0})) : q₀ = ℵ₁ := by
  obtain ⟨X, hX⟩ : ∃ X : Set ℝ, #X = ℵ₁ := by
    have : ℵ₁ ≤ #ℝ := by rw [mk_real]; exact aleph_one_le_continuum
    exact le_mk_iff_exists_set.mp this
  have hmem : ¬ QSet X ∧ #X = ℵ₁ := by
    refine ⟨fun h => ?_, hX⟩
    have := le_aleph0_iff_set_countable.mpr (countable_of_q hc h)
    rw [hX] at this
    exact absurd this (not_le.mpr aleph0_lt_aleph_one)
  refine le_antisymm (csInf_le' (s := {κ : Cardinal.{0} | ∃ X : Set ℝ, ¬ QSet X ∧ #X = κ}) ⟨X, hmem⟩) ?_
  refine le_csInf ⟨_, X, hmem⟩ ?_
  rintro κ ⟨Y, hY, rfl⟩
  rw [← succ_aleph0, Order.succ_le_iff, ← not_le]
  exact fun h => hY (q_of_strong (strong_of_univ (univ_of_countable (le_aleph0_iff_set_countable.mp h))))

end P1Q

open P1Q OMA.S_mo_324934_c2 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_324934_c2.main := by
  refine ⟨fun X h => card_le h, ⟨bound_mono fun _ => strong_of_univ, bound_mono fun _ => q_of_strong, ?_⟩,
    fun hc => ⟨q0_eq hc, ?_, ?_, ?_⟩⟩
  · have hne : {κ : Cardinal.{0} | 𝔠 < 2 ^ κ}.Nonempty := ⟨𝔠, cantor 𝔠⟩
    refine csInf_le' fun X hX hq => ?_
    exact absurd (card_le hq)
      (not_le.mpr ((csInf_mem hne).trans_le (power_le_power_left two_ne_zero hX)))
  · exact bound_eq _ (fun _ => univ_of_countable)
      fun _ h => countable_of_q hc (q_of_strong (strong_of_univ h))
  · exact bound_eq _ (fun _ h => strong_of_univ (univ_of_countable h))
      fun _ h => countable_of_q hc (q_of_strong h)
  · exact bound_eq _ (fun _ h => q_of_strong (strong_of_univ (univ_of_countable h)))
      fun _ h => countable_of_q hc h
