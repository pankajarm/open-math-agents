import OMAStatements.S_mo_441396_c2
import Mathlib

namespace P441396
open Cardinal MeasureTheory

lemma rank {α : Type} (c : Cardinal.{0}) (hc : ℵ₀ ≤ c) (h : #α ≤ Order.succ c) :
    ∃ g : α → Ordinal.{0}, ∀ a, #{b | g b ≤ g a} ≤ c := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq α
  refine ⟨fun a => Ordinal.typein r a, fun a => ?_⟩
  have h1 : #{b | r b a} ≤ c := by
    have h2 := Cardinal.card_typein_lt a hr
    rw [Ordinal.card_typein] at h2
    exact Order.lt_succ_iff.mp (lt_of_lt_of_le h2 h)
  have h3 : {b | Ordinal.typein r b ≤ Ordinal.typein r a} ⊆ insert a {b | r b a} := by
    intro b hb
    rcases trichotomous_of r b a with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd ((Ordinal.typein_lt_typein r).2 h) (not_lt.2 hb)
  calc _ ≤ #(insert a {b | r b a} : Set α) := Cardinal.mk_le_mk_of_subset h3
    _ ≤ #{b | r b a} + 1 := Cardinal.mk_insert_le
    _ ≤ c + c := add_le_add h1 (one_le_aleph0.trans hc)
    _ = c := Cardinal.add_eq_self hc

lemma succ1 : aleph 1 = Order.succ ℵ₀ := by
  rw [← aleph_zero, Cardinal.succ_aleph]; congr 1; simp
lemma succ2 : aleph 2 = Order.succ (aleph 1) := by
  rw [Cardinal.succ_aleph, one_add_one_eq_two]
lemma succ3 : aleph 3 = Order.succ (aleph 2) := by
  rw [Cardinal.succ_aleph, two_add_one_eq_three]

lemma cover (J : Set ℝ → Prop)
    (hU : ∀ (ι : Type) (F : ι → Set ℝ), Countable ι → (∀ i, J (F i)) → J (⋃ i, F i))
    (hT : ∀ (M : Set ℝ) (a : ℝ), J M → J {x | x - a ∈ M})
    (M S : Set ℝ) (hM : J M) (hS : #S ≤ aleph 1) (hc : ∀ x, ∃ a ∈ S, x - a ∈ M)
    (hA : ∀ f : ℝ → Set ℝ, (∀ x, J (f x)) → ∃ x y : ℝ, x ∉ f y ∧ y ∉ f x) : False := by
  obtain ⟨g, hg⟩ := rank (α := S) ℵ₀ le_rfl (succ1 ▸ hS)
  choose t ht htM using hc
  let T : ℝ → S := fun x => ⟨t x, ht x⟩
  obtain ⟨x, y, h1, h2⟩ := hA (fun y => ⋃ i : {b | g b ≤ g (T y)}, {x | x - (i.1 : ℝ) ∈ M})
    (fun y => hU _ _ (Cardinal.mk_le_aleph0_iff.1 (hg (T y))) (fun i => hT M _ hM))
  rcases le_total (g (T x)) (g (T y)) with h | h
  · exact h1 (Set.mem_iUnion.2 ⟨⟨T x, h⟩, htM x⟩)
  · exact h2 (Set.mem_iUnion.2 ⟨⟨T y, h⟩, htM y⟩)

lemma nullT (M : Set ℝ) (a : ℝ) (h : volume M = 0) : volume {x | x - a ∈ M} = 0 := by
  have := measure_preimage_add_right (volume : Measure ℝ) (-a) M
  simpa [Set.preimage, sub_eq_add_neg, h] using this

lemma meagreT (M : Set ℝ) (a : ℝ) (h : IsMeagre M) : IsMeagre {x | x - a ∈ M} :=
  h.preimage_of_isOpenMap (Homeomorph.subRight a).continuous (Homeomorph.subRight a).isOpenMap

lemma nullR (M : Set ℝ) (a : ℝ) (h : volume M = 0) : volume {x | a - x ∈ M} = 0 := by
  exact ((volume : Measure ℝ).measurePreserving_sub_left a).quasiMeasurePreserving.preimage_null h

lemma meagreR (M : Set ℝ) (a : ℝ) (h : IsMeagre M) : IsMeagre {x | a - x ∈ M} :=
  h.preimage_of_isOpenMap (Homeomorph.subLeft a).continuous (Homeomorph.subLeft a).isOpenMap

lemma meagreL : IsMeagre {x : ℝ | ¬ Liouville x} := by
  have := eventually_residual_liouville
  rw [IsMeagre]
  filter_upwards [this] with x hx
  simpa using hx

end P441396

open Cardinal MeasureTheory P441396 in
theorem OMA.solution : type_of% @OMA.S_mo_441396_c2.main := by
  have A : OMA.S_mo_441396_c2.AMeagre → ∀ S : Set ℝ, #S ≤ aleph 1 → volume S = 0 := by
    intro hA S hS
    by_contra hn
    refine cover IsMeagre (fun ι F _ h => isMeagre_iUnion h) meagreT _ S meagreL hS ?_ hA
    intro x
    by_contra hx
    push Not at hx
    refine hn (measure_mono_null (fun a ha => ?_) (nullR _ x volume_setOfPred_liouville))
    simpa using hx a ha
  have B : OMA.S_mo_441396_c2.ANull → ∀ S : Set ℝ, #S ≤ aleph 1 → IsMeagre S := by
    intro hA S hS
    by_contra hn
    refine cover (fun s => volume s = 0) (fun ι F _ h => measure_iUnion_null h) nullT _ S
      volume_setOfPred_liouville hS ?_ hA
    intro x
    by_contra hx
    push Not at hx
    exact hn ((meagreR _ x meagreL).mono (fun a ha => hx a ha))
  have C : continuum.{0} ≤ aleph 2 →
      ¬ (OMA.S_mo_441396_c2.ANull ∧ OMA.S_mo_441396_c2.AMeagre) := by
    rintro hc ⟨hN, hM⟩
    obtain ⟨g, hg⟩ := rank (α := ℝ) (aleph 1) (aleph0_le_aleph 1) (by rw [mk_real, ← succ2]; exact hc)
    obtain ⟨x, y, h1, h2⟩ := hN (fun y => {x | g x ≤ g y}) (fun y => A hM _ (hg y))
    rcases le_total (g x) (g y) with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨C, fun h => ?_, A, B⟩
  rw [succ3, Order.succ_le_iff]
  exact not_le.1 fun hc => C hc h
