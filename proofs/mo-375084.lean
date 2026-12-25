import OMAStatements.S_mo_375084
import Mathlib

namespace OMA_H_S
open OMA.S_mo_375084 Cardinal

def Coh := List Bool
instance : Preorder Coh where
  le p q := List.IsPrefix (α := Bool) q p
  le_refl p := List.prefix_refl (α := Bool) p
  le_trans _ _ _ h h' := List.IsPrefix.trans (α := Bool) h' h
instance : Nonempty Coh := ⟨([] : List Bool)⟩
instance : Countable Coh := inferInstanceAs (Countable (List Bool))

theorem maxanti (P : Type) [Preorder P] (D : Set P) (hD : IsDense D) :
    ∃ A : Set P, A ⊆ D ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q) ∧ ∀ r, ∃ d ∈ A, Compat r d := by
  obtain ⟨A, hA⟩ := zorn_subset {A : Set P | A ⊆ D ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q)} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ hne
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 p (h hp) q hq hne
    · exact (hc hs).2 p hp q (h hq) hne)
  refine ⟨A, hA.1.1, hA.1.2, fun r => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hsr, hsD⟩ := hD r
  have hinc : ∀ d ∈ A, ¬ Compat s d := fun d hd ⟨t, h1, h2⟩ => hcon d hd ⟨t, h1.trans hsr, h2⟩
  have hmem : insert s A ∈ {A : Set P | A ⊆ D ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q)} := by
    refine ⟨Set.insert_subset hsD hA.1.1, ?_⟩
    rintro p (rfl | hp) q (rfl | hq) hne
    · exact absurd rfl hne
    · exact hinc q hq
    · exact fun ⟨t, h1, h2⟩ => hinc p hp ⟨t, h2, h1⟩
    · exact hA.1.2 p hp q hq hne
  have hs : s ∈ A := hA.2 hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hinc s hs ⟨s, le_rfl, le_rfl⟩

theorem proper (P : Type) [Preorder P] (h : CCC P) : IsProper P := by
  classical
  have : ∀ D : Set P, ∃ A : Set P, IsDense D → A.Countable ∧ A ⊆ D ∧ ∀ r, ∃ d ∈ A, Compat r d := by
    intro D
    by_cases hD : IsDense D
    · obtain ⟨A, h1, h2, h3⟩ := maxanti P D hD
      exact ⟨A, fun _ => ⟨h A h2, h1, h3⟩⟩
    · exact ⟨∅, fun h' => absurd h' hD⟩
  choose A hA using this
  refine ⟨{N | N.Countable ∧ ∀ D, Sum.inr D ∈ N → IsDense D → ∀ d ∈ A D, Sum.inl d ∈ N},
    ⟨fun N hN => hN.1, ?_, ?_⟩, ?_⟩
  · intro X hX
    have hI : (Sum.inr ⁻¹' X : Set (Set P)).Countable := hX.preimage Sum.inr_injective
    refine ⟨X ∪ ⋃ D ∈ (Sum.inr ⁻¹' X : Set (Set P)), ⋃ (_ : IsDense D), Sum.inl '' A D,
      ⟨hX.union (hI.biUnion fun D _ => ?_), ?_⟩, Set.subset_union_left⟩
    · exact Set.countable_iUnion fun hD => (hA D hD).1.image _
    · intro D hDN hD d hd
      right
      have hDX : Sum.inr D ∈ X := by
        rcases hDN with h' | h'
        · exact h'
        · simp at h'
      simp only [Set.mem_iUnion]
      exact ⟨D, hDX, hD, d, hd, rfl⟩
  · intro s hm hs
    refine ⟨Set.countable_iUnion fun n => (hs n).1, fun D hDN hD d hd => ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hDN
    exact Set.mem_iUnion.2 ⟨n, (hs n).2 D hn hD d hd⟩
  · intro N hN p _
    refine ⟨p, le_rfl, fun D hD hDN r _ => ?_⟩
    obtain ⟨d, hd, hc⟩ := (hA D hD).2.2 r
    exact ⟨d, (hA D hD).2.1 hd, hN.2 D hDN hD d hd, hc⟩

theorem pres (P : Type) [Preorder P] (h : CCC P) : PreservesCardinals P := by
  rintro K L hK hlt ⟨p, R, hmono, hfun, _, hsurj⟩
  let S : K → Set L := fun a => {b | ∃ q ≤ p, R q a b}
  have hS : ∀ a, (S a).Countable := by
    intro a
    have : ∀ b : S a, ∃ q ≤ p, R q a b.1 := fun b => b.2
    choose q hq hR using this
    have key : ∀ b b' : S a, Compat (q b) (q b') → b = b' := by
      rintro b b' ⟨r, h1, h2⟩
      exact Subtype.ext (hfun r (h1.trans (hq b)) a _ _ (hmono _ _ _ _ h1 (hR b)) (hmono _ _ _ _ h2 (hR b')))
    have inj : Function.Injective q := fun b b' e => key b b' ⟨q b, le_rfl, e ▸ le_rfl⟩
    have hc : (Set.range q).Countable := by
      apply h
      rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne hcomp
      exact hne (by rw [key b b' hcomp])
    have := hc.to_subtype
    have : Countable (S a) := (Equiv.ofInjective q inj).injective.countable
    exact Set.countable_coe_iff.1 this
  have hU : (⋃ a, S a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨r, hr, a, hR⟩ := hsurj b p le_rfl
    exact Set.mem_iUnion.2 ⟨a, r, hr, hR⟩
  have h1 : #L ≤ #K * ℵ₀ := by
    rw [← Cardinal.mk_univ, ← hU]
    refine (Cardinal.mk_iUnion_le S).trans (mul_le_mul_right (ciSup_le' fun a => ?_) _)
    exact (hS a).le_aleph0
  rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk K)] at h1
  exact absurd hlt (not_lt.2 h1)

end OMA_H_S

open OMA.S_mo_375084 Cardinal OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_375084.main := by
  have h1 : ∀ (P : Type) [Preorder P], CCC P → IsProper P ∧ PreservesCardinals P :=
    fun P _ h => ⟨proper P h, pres P h⟩
  refine ⟨h1, fun fa P _ _ h => fa P (h1 P h).1 (h1 P h).2, fun fa => ?_⟩
  by_contra hcon
  have hccc : CCC Coh := fun A _ => A.to_countable
  have hFA := fa Coh (h1 Coh hccc).1 (h1 Coh hccc).2
  have hle : #(ℕ → Bool) ≤ #((ℵ₁ : Cardinal.{0}).ord.ToType) := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    have : #(ℕ → Bool) = 2 ^ (ℵ₀ : Cardinal.{0}) := by simp
    rw [this]
    exact not_lt.1 hcon
  obtain ⟨e⟩ := hle
  obtain ⟨f, hf⟩ : ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → (ℕ → Bool), Function.Surjective f :=
    ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
  let D : (ℵ₁ : Cardinal.{0}).ord.ToType → Set Coh := fun x =>
    {s | ∃ i b, (show List Bool from s)[i]? = some b ∧ b ≠ f x i}
  have hD : ∀ x, IsDense (D x) := by
    intro x p
    let l : List Bool := p
    refine ⟨(l ++ [!(f x l.length)] : List Bool), List.prefix_append l _, l.length, !(f x l.length), ?_, ?_⟩
    · show (l ++ [!(f x l.length)])[l.length]? = _
      simp
    · simp
  obtain ⟨G, hG⟩ := hFA D hD
  classical
  let g : ℕ → Bool := fun n => decide (∃ s ∈ G, (show List Bool from s)[n]? = some true)
  obtain ⟨x, hx⟩ := hf g
  obtain ⟨s, hsG, i, b, hsi, hne⟩ := hG x
  apply hne
  rw [hx]
  have agree : ∀ t ∈ G, ∀ c, (show List Bool from t)[i]? = some c → c = b := by
    intro t ht c hc
    obtain ⟨u, _, hus, hut⟩ := G.directed s hsG t ht
    have key : ∀ (v : Coh) (d : Bool), u ≤ v → (show List Bool from v)[i]? = some d →
        (show List Bool from u)[i]? = some d := by
      intro v d hv hd
      obtain ⟨w, hw⟩ := hv
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hd
      rw [← hw, List.getElem?_append_left hlt]
      exact hd
    exact Option.some.inj ((key t c hut hc).symm.trans (key s b hus hsi))
  cases b
  · symm
    apply decide_eq_false
    rintro ⟨t, ht, h⟩
    exact Bool.noConfusion (agree t ht true h)
  · symm
    exact decide_eq_true ⟨s, hsG, hsi⟩
