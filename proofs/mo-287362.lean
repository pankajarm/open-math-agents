import OMAStatements.S_mo_287362
import Mathlib

namespace OMA_H_S
open Cardinal Order OMA.S_mo_287362

universe u

lemma maxanti {P : Type u} [Preorder P] (D : Set P) :
    ∃ A : Set P, A ⊆ D ∧ Anti A ∧ ∀ e ∈ D, ∃ w ∈ A, ∃ t, t ≤ e ∧ t ≤ w := by
  obtain ⟨A, hA⟩ := zorn_subset {A : Set P | A ⊆ D ∧ Anti A} (fun c hc hch => by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset (fun s hs => (hc hs).1), ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ hab
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 a (h has) b hbt hab
    · exact (hc hs).2 a has b (h hbt) hab)
  refine ⟨A, hA.1.1, hA.1.2, fun e he => ?_⟩
  by_contra hcon
  have hins : insert e A ∈ {A : Set P | A ⊆ D ∧ Anti A} := by
    refine ⟨Set.insert_subset he hA.1.1, ?_⟩
    rintro a ha b hb hab ⟨r, hra, hrb⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hcon ⟨b, hb, r, hra, hrb⟩
    · exact hcon ⟨a, ha, r, hrb, hra⟩
    · exact hA.1.2 a ha b hb hab ⟨r, hra, hrb⟩
  have heA : e ∈ A := hA.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hcon ⟨e, heA, e, le_rfl, le_rfl⟩

lemma cu {α : Type u} {κ : Cardinal.{u}} (hreg : κ.IsRegular) (hunc : ℵ₀ < κ) (s : ℕ → Set α)
    (h : ∀ n, #(s n) < κ) : #(⋃ n, s n : Set α) < κ := by
  have e : (⋃ n, s n) = ⋃ n : ULift.{u} ℕ, s n.down := by
    ext x
    simp [ULift.exists]
  rw [e]
  refine (card_iUnion_lt_iff_forall_of_isRegular hreg ?_).2 (fun n => h _)
  simpa using hunc

end OMA_H_S

open Cardinal Order OMA.S_mo_287362 in
theorem OMA.solution : type_of% @OMA.S_mo_287362.main := by
  intro P _ κ hκ
  constructor
  · intro hcc K J p ν hK hd
    have h1 : ∀ E : Set P, DenseIn E → #J ≤ max #E ℵ₀ ^ κ := by
      intro E hE
      have hA := fun (j : J) (a : K) => OMA_H_S.maxanti {e | e ∈ E ∧ ∃ s ∈ ν j a, e ≤ s}
      choose A hsub hanti hmax using hA
      let F : J → K → {t : Set P // t ⊆ E ∧ #t ≤ κ} := fun j a =>
        ⟨A j a, fun x hx => (hsub j a hx).1, hcc _ (hanti j a)⟩
      have key : ∀ i j, A i = A j → ∀ r a, ForcesMem r a (ν i) → ForcesMem r a (ν j) := by
        intro i j hij r a h q hq
        obtain ⟨r', hr', s, hs, hrs⟩ := h q hq
        obtain ⟨e, he, her⟩ := hE r'
        obtain ⟨w, hw, t, hte, htw⟩ := hmax i a e ⟨he, s, hs, her.trans hrs⟩
        rw [hij] at hw
        obtain ⟨_, s', hs', hws⟩ := hsub j a hw
        exact ⟨t, hte.trans (her.trans hr'), s', hs', htw.trans hws⟩
      have inj : Function.Injective F := by
        intro i j hij
        have hA : A i = A j := by
          funext a
          exact congrArg Subtype.val (congrFun hij a)
        by_contra hne
        obtain ⟨r, _, a, h | h⟩ := hd i j hne p le_rfl
        · exact h.2 r le_rfl (key i j hA r a h.1)
        · exact h.2 r le_rfl (key j i hA.symm r a h.1)
      have := Cardinal.mk_le_of_injective inj
      rw [← Cardinal.power_def, hK] at this
      refine this.trans ?_
      refine (Cardinal.power_le_power_right (Cardinal.mk_bounded_subset_le E κ)).trans ?_
      rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
    have h2 : ∀ E : Set P, DenseIn E → #E ≤ 2 ^ κ → #J ≤ 2 ^ κ := by
      intro E hE hle
      have h3 : max #E ℵ₀ ≤ 2 ^ κ := max_le hle (hκ.trans (Cardinal.cantor κ).le)
      refine (h1 E hE).trans ((Cardinal.power_le_power_right h3).trans ?_)
      rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
    refine ⟨h1, h2, fun hg hJ E hE => ?_⟩
    by_contra hcon
    have hlt := lt_of_not_ge hcon
    rw [Order.lt_succ_iff] at hlt
    have := h2 E hE (hg ▸ hlt)
    rw [hg] at this
    exact absurd (hJ.trans this) (not_le.2 (Order.lt_succ _))
  · intro hreg hunc hcc R hpers hfun
    have hA := fun n : ℕ => OMA_H_S.maxanti {p : P | ∃ v, R p n v}
    choose A hsub hanti hmax using hA
    have hv : ∀ n, ∀ w : A n, ∃ v, R w.1 n v := fun n w => hsub n w.2
    choose f hf using hv
    let S : Set κ.ord.ToType := ⋃ n : ℕ, Set.range (f n)
    have hS : #S < κ := OMA_H_S.cu hreg hunc _
      (fun n => lt_of_le_of_lt Cardinal.mk_range_le (hcc _ (hanti n)))
    have hb : ∃ b, ∀ v ∈ S, v < b := by
      by_contra hcon
      push Not at hcon
      have hc : IsCofinal S := fun b => hcon b
      have := Order.cof_le hc
      rw [Ordinal.cof_toType, hreg.cof_ord] at this
      exact absurd hS (not_lt.2 this)
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, fun p n v h => hb v ?_⟩
    obtain ⟨w, hw, t, htp, htw⟩ := hmax n p ⟨v, h⟩
    refine Set.mem_iUnion.2 ⟨n, ⟨w, hw⟩, ?_⟩
    exact hfun t n _ _ (hpers _ _ _ _ htw (hf n ⟨w, hw⟩)) (hpers _ _ _ _ htp h)
