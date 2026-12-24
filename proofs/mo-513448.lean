import OMAStatements.S_mo_513448
import Mathlib
namespace OMA_H_O
open Cardinal

abbrev W := {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}

lemma mkW : #W = Cardinal.lift.{1} (Cardinal.aleph.{0} 1) := by
  have h := Cardinal.mk_Iio_ordinal (Cardinal.aleph.{0} 1).ord
  rw [Cardinal.card_ord] at h
  exact h

lemma notc : ¬ Countable W := by
  intro h
  have h1 : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 h
  rw [mkW, Cardinal.lift_le_aleph0] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_aleph_one)

lemma cIio (x : W) : (Set.Iio x).Countable := by
  have h : (Set.Iio x.1).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    have h2 := Cardinal.lt_ord.1 x.2
    exact Order.lt_succ_iff.1 (h2.trans_eq Cardinal.succ_aleph0.symm)
  have h3 := h.preimage (Subtype.val_injective : Function.Injective (Subtype.val : W → Ordinal.{0}))
  exact h3.mono (fun y hy => hy)

lemma cIic (x : W) : (Set.Iic x).Countable := by
  rw [← Set.Iio_insert]
  exact (cIio x).insert x

lemma bdd (s : Set W) (hs : s.Countable) : ∃ u : W, ∀ x ∈ s, x < u := by
  by_contra hcon
  push_neg at hcon
  apply notc
  rw [← Set.countable_univ_iff]
  refine (hs.biUnion (fun x _ => cIic x)).mono ?_
  intro u _
  obtain ⟨x, hx, h⟩ := hcon u
  exact Set.mem_biUnion hx h

lemma club (C : Set W)
    (hc : ∀ α : W, Order.IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C)
    (hu : ∀ α : W, ∃ β ∈ C, α ≤ β) (h : W → W) :
    (∀ α : W, Order.IsSuccLimit α.1 →
      (∀ β < α, ∃ γ ∈ {α : W | Order.IsSuccLimit α.1 ∧ α ∈ C ∧ ∀ β < α, h β < α}, β ≤ γ ∧ γ < α) →
      α ∈ {α : W | Order.IsSuccLimit α.1 ∧ α ∈ C ∧ ∀ β < α, h β < α}) ∧
    (∀ α : W, ∃ β ∈ {α : W | Order.IsSuccLimit α.1 ∧ α ∈ C ∧ ∀ β < α, h β < α}, α ≤ β) := by
  constructor
  · intro α hl H
    refine ⟨hl, hc α hl fun β hβ => ?_, fun β hβ => ?_⟩
    · obtain ⟨γ, hγ, h1⟩ := H β hβ
      exact ⟨γ, hγ.2.1, h1⟩
    · have h2 : Order.succ β.1 < α.1 := hl.succ_lt hβ
      obtain ⟨γ, hγ, h1, h3⟩ := H ⟨Order.succ β.1, h2.trans α.2⟩ h2
      have h4 : β < γ := lt_of_lt_of_le (show β.1 < Order.succ β.1 from Order.lt_succ _) h1
      exact (hγ.2.2 β h4).trans h3
  · intro a
    have step : ∀ x : W, ∃ y ∈ C, x < y ∧ ∀ β ≤ x, h β < y := by
      intro x
      obtain ⟨u, hu1⟩ := bdd (insert x (h '' Set.Iic x)) (((cIic x).image h).insert x)
      obtain ⟨y, hy, huy⟩ := hu u
      exact ⟨y, hy, (hu1 x (Set.mem_insert _ _)).trans_le huy, fun β hβ =>
        (hu1 _ (Set.mem_insert_of_mem _ ⟨β, hβ, rfl⟩)).trans_le huy⟩
    choose F F1 F2 F3 using step
    let x : ℕ → W := fun n => Nat.rec a (fun _ y => F y) n
    have xs : ∀ n, x (n+1) = F (x n) := fun n => rfl
    have hne : {u : W | ∀ n, x n < u}.Nonempty := by
      obtain ⟨u, hu1⟩ := bdd (Set.range x) (Set.countable_range x)
      exact ⟨u, fun n => hu1 _ ⟨n, rfl⟩⟩
    have wf : WellFounded (fun a b : W => a < b) := wellFounded_lt
    obtain ⟨m, hm, hmin⟩ := wf.has_min _ hne
    have key : ∀ β < m, ∃ n, β ≤ x n := by
      intro β hβ
      by_contra hcon
      push_neg at hcon
      exact hmin β hcon hβ
    have hl : Order.IsSuccLimit m.1 := by
      constructor
      · intro hmi
        exact absurd (hm 0) (not_lt.2 (hmi (le_of_lt (hm 0))))
      · intro b hb
        have hbm : b < m.1 := hb.1
        obtain ⟨n, hn⟩ := key ⟨b, hbm.trans m.2⟩ hbm
        have h1 : x n < x (n+1) := F2 _
        exact hb.2 (show b < (x (n+1)).1 from lt_of_le_of_lt hn h1) (hm (n+1))
    refine ⟨m, ⟨hl, hc m hl fun β hβ => ?_, fun β hβ => ?_⟩, (hm 0).le⟩
    · obtain ⟨n, hn⟩ := key β hβ
      exact ⟨x (n+1), F1 _, hn.trans (F2 _).le, hm (n+1)⟩
    · obtain ⟨n, hn⟩ := key β hβ
      exact (F3 _ β hn).trans (hm (n+1))

lemma inj (hCH : #(Set ℕ) ≤ Cardinal.aleph 1) : ∃ g : W × Set ℕ → W, Function.Injective g := by
  have h : #(W × Set ℕ) ≤ #W := by
    rw [Cardinal.mk_prod, mkW]
    have h1 : Cardinal.lift.{1} #(Set ℕ) ≤ Cardinal.lift.{1} (Cardinal.aleph.{0} 1) :=
      Cardinal.lift_le.2 hCH
    have h0 : ℵ₀ ≤ Cardinal.lift.{1} (Cardinal.aleph.{0} 1) :=
      Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_aleph 1)
    simp only [Cardinal.lift_lift, Cardinal.lift_id, Cardinal.lift_uzero] at *
    exact (mul_le_mul' le_rfl h1).trans (Cardinal.mul_eq_self h0).le
  obtain ⟨g⟩ := h
  exact ⟨g, g.injective⟩
end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_513448.main := by
  classical
  intro W1 IsUnbounded IsClosed IsClub IsStationary CH Diamond Club
  constructor
  · rintro ⟨A, hA⟩
    constructor
    · haveI : Infinite W := by
        by_contra hh
        rw [not_infinite_iff_finite] at hh
        exact notc inferInstance
      let i : ℕ ↪ W := Infinite.natEmbedding W
      obtain ⟨w, hw⟩ := bdd (Set.range i) (Set.countable_range i)
      have H : ∀ s : Set ℕ, ∃ α : W, ∀ n, n ∈ s ↔ i n ∈ A α := by
        intro s
        obtain ⟨α, h1, h2⟩ := hA (i '' s) {α : W | w ≤ α}
          ⟨fun α hl H => by
            have hne : ∃ b : W, b < α := by
              have := hl.1
              rw [not_isMin_iff] at this
              obtain ⟨b, hb⟩ := this
              exact ⟨⟨b, hb.trans α.2⟩, hb⟩
            obtain ⟨b, hb⟩ := hne
            obtain ⟨γ, h1, h2, h3⟩ := H b hb
            exact le_trans h1 h3.le, fun α => ⟨max w α, le_max_left w α, le_max_right w α⟩⟩
        refine ⟨α, fun n => ?_⟩
        have h3 : {β : W | β < α ∧ β ∈ i '' s} = A α := h1
        rw [← h3]
        constructor
        · intro hn
          exact ⟨(hw _ ⟨n, rfl⟩).trans_le h2, n, hn, rfl⟩
        · rintro ⟨_, m, hm, e⟩
          exact i.injective e ▸ hm
      choose f hf using H
      have fi : Function.Injective f := by
        intro s t e
        ext n
        rw [hf s n, hf t n, e]
      have h := Cardinal.lift_mk_le_lift_mk_of_injective fi
      rw [mkW] at h
      show Cardinal.mk (Set ℕ) ≤ Cardinal.aleph 1
      rw [Cardinal.lift_uzero] at h
      exact Cardinal.lift_le.1 h
    · refine ⟨fun α => if (∀ γ ∈ A α, γ < α) ∧ (∀ β < α, ∃ γ ∈ A α, β ≤ γ) then A α else {β | β < α}, ?_, ?_⟩
      · intro α _
        dsimp only
        split_ifs with h
        · exact h
        · exact ⟨fun γ h => h, fun β h => ⟨β, h, le_rfl⟩⟩
      · intro X hX C hC
        have hX' : ∀ x : W, ∃ y ∈ X, x ≤ y := hX
        choose h h1 h2 using hX'
        obtain ⟨α, ha, hl, haC, hcl⟩ := hA X _ (club C hC.1 hC.2 h)
        have ha' : {β : W | β < α ∧ β ∈ X} = A α := ha
        refine ⟨α, ⟨hl, ?_⟩, haC⟩
        dsimp only
        rw [if_pos, ← ha']
        · exact fun β hβ => hβ.2
        · rw [← ha']
          exact ⟨fun γ hγ => hγ.1, fun β hβ => ⟨h β, ⟨hcl β hβ, h1 β⟩, h2 β⟩⟩
  · rintro ⟨hCH, T, hT, hS⟩
    obtain ⟨g0, hg0⟩ := inj hCH
    have hf : ∀ η : W, ∃ f : ℕ → W, Set.Iic η = Set.range f := fun η =>
      (cIic η).exists_eq_range ⟨η, le_refl η⟩
    choose f hf using hf
    refine ⟨fun α => {β | β < α ∧ ∃ η s, g0 (η, s) ∈ T α ∧ ∃ n ∈ s, f η n = β}, ?_⟩
    intro X C hC
    let g : W → W := fun η => g0 (η, {n | f η n ∈ X})
    have gi : Function.Injective g := fun a b e => congrArg Prod.fst (hg0 e)
    have hub : IsUnbounded (Set.range g) := by
      intro α
      by_contra hcon
      apply notc
      have h2 : ∀ η : W, g η < α := fun η => by
        by_contra hh
        exact hcon ⟨g η, ⟨η, rfl⟩, not_lt.1 hh⟩
      have h1 : (g ⁻¹' (Set.Iio α)).Countable := (cIio α).preimage gi
      rw [← Set.countable_univ_iff]
      exact h1.mono (fun η _ => h2 η)
    have hb : ∀ β : W, ∃ u : W, ∀ η ≤ β, g η < u := by
      intro β
      obtain ⟨u, hu⟩ := bdd (g '' Set.Iic β) ((cIic β).image g)
      exact ⟨u, fun η h => hu _ ⟨η, h, rfl⟩⟩
    choose h hh using hb
    obtain ⟨α, ⟨_, hTX⟩, hl, haC, hcl⟩ := hS _ hub _ (club C hC.1 hC.2 h)
    refine ⟨α, ?_, haC⟩
    show {β : W | β < α ∧ β ∈ X} = {β : W | β < α ∧ ∃ η s, g0 (η, s) ∈ T α ∧ ∃ n ∈ s, f η n = β}
    ext β
    constructor
    · rintro ⟨hβ, hX⟩
      refine ⟨hβ, ?_⟩
      obtain ⟨γ, hγ, hle⟩ := (hT α hl).2 (h β) (hcl β hβ)
      obtain ⟨η, rfl⟩ := hTX hγ
      have hlt : β < η := by
        by_contra hc
        exact absurd (hh β η (not_lt.1 hc)) (not_lt.2 hle)
      have hm : β ∈ Set.range (f η) := hf η ▸ (show β ∈ Set.Iic η from hlt.le)
      obtain ⟨n, hn⟩ := hm
      exact ⟨η, _, hγ, n, (show f η n ∈ X from hn ▸ hX), hn⟩
    · rintro ⟨hβ, η, s, hm, n, hn, e⟩
      refine ⟨hβ, ?_⟩
      obtain ⟨η', he⟩ := hTX hm
      have h5 := hg0 he
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      exact e ▸ hn
