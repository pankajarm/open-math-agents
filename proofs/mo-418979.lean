import OMAStatements.S_mo_418979
import Mathlib

-- Credit: @pankajarm

open ZFSet Cardinal Ordinal

namespace OMA418979H

theorem mem_omega_iff (y : ZFSet.{0}) : y ∈ ZFSet.omega.{0} ↔ ∃ n : ℕ, y = ZFSet.mk (PSet.ofNat n) := by
  induction y using Quotient.inductionOn with
  | h x =>
    constructor
    · rintro ⟨⟨n⟩, h⟩
      exact ⟨n, ZFSet.sound h⟩
    · rintro ⟨n, hn⟩
      rw [hn]
      exact ⟨⟨n⟩, PSet.Equiv.rfl⟩

theorem mk_ofNat_succ (n : ℕ) :
    ZFSet.mk (PSet.ofNat (n + 1)) = insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) := rfl

theorem mk_ofNat_zero : ZFSet.mk (PSet.ofNat 0) = (∅ : ZFSet.{0}) := rfl

theorem part1 :
    (∀ M : Set ZFSet.{0},
      (∀ x ∈ M, ∀ y, y ∈ x → y ∈ M) →
      (∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M) →
      (∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α) →
      (∃ α : Ordinal.{0}, V_ α ∈ M ∧ (∅ : ZFSet.{0}) ∈ V_ α ∧
        ∀ x ∈ V_ α, insert x x ∈ V_ α) →
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ A, F x ∈ V_ α) →
      (∅ : ZFSet.{0}) ∈ M ∧
      (∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M) ∧
      (∀ A ∈ M, ⋃₀ A ∈ M) ∧
      (∀ A ∈ M, powerset A ∈ M) ∧
      ZFSet.omega.{0} ∈ M ∧
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y) ∧
      (∀ A ∈ M, (∀ x ∈ A, x.Nonempty) →
        ∃ G ∈ M, ∀ x ∈ A, ∃ y ∈ x, ZFSet.pair x y ∈ G ∧
          ∀ z, ZFSet.pair x z ∈ G → z = y)) := by
  classical
  intro M htr hsep hrefl hinf himg
  -- separation from a level: any set contained in a level in M is in M
  have hsub : ∀ α : Ordinal.{0}, V_ α ∈ M → ∀ Y : ZFSet.{0}, Y ⊆ V_ α → Y ∈ M := by
    intro α hα Y hY
    have := hsep _ hα (fun z => z ∈ Y)
    have heq : (V_ α).sep (fun z => z ∈ Y) = Y := by
      ext z
      simp only [ZFSet.mem_sep]
      exact ⟨fun h => h.2, fun h => ⟨hY h, h⟩⟩
    rwa [heq] at this
  -- replacement
  have hrep : ∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
      ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y := by
    intro A hA F hF
    obtain ⟨α, hα, hFα⟩ := himg A hA F hF
    refine ⟨(V_ α).sep (fun y => ∃ x ∈ A, F x = y), hsep _ hα _, ?_⟩
    intro y
    simp only [ZFSet.mem_sep]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hFα x hx, x, hx, rfl⟩
  obtain ⟨α0, hα0M, h0, hsucc⟩ := hinf
  have hemp : (∅ : ZFSet.{0}) ∈ M := htr _ hα0M _ h0
  have hpair : ∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M := by
    intro a ha b hb
    obtain ⟨α, hα, hS⟩ := hrefl {a, b} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    apply hsub α hα
    intro z hz
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hS _ (by simp)
    · exact hS _ (by simp)
  refine ⟨hemp, hpair, ?_, ?_, ?_, hrep, ?_⟩
  · intro A hA
    obtain ⟨α, hα, hS⟩ := hrefl {A} (by simpa using hA)
    have hAα : A ∈ V_ α := hS A (by simp)
    apply hsub α hα
    intro z hz
    rw [ZFSet.mem_sUnion] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    exact (isTransitive_vonNeumann α).mem_trans hzw ((isTransitive_vonNeumann α).mem_trans hw hAα)
  · intro A hA
    obtain ⟨α, hα, hS⟩ := hrefl {A} (by simpa using hA)
    have hAα : A ∈ V_ α := hS A (by simp)
    apply hsub α hα
    intro z hz
    rw [ZFSet.mem_powerset] at hz
    exact mem_vonNeumann_of_subset hz hAα
  · apply hsub α0 hα0M
    intro y hy
    obtain ⟨n, rfl⟩ := (mem_omega_iff y).1 hy
    induction n with
    | zero => rw [mk_ofNat_zero]; exact h0
    | succ n ih =>
      rw [mk_ofNat_succ]
      exact hsucc _ (ih ((mem_omega_iff _).2 ⟨n, rfl⟩))
  · intro A hA hne
    classical
    let ch : ZFSet.{0} → ZFSet.{0} := fun x => if h : x.Nonempty then h.some else ∅
    have hch : ∀ x ∈ A, ch x ∈ x := by
      intro x hx
      simp only [ch, dif_pos (hne x hx)]
      exact (hne x hx).some_mem
    let F : ZFSet.{0} → ZFSet.{0} := fun x => ZFSet.pair x (ch x)
    have hAV := hrefl {A} (by simpa using hA)
    have hFM : ∀ x ∈ A, F x ∈ M := by
      intro x hx
      have hxM : x ∈ M := htr A hA x hx
      have hcM : ch x ∈ M := htr x hxM _ (hch x hx)
      have h1 : ({x} : ZFSet.{0}) ∈ M := by
        have := hpair x hxM x hxM
        rwa [ZFSet.pair_eq_singleton] at this
      exact hpair _ h1 _ (hpair x hxM _ hcM)
    obtain ⟨G, hGM, hG⟩ := hrep A hA F hFM
    refine ⟨G, hGM, fun x hx => ⟨ch x, hch x hx, (hG _).2 ⟨x, hx, rfl⟩, ?_⟩⟩
    intro z hz
    obtain ⟨x', hx', he⟩ := (hG _).1 hz
    simp only [F] at he
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective he
    subst h1
    exact h2.symm


noncomputable def zset (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0})
    (o : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.range (fun p : ℕ × (V_ o) × (V_ o) => ({f p.1 p.2.1, g p.1 p.2.1 p.2.2} : ZFSet.{0}))

noncomputable def seqO (β : Ordinal.{0}) (S : Finset ZFSet.{0})
    (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :
    ℕ → Ordinal.{0}
  | 0 => max β (S.sup (fun x => Order.succ (rank x)))
  | k + 1 => max (seqO β S f g k) (rank (zset f g (seqO β S f g k)))

theorem zset_f (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0})
    (o : Ordinal.{0}) (n : ℕ) (x y : ZFSet.{0}) (hx : x ∈ V_ o) (hy : y ∈ V_ o) :
    rank (f n x) < rank (zset f g o) ∧ rank (g n x y) < rank (zset f g o) := by
  have hm : ({f n x, g n x y} : ZFSet.{0}) ∈ zset f g o := by
    unfold zset
    rw [ZFSet.mem_range]
    exact ⟨(n, ⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have h2 := rank_lt_of_mem hm
  constructor
  · exact (rank_lt_of_mem (by simp)).trans h2
  · exact (rank_lt_of_mem (by simp)).trans h2

theorem part2 (β : Ordinal.{0}) (S : Finset ZFSet.{0})
    (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :
    ∃ α : Ordinal.{0}, β ≤ α ∧ (∀ x ∈ S, x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, f n x ∈ V_ α) ∧ (∀ n, ∀ x ∈ V_ α, ∀ y ∈ V_ α, g n x y ∈ V_ α) := by
  set s := seqO β S f g with hs
  have hmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro k
    show s k ≤ max (s k) _
    exact le_max_left _ _
  have hbdd : BddAbove (Set.range s) := Ordinal.bddAbove_of_small
  have hle : ∀ k, s k ≤ ⨆ k, s k := fun k => le_ciSup hbdd k
  have hlt : ∀ x ∈ V_ (⨆ k, s k), ∃ k, x ∈ V_ (s k) := by
    intro x hx
    rw [mem_vonNeumann] at hx
    obtain ⟨k, hk⟩ := (lt_ciSup_iff' hbdd).1 hx
    exact ⟨k, mem_vonNeumann.2 hk⟩
  have hstep : ∀ k, rank (zset f g (s k)) ≤ s (k + 1) := fun k => le_max_right _ _
  refine ⟨⨆ k, s k, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (hle 0)
  · intro x hx
    rw [mem_vonNeumann]
    have : Order.succ (rank x) ≤ s 0 :=
      (Finset.le_sup (f := fun x => Order.succ (rank x)) hx).trans (le_max_right _ _)
    exact (Order.lt_succ _).trans_le (this.trans (hle 0))
  · intro n x hx
    obtain ⟨k, hk⟩ := hlt x hx
    rw [mem_vonNeumann]
    exact ((zset_f f g _ n x x hk hk).1.trans_le (hstep k)).trans_le (hle _)
  · intro n x hx y hy
    obtain ⟨k, hk⟩ := hlt x hx
    obtain ⟨l, hl⟩ := hlt y hy
    have hk' : x ∈ V_ (s (max k l)) := vonNeumann_subset_of_le (hmono (le_max_left k l)) hk
    have hl' : y ∈ V_ (s (max k l)) := vonNeumann_subset_of_le (hmono (le_max_right k l)) hl
    rw [mem_vonNeumann]
    exact ((zset_f f g _ n x y hk' hl').2.trans_le (hstep _)).trans_le (hle _)


theorem bound_emb (α : Ordinal.{0})
    (hrep : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (β : Ordinal.{0}) (hβ : β < α) {ι : Type 1} (e : ι ↪ (V_ β)) (h : ι → Ordinal.{0})
    (hh : ∀ i, h i < α) : ∃ γ < α, ∀ i, h i < γ := by
  classical
  let F : ZFSet.{0} → ZFSet.{0} := fun x =>
    if hx : ∃ i, (e i).1 = x then V_ (h hx.choose) else ∅
  have hF : ∀ x ∈ V_ β, F x ∈ V_ α := by
    intro x _
    simp only [F]
    split_ifs with hx
    · exact vonNeumann_mem_of_lt (hh _)
    · rw [← vonNeumann_zero]
      exact vonNeumann_mem_of_lt (lt_of_le_of_lt (by simp) hβ : (0 : Ordinal.{0}) < α)
  obtain ⟨Y, hYα, hY⟩ := hrep (V_ β) (vonNeumann_mem_of_lt hβ) F hF
  refine ⟨rank Y, mem_vonNeumann.1 hYα, fun i => ?_⟩
  have hx : ∃ j, (e j).1 = (e i).1 := ⟨i, rfl⟩
  have hc : hx.choose = i := e.injective (Subtype.ext hx.choose_spec)
  have hFi : F (e i).1 = V_ (h i) := by
    simp only [F, dif_pos hx, hc]
  have hmem : V_ (h i) ∈ Y := (hY _).2 ⟨(e i).1, (e i).2, hFi⟩
  have := rank_lt_of_mem hmem
  rwa [rank_vonNeumann] at this

theorem bound_card (α : Ordinal.{0})
    (hrep : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (β : Ordinal.{0}) (hβ : β < α) {ι : Type 1} (hc : #ι ≤ Cardinal.lift.{1} (preBeth β))
    (h : ι → Ordinal.{0}) (hh : ∀ i, h i < α) : ∃ γ < α, ∀ i, h i < γ := by
  have : #ι ≤ #(V_ β) := by
    rw [cardinalMk_coe_sort, card_vonNeumann]
    exact hc
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 this
  exact bound_emb α hrep β hβ e h hh

theorem part3_fwd (α : Ordinal.{0}) (hω : ω < α)
    (hrep : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y) :
    ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit ∧ α = κ.ord := by
  set κ := α.card with hκ
  -- key: if β < α and #(Iio α) ≤ preBeth β, contradiction
  have key : ∀ β < α, κ ≤ preBeth β → False := by
    intro β hβ hle
    have hc : #(Set.Iio α) ≤ Cardinal.lift.{1} (preBeth β) := by
      rw [Cardinal.mk_Iio_ordinal]
      exact Cardinal.lift_le.2 hle
    obtain ⟨γ, hγ, hall⟩ := bound_card α hrep β hβ hc (fun i => i.1) (fun i => i.2)
    exact lt_irrefl γ (hall ⟨γ, hγ⟩)
  have hord : α = κ.ord := by
    refine le_antisymm ?_ (Cardinal.ord_card_le α)
    by_contra hlt
    push Not at hlt
    apply key _ hlt
    have := Ordinal.card_le_preBeth κ.ord
    rwa [Cardinal.card_ord] at this
  have hω' : ℵ₀ < κ := by
    have : ω < κ.ord := hord ▸ hω
    rw [Cardinal.lt_ord, Ordinal.card_omega0] at this
    exact this
  have hlim : Order.IsSuccLimit α := hord ▸ Cardinal.isSuccLimit_ord hω'.le
  have hreg : κ.IsRegular := by
    refine ⟨hω'.le, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨ι, f, hf, hcard⟩ := Ordinal.exists_lsub_cof κ.ord
    have hβ : (κ.ord.cof).ord < α := by
      rw [hord]
      exact Cardinal.ord_lt_ord.2 hlt
    have hc : #(ULift.{1} ι) ≤ Cardinal.lift.{1} (preBeth (κ.ord.cof).ord) := by
      rw [Cardinal.mk_uLift, hcard]
      exact Cardinal.lift_le.2 (Cardinal.le_preBeth_ord _)
    have hh : ∀ i : ULift.{1} ι, f i.down < α := by
      intro i
      rw [hord, ← hf]
      exact Ordinal.lt_lsub f i.down
    obtain ⟨γ, hγ, hall⟩ := bound_card α hrep _ hβ hc (fun i => f i.down) hh
    have : Ordinal.lsub f ≤ γ := Ordinal.lsub_le (fun i => hall ⟨i⟩)
    rw [hf, ← hord] at this
    exact absurd hγ (not_lt.2 this)
  refine ⟨κ, hω', hreg, ⟨(Cardinal.aleph0_pos.trans hω').ne', ?_⟩, hord⟩
  intro l hl
  by_contra hge
  push Not at hge
  have h1 : l.ord < α := hord ▸ Cardinal.ord_lt_ord.2 hl
  have h2 : Order.succ l.ord < α := hlim.succ_lt h1
  apply key _ h2
  rw [preBeth_succ]
  exact hge.trans (Cardinal.power_le_power_left two_ne_zero (Cardinal.le_preBeth_ord l))

theorem part3_bwd (κ : Cardinal.{0}) (hω : ℵ₀ < κ) (hreg : κ.IsRegular) (hsl : κ.IsStrongLimit) :
    (∀ x ∈ V_ κ.ord, powerset x ∈ V_ κ.ord) ∧
    (∀ a ∈ V_ κ.ord, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ κ.ord) →
          ∃ Y ∈ V_ κ.ord, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y) := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hω.le
  have hinacc : κ.IsInaccessible := Cardinal.isInaccessible_def.2 ⟨hω, hreg, hsl⟩
  refine ⟨fun x hx => ?_, fun a ha F hF => ?_⟩
  · rw [mem_vonNeumann, rank_powerset]
    exact hlim.succ_lt (mem_vonNeumann.1 hx)
  · refine ⟨(V_ κ.ord).sep (fun y => ∃ x ∈ a, F x = y), ?_, ?_⟩
    · rw [mem_vonNeumann]
      let fo : Shrink a → Ordinal.{0} := fun i => Order.succ (rank (F ((equivShrink a).symm i).1))
      have hcard : #(Shrink a) < κ.ord.cof := by
        rw [hreg.cof_ord]
        show card a < κ
        calc card a ≤ card (V_ (rank a)) := card_mono (subset_vonNeumann_self a)
          _ = preBeth (rank a) := card_vonNeumann _
          _ < preBeth κ.ord := preBeth_strictMono (mem_vonNeumann.1 ha)
          _ = κ := hinacc.preBeth_ord
      have hfo : ∀ i, fo i < κ.ord := by
        intro i
        exact hlim.succ_lt (mem_vonNeumann.1 (hF _ ((equivShrink a).symm i).2))
      have hsup := Ordinal.iSup_lt_of_lt_cof hcard hfo
      refine lt_of_le_of_lt ?_ hsup
      rw [rank_le_iff]
      intro y hy
      rw [ZFSet.mem_sep] at hy
      obtain ⟨_, x, hx, rfl⟩ := hy
      have : fo (equivShrink a ⟨x, hx⟩) ≤ ⨆ i, fo i := le_ciSup Ordinal.bddAbove_of_small _
      refine lt_of_lt_of_le ?_ this
      simp only [fo, Equiv.symm_apply_apply]
      exact Order.lt_succ _
    · intro y
      rw [ZFSet.mem_sep]
      constructor
      · exact fun h => h.2
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hF x hx, x, hx, rfl⟩

end OMA418979H

open OMA418979H in
theorem OMA.solution : type_of% @OMA.S_mo_418979.main := by
  refine ⟨part1, part2, ?_⟩
  intro α hω
  constructor
  · rintro ⟨_, hrep⟩
    exact part3_fwd α hω hrep
  · rintro ⟨κ, h1, h2, h3, rfl⟩
    exact part3_bwd κ h1 h2 h3
