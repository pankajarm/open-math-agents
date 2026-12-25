import OMAStatements.S_mo_251126
import Mathlib

namespace OMA_H_S
open OMA.S_mo_251126 Cardinal Ordinal MeasureTheory

theorem cofne : Order.cof CO ≠ ℵ₀ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, isRegular_aleph_one.cof_omega_eq]
  simp
  exact aleph0_lt_aleph_one.ne'

theorem uniq (x : Real2) (α β : Ordinal.{0}) (h1 : Codes x α) (h2 : Codes x β) : α = β := by
  have le : ∀ (α β : Ordinal.{0}), Codes x α → Codes x β → α ≤ β := by
    rintro α β ⟨g, _, hi, hg⟩ ⟨g', _, hi', hg'⟩
    have m : ∀ γ k, x k k = true → g k = γ → γ ≤ g' k := by
      intro γ
      induction γ using WellFoundedLT.induction with
      | ind γ ih =>
        intro k hk hgk
        refine le_of_forall_lt fun δ hδ => ?_
        have hka : γ < α := by
          rw [← hgk]; show g k ∈ Set.Iio α; rw [← hi]; exact ⟨k, hk, rfl⟩
        have : δ ∈ g '' {n | x n n = true} := by rw [hi]; exact hδ.trans hka
        obtain ⟨j, hj, hgj⟩ := this
        refine lt_of_le_of_lt (ih δ hδ j hj hgj) (lt_of_not_ge fun h => ?_)
        have a := (hg' k j).2 ⟨hk, hj, h⟩
        have := ((hg k j).1 a).2.2
        rw [hgk, hgj] at this
        exact absurd hδ (not_lt.2 this)
    refine le_of_forall_lt fun δ hδ => ?_
    have : δ ∈ g '' {n | x n n = true} := by rw [hi]; exact hδ
    obtain ⟨k, hk, hgk⟩ := this
    refine lt_of_le_of_lt (m δ k hk hgk) ?_
    show g' k ∈ Set.Iio β
    rw [← hi']; exact ⟨k, hk, rfl⟩
  exact le_antisymm (le _ _ h1 h2) (le _ _ h2 h1)

theorem bdd (A : Set Real2) (hA : AnalyticSet A) (hc : ∀ x ∈ A, ∃ α : CO, Codes x α) :
    ∃ β : CO, ∀ α : CO, (∃ x ∈ A, Codes x α) → α < β := by
  classical
  rw [AnalyticSet] at hA
  rcases hA with h | ⟨f, hf, hr⟩
  · exact ⟨⟨0, omega_pos 1⟩, fun α ⟨x, hx, _⟩ => by simp [h] at hx⟩
  let cyl : List ℕ → (ℕ → ℕ) → Prop := fun s z => s = (List.range s.length).map z
  let good : List ℕ × List ℕ → Prop := fun p => p.1.length = p.2.length ∧
    ∃ z, cyl p.1 z ∧ p.2.IsChain (fun a b => f z b a = true ∧ f z a b = false)
  let R : {p // good p} → {p // good p} → Prop := fun c p =>
    ∃ a n, c.1.1 = p.1.1 ++ [a] ∧ c.1.2 = p.1.2 ++ [n]
  have wf : WellFounded R := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨u, hu⟩ => ?_⟩
    choose a n h1 h2 using hu
    have e1 : ∀ k, (u k).1.1 = (u 0).1.1 ++ (List.range k).map a := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [h1, ih, List.range_succ]; simp
    have e2 : ∀ k, (u k).1.2 = (u 0).1.2 ++ (List.range k).map n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [h2, ih, List.range_succ]; simp
    let z : ℕ → ℕ := fun i => (u (i+1)).1.1.getD i 0
    have key : ∀ k, ∃ w : ℕ → ℕ, (∀ i < k, w i = z i) ∧
        ((List.range (k+2)).map n).IsChain (fun a b => f w b a = true ∧ f w a b = false) := by
      intro k
      obtain ⟨_, w, hw, hch⟩ := (u (k+2)).2
      refine ⟨w, fun i hi => ?_, ?_⟩
      · have hlen : i < (u (i+1)).1.1.length := by rw [e1]; simp; omega
        have hle : (u (i+1)).1.1 <+: (u (k+2)).1.1 := by
          rw [e1, e1 (k+2)]
          have : List.range (i+1) <+: List.range (k+2) := by
            have := List.take_range (i := i+1) (n := k+2)
            rw [min_eq_left (by omega)] at this
            rw [← this]; exact List.take_prefix _ _
          exact (List.prefix_append_right_inj _).2 (this.map a)
        have hz : z i = (u (k+2)).1.1[i]'(lt_of_lt_of_le hlen hle.length_le) := by
          simp only [z]
          rw [List.getD_eq_getElem _ _ hlen]
          exact hle.getElem hlen
        rw [hz]
        have := List.getElem_of_eq hw (lt_of_lt_of_le hlen hle.length_le)
        simpa using this.symm
      · rw [e2 (k+2)] at hch
        exact (List.isChain_append.1 hch).2.1
    choose w hw hd using key
    have tz : Filter.Tendsto w Filter.atTop (nhds z) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_gt_atTop i] with k hk
      exact hw k i hk
    have ev : ∀ i j, ∀ᶠ k in Filter.atTop, f (w k) i j = f z i j := by
      intro i j
      have := (((continuous_apply j).comp (continuous_apply i)).comp hf).tendsto z |>.comp tz
      rw [nhds_discrete, Filter.tendsto_pure] at this
      exact this
    have desc : ∀ k, f z (n k) (n (k+1)) = false ∧ f z (n (k+1)) (n k) = true := by
      intro k
      obtain ⟨m, hm1, hm2, hm3⟩ := ((ev (n k) (n (k+1))).and ((ev (n (k+1)) (n k)).and
        (Filter.eventually_gt_atTop k))).exists
      have := (hd m).getElem k (by simp; omega)
      simp only [List.getElem_map, List.getElem_range] at this
      rw [← hm1, ← hm2]
      exact ⟨this.2, this.1⟩
    obtain ⟨α, g, hg⟩ := hc (f z) (hr ▸ ⟨z, rfl⟩)
    have dec : ∀ k, g (n (k+1)) < g (n k) := by
      intro k
      have a1 := (hg.2.2 _ _).1 (desc k).2
      refine lt_of_le_of_ne a1.2.2 (fun h => ?_)
      have := (hg.2.2 (n k) (n (k+1))).2 ⟨a1.2.1, a1.1, h.ge⟩
      rw [(desc k).1] at this
      exact Bool.noConfusion this
    exact (wellFounded_iff_isEmpty_descending_chain.1 (wellFounded_lt (α := Ordinal.{0}))).false
      ⟨fun k => g (n k), dec⟩
  haveI : IsWellFounded _ R := ⟨wf⟩
  have rootg : good ([], []) := ⟨rfl, fun _ => 0, rfl, List.IsChain.nil⟩
  let root : {p // good p} := ⟨([], []), rootg⟩
  let ρ := IsWellFounded.rank R root
  have hρ : ρ < ω₁ := by
    rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Cardinal.lt_aleph_one_iff, ← Cardinal.lift_le_aleph0.{0,1}, ← Cardinal.mk_Iio_ordinal, Cardinal.mk_le_aleph0_iff]
    have : Set.Iio ρ ⊆ Set.range (IsWellFounded.rank R) := fun o ho =>
      IsWellFounded.mem_range_rank_of_le (le_of_lt ho)
    exact ((Set.countable_range _).mono this).to_subtype
  refine ⟨⟨Order.succ ρ, (isSuccLimit_omega 1).succ_lt hρ⟩, fun α ⟨x, hx, g, hg⟩ => ?_⟩
  rw [← hr] at hx
  obtain ⟨z, rfl⟩ := hx
  have step : ∀ γ, ∀ p : {p // good p}, cyl p.1.1 z →
      p.1.2.IsChain (fun a b => f z b a = true ∧ f z a b = false) →
      ∀ m, f z m m = true → g m = γ → (∀ l ∈ p.1.2.getLast?, f z m l = true ∧ f z l m = false) →
      γ < IsWellFounded.rank R p := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro p hp hch m hm hgm hlast
      have hcyl : cyl (p.1.1 ++ [z p.1.1.length]) z := by
        simp only [cyl, List.length_append, List.length_singleton, List.range_succ, List.map_append,
          List.map_cons, List.map_nil]
        rw [← hp]
      have hch' : (p.1.2 ++ [m]).IsChain (fun a b => f z b a = true ∧ f z a b = false) := by
        rw [List.isChain_append]
        exact ⟨hch, List.IsChain.singleton _, fun l hl y hy => by
          simp at hy; subst hy; exact hlast l hl⟩
      let c : {p // good p} := ⟨(p.1.1 ++ [z p.1.1.length], p.1.2 ++ [m]),
        by simp [p.2.1], z, hcyl, hch'⟩
      have hc' : IsWellFounded.rank R c < IsWellFounded.rank R p :=
        IsWellFounded.rank_lt_of_rel ⟨_, _, rfl, rfl⟩
      refine lt_of_le_of_lt (le_of_forall_lt fun δ hδ => ?_) hc'
      have hmα : γ < α.1 := by
        rw [← hgm]; show g m ∈ Set.Iio α.1; rw [← hg.2.1]; exact ⟨m, hm, rfl⟩
      have : δ ∈ g '' {k | f z k k = true} := by rw [hg.2.1]; exact hδ.trans hmα
      obtain ⟨k, hk, hgk⟩ := this
      refine ih δ hδ c hcyl hch' k hk hgk (fun l hl => ?_)
      have : l = m := by simpa [c, eq_comm] using hl
      subst this
      have h1 : f z k l = true := (hg.2.2 _ _).2 ⟨hk, hm, by rw [hgk, hgm]; exact hδ.le⟩
      refine ⟨h1, Bool.eq_false_iff.2 fun h => ?_⟩
      have := ((hg.2.2 _ _).1 h).2.2
      rw [hgk, hgm] at this
      exact absurd hδ (not_lt.2 this)
  show α.1 < Order.succ ρ
  rw [Order.lt_succ_iff]
  refine le_of_forall_lt fun δ hδ => ?_
  have : δ ∈ g '' {k | f z k k = true} := by rw [hg.2.1]; exact hδ
  obtain ⟨k, hk, hgk⟩ := this
  exact step δ root rfl List.IsChain.nil k hk hgk (by simp [root])

theorem part2 (D : Set (Set CO)) (hD : Dichotomy D) (r : CO → ℕ → Bool)
    (h : ∀ n, {α | r α n = true} ∈ D) :
    (∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β) ∧ ¬ Function.Injective r := by
  have : ∀ n, ∃ C : Set CO, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α n = r β n := by
    intro n
    rcases hD _ (h n) with ⟨C, hC, hs⟩ | ⟨C, hC, hs⟩
    · exact ⟨C, hC, fun a ha b hb => (hs ha).trans (hs hb).symm⟩
    · refine ⟨C, hC, fun a ha b hb => ?_⟩
      have h1 : r a n = false := Bool.eq_false_iff.2 (Set.disjoint_left.1 hs ha)
      have h2 : r b n = false := Bool.eq_false_iff.2 (Set.disjoint_left.1 hs hb)
      rw [h1, h2]
  choose C hC hv using this
  have hI := IsClub.iInter_of_countable cofne hC
  have con : ∀ α ∈ ⋂ n, C n, ∀ β ∈ ⋂ n, C n, r α = r β := fun a ha b hb =>
    funext fun n => hv n a (Set.mem_iInter.1 ha n) b (Set.mem_iInter.1 hb n)
  refine ⟨⟨_, hI, con⟩, fun inj => ?_⟩
  obtain ⟨a, ha, _⟩ := hI.isCofinal ⟨0, omega_pos 1⟩
  obtain ⟨b, hb, hab⟩ := hI.isCofinal ⟨Order.succ a.1, (isSuccLimit_omega 1).succ_lt a.2⟩
  have : a < b := lt_of_lt_of_le (Order.lt_succ a.1) hab
  exact this.ne (inj (con a ha b hb))

theorem codes (α : CO) : ∃ x, Codes x α := by
  classical
  have : Countable (Set.Iio α.1) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
      ← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord, Cardinal.ord_aleph]
    exact α.2
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Set.Iio α.1)
  let g : ℕ → Ordinal := fun n => if h : ∃ a, e a = n then h.choose.1 else 0
  have ge : ∀ a, g (e a) = a.1 := by
    intro a
    have h : ∃ b, e b = e a := ⟨a, rfl⟩
    simp only [g, dif_pos h]
    rw [he h.choose_spec]
  let x : Real2 := fun m n => decide (∃ a b, e a = m ∧ e b = n ∧ a.1 ≤ b.1)
  have fld : {n | x n n = true} = Set.range e := by
    ext n
    simp only [x, Set.mem_setOf_eq, decide_eq_true_eq, Set.mem_range]
    constructor
    · rintro ⟨a, _, h, _, _⟩; exact ⟨a, h⟩
    · rintro ⟨a, h⟩; exact ⟨a, a, h, h, le_rfl⟩
  refine ⟨x, g, ?_, ?_, fun m n => ?_⟩
  · rw [fld]; rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [ge, ge] at h; rw [Subtype.ext h]
  · rw [fld]; ext o
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; rw [ge]; exact a.2
    · intro ho; exact ⟨_, ⟨⟨o, ho⟩, rfl⟩, ge _⟩
  · have d : ∀ k, x k k = true ↔ ∃ a, e a = k := fun k => by
      have := Set.ext_iff.1 fld k; exact this
    rw [d, d]
    simp only [x, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, by rwa [ge, ge]⟩
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, h⟩
      rw [ge, ge] at h; exact ⟨a, b, rfl, rfl, h⟩

end OMA_H_S

open OMA.S_mo_251126 Cardinal Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_251126.main := by
  have b : ∀ X ∈ DefinableSets {A | MeasureTheory.AnalyticSet A}, ∃ β : CO, ∀ α ∈ X, α < β := by
    rintro X ⟨A, hA, hc, rfl⟩
    exact OMA_H_S.bdd A hA hc
  refine ⟨b, ?_, OMA_H_S.part2, ?_⟩
  · intro X hX
    obtain ⟨β, hβ⟩ := b X hX
    refine Or.inr ⟨Set.Ici β, ⟨?_, fun a => ⟨max a β, (show β ≤ max a β from le_max_right _ _), le_max_left _ _⟩⟩,
      Set.disjoint_left.2 fun a ha h => not_lt.2 ha (hβ a h)⟩
    intro t ht ht0 _ y hy
    obtain ⟨c, hc⟩ := ht0
    exact le_trans (ht hc) (hy.1 hc)
  · intro h
    have le : Cardinal.lift.{0} #CO ≤ Cardinal.lift.{1} #(ℕ → Bool) := by
      rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
      simp
      exact aleph0_lt_continuum
    obtain ⟨r⟩ := Cardinal.lift_mk_le'.1 le
    refine (OMA_H_S.part2 _ h r fun n => ?_).2 r.injective
    refine ⟨{x | ∃ α : CO, r α n = true ∧ Codes x α}, Set.mem_univ _,
      fun x ⟨α, _, hx⟩ => ⟨α, hx⟩, ?_⟩
    ext α
    constructor
    · intro hα
      obtain ⟨x, hx⟩ := OMA_H_S.codes α
      exact ⟨x, ⟨α, hα, hx⟩, hx⟩
    · rintro ⟨x, ⟨β, hβ, hxβ⟩, hxα⟩
      have : β = α := Subtype.ext (OMA_H_S.uniq x _ _ hxβ hxα)
      subst this; exact hβ

