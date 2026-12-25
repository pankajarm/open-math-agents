import OMAStatements.S_mo_296913
import Mathlib

namespace OMA_H_S

open OMA.S_mo_296913 Cardinal Ordinal

universe u

def Good (κ : Cardinal.{u}) (a b : Ordinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) : Prop :=
  ∀ α, a < α → α ≤ b → Order.IsSuccLimit α →
    ClubIn (C α) α ∧ (∀ x ∈ C α, a < x) ∧ OtpLE (C α) κ ∧
      ∀ γ < α, LimPt (C α) γ → C γ = C α ∩ Set.Iio γ

lemma club (κ : Cardinal.{u}) (a b : Ordinal.{u}) (hab : a < b) (hb : Order.IsSuccLimit b)
    (hc : b.card ≤ κ) : ∃ D : Set Ordinal.{u}, ClubIn D b ∧ (∀ x ∈ D, a < x) ∧ OtpLE D κ := by
  classical
  have h1 : #(Set.Iio b) ≤ #(Set.Iio κ.ord) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, card_ord]
    exact hc
  obtain ⟨e⟩ := h1
  let h : Ordinal.{u} → Ordinal.{u} := fun i =>
    if H : ∃ x : Set.Iio b, (e x).1 = i then (Classical.choose H).1 else 0
  have hlt : ∀ i, h i < b := by
    intro i
    simp only [h]
    split_ifs with H
    · exact (Classical.choose H).2
    · exact lt_of_le_of_lt (zero_le : (0 : Ordinal) ≤ a) hab
  have hsur : ∀ x < b, ∃ i < κ.ord, h i = x := by
    intro x hx
    refine ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, ?_⟩
    have H : ∃ y : Set.Iio b, (e y).1 = (e ⟨x, hx⟩).1 := ⟨_, rfl⟩
    simp only [h, dif_pos H]
    have := e.injective (Subtype.ext (Classical.choose_spec H))
    rw [this]
  let D0 : Set Ordinal.{u} := {x | a < x ∧ ∃ i, h i = x ∧ ∀ j < i, h j < x}
  have next : ∀ x, a ≤ x → x < b → sInf {i | x < h i} < κ.ord ∧ x < h (sInf {i | x < h i}) ∧
      h (sInf {i | x < h i}) ∈ D0 := by
    intro x hax hx
    obtain ⟨i, hi, hix⟩ := hsur (Order.succ x) (hb.succ_lt hx)
    have hm : i ∈ {i | x < h i} := by
      show x < h i
      rw [hix]; exact Order.lt_succ x
    have hmem : x < h (sInf {i | x < h i}) := csInf_mem (s := {i | x < h i}) ⟨i, hm⟩
    refine ⟨lt_of_le_of_lt (csInf_le' hm) hi, hmem, lt_of_le_of_lt hax hmem, _, rfl, ?_⟩
    intro j hj
    have : ¬ x < h j := fun c => not_lt_of_ge (csInf_le' (s := {i | x < h i}) c) hj
    exact lt_of_le_of_lt (not_lt.1 this) hmem
  have D0b : ∀ x ∈ D0, x < b := by
    rintro x ⟨-, i, rfl, -⟩
    exact hlt i
  let D : Set Ordinal.{u} := D0 ∪ {x | x < b ∧ LimPt D0 x}
  have Db : ∀ x ∈ D, x < b := by
    rintro x (hx | hx)
    · exact D0b x hx
    · exact hx.1
  have Da : ∀ x ∈ D, a < x := by
    rintro x (hx | ⟨_, hx0, hx⟩)
    · exact hx.1
    · obtain ⟨y, hy, _, hyx⟩ := hx 0 (pos_iff_ne_zero.2 hx0)
      exact hy.1.trans hyx
  refine ⟨D, ⟨Db, ?_, ?_⟩, Da, ?_⟩
  · intro x hx
    have hm : max a x < b := max_lt hab hx
    obtain ⟨_, h2, h3⟩ := next _ (le_max_left a x) hm
    exact ⟨_, Or.inl h3, lt_of_le_of_lt (le_max_right _ _) h2⟩
  · intro γ hγ hl
    refine Or.inr ⟨hγ, hl.1, fun c hc => ?_⟩
    obtain ⟨x, hx, hcx, hxg⟩ := hl.2 c hc
    rcases hx with hx | ⟨_, _, hx⟩
    · exact ⟨x, hx, hcx, hxg⟩
    · obtain ⟨y, hy, hcy, hyx⟩ := hx c hcx
      exact ⟨y, hy, hcy, hyx.trans hxg⟩
  · refine ⟨fun x => sInf {i | x < h i}, ?_, ?_⟩
    · intro x hx y hy hxy
      have key : ∃ z ∈ D0, x < z ∧ z ≤ y := by
        rcases hy with hy | ⟨_, _, hy⟩
        · exact ⟨y, hy, hxy, le_rfl⟩
        · obtain ⟨z, hz, h1, h2⟩ := hy x hxy
          exact ⟨z, hz, h1, h2.le⟩
      obtain ⟨z, ⟨_, i, hiz, hrec⟩, hxz, hzy⟩ := key
      have hxi : sInf {i | x < h i} ≤ i := csInf_le' (show x < h i by rw [hiz]; exact hxz)
      have hyn := (next y (Da y hy).le (Db y hy)).2.1
      refine lt_of_le_of_lt hxi (lt_of_not_ge fun c => ?_)
      rcases c.lt_or_eq with c | c
      · exact absurd ((hrec _ c).trans_le hzy) (not_lt.2 hyn.le)
      · simp only at c
        rw [c, hiz] at hyn
        exact absurd hzy (not_le.2 hyn)
    · intro x hx
      exact (next x (Da x hx).le (Db x hx)).1

lemma main_ind (κ : Cardinal.{u}) (b : Ordinal.{u}) : b.card ≤ κ → ∀ a, ∃ C, Good κ a b C := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b IH =>
    intro hc a
    by_cases hab : a < b
    swap
    · exact ⟨fun _ => ∅, fun α h1 h2 _ => absurd (h1.trans_le h2) hab⟩
    by_cases hb : Order.IsSuccLimit b
    swap
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with h0 | ⟨c, hcb⟩ | h
      · subst h0; exact absurd hab (by simp)
      · have hcb' : c < b := by rw [← hcb]; exact Order.lt_succ c
        obtain ⟨C, hC⟩ := IH c hcb' ((card_le_card hcb'.le).trans hc) a
        refine ⟨C, fun α h1 h2 h3 => hC α h1 ?_ h3⟩
        rcases h2.lt_or_eq with h2 | h2
        · rw [← hcb] at h2; exact Order.lt_succ_iff.1 h2
        · exact absurd (h2 ▸ h3) hb
      · exact absurd h hb
    obtain ⟨D, hD, Da, f, hf, hfk⟩ := club κ a b hab hb hc
    let e : Ordinal.{u} → Ordinal.{u} := fun α => sSup (insert a (D ∩ Set.Iio α))
    let g : Ordinal.{u} → Ordinal.{u} := fun α => sInf {d | d ∈ D ∧ α ≤ d}
    have ch : ∀ f' a', ∃ C : Ordinal.{u} → Set Ordinal.{u}, f' < b → Good κ a' f' C := by
      intro f' a'
      by_cases h : f' < b
      · obtain ⟨C, hC⟩ := IH f' h ((card_le_card h.le).trans hc) a'
        exact ⟨C, fun _ => hC⟩
      · exact ⟨fun _ => ∅, fun h' => absurd h' h⟩
    choose E hE using ch
    refine ⟨fun α => if LimPt D α then D ∩ Set.Iio α else E (g α) (e α) α, ?_⟩
    intro α haα hαb hα
    by_cases hl : LimPt D α
    · simp only [if_pos hl]
      refine ⟨⟨Set.inter_subset_right, ?_, ?_⟩, fun x hx => Da x hx.1, ⟨f, hf.mono Set.inter_subset_left,
        fun x hx => hfk x hx.1⟩, ?_⟩
      · intro c hc'
        obtain ⟨x, hx, h1, h2⟩ := hl.2 c hc'
        exact ⟨x, ⟨hx, h2⟩, h1⟩
      · intro γ hγ hg
        refine ⟨hD.2.2 γ (hγ.trans_le hαb) ⟨hg.1, fun c hc' => ?_⟩, hγ⟩
        obtain ⟨x, hx, h1, h2⟩ := hg.2 c hc'
        exact ⟨x, hx.1, h1, h2⟩
      · intro γ hγ hg
        have hg' : LimPt D γ := ⟨hg.1, fun c hc' => by
          obtain ⟨x, hx, h1, h2⟩ := hg.2 c hc'
          exact ⟨x, hx.1, h1, h2⟩⟩
        rw [if_pos hg', Set.inter_assoc, Set.Iio_inter_Iio, min_eq_right hγ.le]
    · have hαb' : α < b := by
        refine lt_of_le_of_ne hαb fun h => hl ?_
        subst h
        refine ⟨(lt_of_le_of_lt (zero_le : (0 : Ordinal) ≤ a) haα).ne', fun c hc' => ?_⟩
        obtain ⟨x, hx, h1⟩ := hD.2.1 c hc'
        exact ⟨x, hx, h1, hD.1 hx⟩
      have hne : {d | d ∈ D ∧ α ≤ d}.Nonempty := by
        obtain ⟨x, hx, h1⟩ := hD.2.1 α hαb'
        exact ⟨x, hx, h1.le⟩
      have hg1 : g α ∈ D ∧ α ≤ g α := csInf_mem hne
      have hbdd : ∀ β, BddAbove (insert a (D ∩ Set.Iio β)) := fun β =>
        (bddAbove_Iio.mono (Set.inter_subset_right (s := D) (t := Set.Iio β))).insert a
      have heα : e α < α := by
        have : ∃ c < α, ∀ x ∈ D, c < x → ¬ x < α := by
          by_contra hcon
          push Not at hcon
          exact hl ⟨(lt_of_le_of_lt (zero_le : (0 : Ordinal) ≤ a) haα).ne', hcon⟩
        obtain ⟨c, hcα, hc'⟩ := this
        refine lt_of_le_of_lt (csSup_le (Set.insert_nonempty _ _) ?_) (max_lt haα hcα)
        rintro x (rfl | ⟨hx, hxα⟩)
        · exact le_max_left _ _
        · exact le_trans (not_lt.1 fun h => hc' x hx h hxα) (le_max_right _ _)
      have hae : a ≤ e α := le_csSup (hbdd α) (Set.mem_insert _ _)
      have good := hE (g α) (e α) (hD.1 hg1.1) α heα hg1.2 hα
      simp only [if_neg hl]
      obtain ⟨g1, g2, g3, g4⟩ := good
      refine ⟨g1, fun x hx => lt_of_le_of_lt hae (g2 x hx), g3, ?_⟩
      intro γ hγ hg
      have heγ : e α < γ := by
        obtain ⟨x, hx, _, h2⟩ := hg.2 0 (pos_iff_ne_zero.2 hg.1)
        exact (g2 x hx).trans h2
      have hsame : D ∩ Set.Iio γ = D ∩ Set.Iio α := by
        ext x
        refine ⟨fun h => ⟨h.1, h.2.trans hγ⟩, fun h => ⟨h.1, ?_⟩⟩
        exact lt_of_le_of_lt (le_csSup (hbdd α) (Set.mem_insert_of_mem _ h)) heγ
      have he : e γ = e α := by simp only [e, hsame]
      have hgg : g γ = g α := by
        have : {d | d ∈ D ∧ γ ≤ d} = {d | d ∈ D ∧ α ≤ d} := by
          ext x
          refine ⟨fun h => ⟨h.1, not_lt.1 fun c => ?_⟩, fun h => ⟨h.1, hγ.le.trans h.2⟩⟩
          have : x ∈ D ∩ Set.Iio γ := by rw [hsame]; exact ⟨h.1, c⟩
          exact not_lt.2 h.2 this.2
        simp only [g, this]
      have hnl : ¬ LimPt D γ := by
        intro h
        obtain ⟨x, hx, h1, h2⟩ := h.2 (e α) heγ
        have : x ∈ D ∩ Set.Iio α := by rw [← hsame]; exact ⟨hx, h2⟩
        exact not_lt.2 (le_csSup (hbdd α) (Set.mem_insert_of_mem _ this)) h1
      rw [if_neg hnl, he, hgg]
      exact g4 γ hγ hg

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_296913.main := by
  intro κ lam hκ hlam
  refine ⟨fun S => ⟨fun h β hβ α hα => h α (hα.trans hβ), fun h α hα hl => ?_⟩, fun β hβ => ?_⟩
  · have hlim := Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))
    exact h (Order.succ α) (hlim.succ_lt hα) α (Order.lt_succ α) hl
  · have hc : β.card ≤ κ := Order.lt_succ_iff.1 (Cardinal.lt_ord.1 hβ)
    obtain ⟨C, hC⟩ := OMA_H_S.main_ind κ β hc 0
    refine ⟨fun α => {C α}, fun α hα hl => ?_⟩
    have hpos : (0 : Ordinal) < α := by simpa using hl.bot_lt
    obtain ⟨g1, g2, g3, g4⟩ := hC α hpos hα.le hl
    refine ⟨Set.singleton_nonempty _, ?_, ?_⟩
    · rw [Cardinal.mk_singleton, Cardinal.one_le_lift_iff]; exact hlam
    · rintro D rfl
      exact ⟨g1, g3, fun γ hγ h => (g4 γ hγ h).symm⟩
