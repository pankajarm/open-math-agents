import OMAStatements.S_mo_298194_c2
import Mathlib.Tactic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

namespace OMAW298194

open MeasureTheory

/-- countable or cocountable -/
def CCP (S : Set ℝ) : Prop := S.Countable ∨ Sᶜ.Countable

def CC : Type := {S : Set ℝ // CCP S}

theorem CC.ext {a b : CC} (h : a.1 = b.1) : a = b := Subtype.ext h

theorem ccp_union {x y : Set ℝ} (hx : CCP x) (hy : CCP y) : CCP (x ∪ y) := by
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact Or.inl (hx.union hy)
    · exact Or.inr (hy.mono (Set.compl_subset_compl.2 Set.subset_union_right))
  · exact Or.inr (hx.mono (Set.compl_subset_compl.2 Set.subset_union_left))

theorem ccp_inter {x y : Set ℝ} (hx : CCP x) (hy : CCP y) : CCP (x ∩ y) := by
  rcases hx with hx | hx
  · exact Or.inl (hx.mono Set.inter_subset_left)
  · rcases hy with hy | hy
    · exact Or.inl (hy.mono Set.inter_subset_right)
    · refine Or.inr ?_
      rw [Set.compl_inter]
      exact hx.union hy

instance instPO : PartialOrder CC := inferInstanceAs (PartialOrder {S : Set ℝ // CCP S})

instance instLat : Lattice CC where
  sup a b := ⟨a.1 ∪ b.1, ccp_union a.2 b.2⟩
  le_sup_left a b := (Set.subset_union_left : a.1 ⊆ a.1 ∪ b.1)
  le_sup_right a b := (Set.subset_union_right : b.1 ⊆ a.1 ∪ b.1)
  sup_le a b c hac hbc := (Set.union_subset hac hbc : a.1 ∪ b.1 ⊆ c.1)
  inf a b := ⟨a.1 ∩ b.1, ccp_inter a.2 b.2⟩
  inf_le_left a b := (Set.inter_subset_left : a.1 ∩ b.1 ⊆ a.1)
  inf_le_right a b := (Set.inter_subset_right : a.1 ∩ b.1 ⊆ b.1)
  le_inf a b c hab hac := (Set.subset_inter hab hac : a.1 ⊆ b.1 ∩ c.1)

instance instBO : BoundedOrder CC where
  top := ⟨Set.univ, Or.inr (by simp)⟩
  le_top a := Set.subset_univ a.1
  bot := ⟨∅, Or.inl Set.countable_empty⟩
  bot_le a := Set.empty_subset a.1

theorem le_iff {a b : CC} : a ≤ b ↔ a.1 ⊆ b.1 := Iff.rfl

theorem sup_val (a b : CC) : (a ⊔ b).1 = a.1 ∪ b.1 := rfl

theorem top_val : (⊤ : CC).1 = Set.univ := rfl

def Big (A : Set CC) : Prop :=
  ∃ w : Set ℝ, w.Countable ∧ ∀ S : CC, S.1.Countable → w ⊆ S.1 → S ∈ A

theorem Big.mono {A B : Set CC} (h : Big A) (hAB : A ⊆ B) : Big B := by
  obtain ⟨w, hw, hS⟩ := h
  exact ⟨w, hw, fun S h1 h2 => hAB (hS S h1 h2)⟩

theorem big_univ : Big (Set.univ : Set CC) :=
  ⟨∅, Set.countable_empty, fun _ _ _ => Set.mem_univ _⟩

theorem big_iInter {f : ℕ → Set CC} (h : ∀ i, Big (f i)) : Big (⋂ i, f i) := by
  choose w hw hS using h
  exact ⟨⋃ i, w i, Set.countable_iUnion hw, fun S h1 h2 =>
    Set.mem_iInter.2 fun i => hS i S h1 ((Set.subset_iUnion w i).trans h2)⟩

theorem not_big_disjoint {A B : Set CC} (hA : Big A) (hB : Big B) (hd : Disjoint A B) : False := by
  obtain ⟨w, hw, hS⟩ := hA
  obtain ⟨v, hv, hT⟩ := hB
  let S : CC := ⟨w ∪ v, Or.inl (hw.union hv)⟩
  exact Set.disjoint_left.1 hd (hS S (hw.union hv) Set.subset_union_left)
    (hT S (hw.union hv) Set.subset_union_right)

theorem not_big_empty : ¬ Big (∅ : Set CC) := fun h =>
  not_big_disjoint h h (Set.empty_disjoint _)

instance instMS : MeasurableSpace CC where
  MeasurableSet' A := Big A ∨ Big Aᶜ
  measurableSet_empty := Or.inr (by rw [Set.compl_empty]; exact big_univ)
  measurableSet_compl := fun A h => by
    rcases h with h | h
    · exact Or.inr (by rw [compl_compl]; exact h)
    · exact Or.inl h
  measurableSet_iUnion := fun f h => by
    by_cases hb : ∃ i, Big (f i)
    · obtain ⟨i, hi⟩ := hb
      exact Or.inl (hi.mono (Set.subset_iUnion f i))
    · right
      rw [Set.compl_iUnion]
      apply big_iInter
      intro i
      exact (h i).resolve_left (fun hh => hb ⟨i, hh⟩)

theorem meas_iff (A : Set CC) : MeasurableSet A ↔ Big A ∨ Big Aᶜ := Iff.rfl

open Classical in
noncomputable def P : Measure CC :=
  Measure.ofMeasurable (fun A _ => if Big A then 1 else 0) (by simp [not_big_empty]) (by
    intro f h hd
    by_cases hb : ∃ i, Big (f i)
    · obtain ⟨i, hi⟩ := hb
      have hU : Big (⋃ i, f i) := hi.mono (Set.subset_iUnion f i)
      rw [if_pos hU, tsum_eq_single i]
      · rw [if_pos hi]
      · intro j hj
        rw [if_neg]
        intro hbj
        exact not_big_disjoint hbj hi (hd hj)
    · have hU : ¬ Big (⋃ i, f i) := by
        intro hU
        have h2 : Big (⋃ i, f i)ᶜ := by
          rw [Set.compl_iUnion]
          exact big_iInter (fun i => ((meas_iff _).1 (h i)).resolve_left (fun hh => hb ⟨i, hh⟩))
        exact not_big_disjoint hU h2 disjoint_compl_right
      rw [if_neg hU]
      symm
      rw [ENNReal.tsum_eq_zero]
      intro i
      rw [if_neg]
      exact fun hh => hb ⟨i, hh⟩)

theorem P_big {A : Set CC} (h : Big A) : P A = 1 := by
  rw [P, Measure.ofMeasurable_apply _ ((meas_iff A).2 (Or.inl h)), if_pos h]

theorem P_small {A : Set CC} (h : Big Aᶜ) : P A = 0 := by
  rw [P, Measure.ofMeasurable_apply _ ((meas_iff A).2 (Or.inr h)), if_neg]
  intro hA
  exact not_big_disjoint hA h disjoint_compl_right

instance instProb : IsProbabilityMeasure P := ⟨P_big big_univ⟩

theorem exists_notMem {S : Set ℝ} (hS : S.Countable) : ∃ x, x ∉ S := by
  by_contra hc
  apply Cardinal.not_countable_real
  have : S = Set.univ := Set.eq_univ_of_forall (fun x => by_contra fun hx => hc ⟨x, hx⟩)
  rw [← this]
  exact hS

def sing (x : ℝ) : CC := ⟨{x}, Or.inl (Set.countable_singleton x)⟩

theorem sing_mem (x : ℝ) : sing x ∈ OMA.S_mo_298194_c2.JI CC := by
  intro a b ha hb hab
  have h1 : a.1 ⊆ {x} := le_iff.1 (hab ▸ le_sup_left)
  have h2 : b.1 ⊆ {x} := le_iff.1 (hab ▸ le_sup_right)
  rcases Set.subset_singleton_iff_eq.1 h1 with h1 | h1
  · rcases Set.subset_singleton_iff_eq.1 h2 with h2 | h2
    · have h3 := congrArg Subtype.val hab
      rw [sup_val, h1, h2] at h3
      have h4 : (sing x).1 = {x} := rfl
      rw [h4, Set.union_empty] at h3
      exact Set.singleton_ne_empty x h3.symm
    · exact hb (CC.ext h2)
  · exact ha (CC.ext h1)

theorem JI_countable {g : CC} (hg : g ∈ OMA.S_mo_298194_c2.JI CC) : g.1.Countable := by
  by_contra hc
  have hco : g.1ᶜ.Countable := g.2.resolve_left hc
  have hne : g.1.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    exact hc (hn ▸ Set.countable_empty)
  obtain ⟨x, hx⟩ := hne
  have hne2 : ∃ y ∈ g.1, y ≠ x := by
    by_contra hn
    apply hc
    refine (Set.countable_singleton x).mono ?_
    intro y hy
    by_contra hyx
    exact hn ⟨y, hy, hyx⟩
  obtain ⟨y, hy, hyx⟩ := hne2
  have hcc : ∀ z : ℝ, CCP (g.1 \ {z}) := fun z => by
    refine Or.inr ((hco.union (Set.countable_singleton z)).mono ?_)
    intro t ht
    by_cases htz : t = z
    · exact Or.inr htz
    · left
      intro htg
      exact ht ⟨htg, htz⟩
  let a : CC := ⟨g.1 \ {x}, hcc x⟩
  let b : CC := ⟨g.1 \ {y}, hcc y⟩
  have ha : a ≠ g := by
    intro h
    have h1 : a.1 = g.1 := congrArg Subtype.val h
    have h2 : x ∈ a.1 := h1 ▸ hx
    exact h2.2 rfl
  have hb : b ≠ g := by
    intro h
    have h1 : b.1 = g.1 := congrArg Subtype.val h
    have h2 : y ∈ b.1 := h1 ▸ hy
    exact h2.2 rfl
  apply hg a b ha hb
  apply CC.ext
  rw [sup_val]
  ext z
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hz
    by_cases hzx : z = x
    · right
      refine ⟨hz, ?_⟩
      intro hzy
      exact hyx (hzy.symm.trans hzx)
    · exact Or.inl ⟨hz, hzx⟩

theorem lub : IsLUB (OMA.S_mo_298194_c2.JI CC) ⊤ := by
  refine ⟨fun g _ => le_top, fun u hu => ?_⟩
  rw [le_iff, top_val]
  intro x _
  exact le_iff.1 (hu (sing_mem x)) (Set.mem_singleton x)

theorem card : Cardinal.mk CC = Cardinal.continuum := by
  apply le_antisymm
  · have h1 : Cardinal.mk (Set.range (singleton : ℝ → Set ℝ)) ≤ Cardinal.continuum := by
      rw [← Cardinal.mk_real]
      exact Cardinal.mk_range_le
    have h2 := MeasurableSpace.cardinal_measurableSet_le_continuum h1
    refine le_trans ?_ h2
    have hm : ∀ S : Set ℝ, S.Countable →
        @MeasurableSet ℝ (MeasurableSpace.generateFrom (Set.range singleton)) S := by
      intro S hS
      rw [← Set.biUnion_of_singleton S]
      exact @MeasurableSet.biUnion ℝ ℝ (MeasurableSpace.generateFrom (Set.range singleton)) _ _ hS
        (fun x _ => MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩)
    have hm2 : ∀ S : CC,
        @MeasurableSet ℝ (MeasurableSpace.generateFrom (Set.range singleton)) S.1 := by
      intro S
      rcases S.2 with h | h
      · exact hm _ h
      · exact @MeasurableSet.of_compl ℝ _ (MeasurableSpace.generateFrom (Set.range singleton))
          (hm _ h)
    refine Cardinal.mk_le_of_injective (f := fun S : CC => ⟨S.1, hm2 S⟩) ?_
    intro S T h
    have h3 : S.1 = T.1 := congrArg (fun z => z.1) h
    exact CC.ext h3
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := sing) ?_
    intro x y h
    exact Set.singleton_injective (congrArg Subtype.val h)

theorem ideals (I : Order.Ideal CC) : MeasurableSet (I : Set CC) := by
  rw [meas_iff]
  by_cases h : ∀ S : CC, S.1.Countable → S ∈ I
  · exact Or.inl ⟨∅, Set.countable_empty, fun S hS _ => h S hS⟩
  · right
    push Not at h
    obtain ⟨S, hS, hSI⟩ := h
    refine ⟨S.1, hS, fun T _ hT hTI => hSI ?_⟩
    exact I.lower (le_iff.2 hT) hTI

theorem filters (F : Order.PFilter CC) : MeasurableSet (F : Set CC) := by
  rw [meas_iff]
  by_cases h : ∃ S : CC, S.1.Countable ∧ S ∈ F
  · obtain ⟨S, hS, hSF⟩ := h
    exact Or.inl ⟨S.1, hS, fun T _ hT => Order.PFilter.mem_of_le (le_iff.2 hT) hSF⟩
  · right
    exact ⟨∅, Set.countable_empty, fun S hS _ hSF => h ⟨S, hS, hSF⟩⟩

theorem singletons (S : CC) : P {S} = 0 := by
  apply P_small
  by_cases h : S.1.Countable
  · obtain ⟨x, hx⟩ := exists_notMem h
    refine ⟨{x}, Set.countable_singleton x, fun T _ hT hTS => hx ?_⟩
    have h1 : T = S := hTS
    rw [← h1]
    exact hT rfl
  · refine ⟨∅, Set.countable_empty, fun T hT _ hTS => h ?_⟩
    have h1 : T = S := hTS
    rw [← h1]
    exact hT

end OMAW298194

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298194_c2.main) := by
  intro h
  obtain ⟨g, hg, hlt⟩ := h OMAW298194.CC OMAW298194.P OMAW298194.card OMAW298194.lub
    OMAW298194.ideals OMAW298194.filters OMAW298194.singletons
  have h1 : OMAW298194.P (Set.Ici g) = 1 :=
    OMAW298194.P_big ⟨g.1, OMAW298194.JI_countable hg, fun S _ hS => hS⟩
  rw [h1] at hlt
  exact lt_irrefl _ hlt
