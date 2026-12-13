import OMAStatements.S_mo_323325
import Mathlib

namespace W20k
open OMA.S_mo_323325

theorem fin_col {I : Type} [DecidableEq I] (g : I → I) :
    ∀ W : Finset I, ∃ c : I → Fin 3, ∀ i ∈ W, g i ∈ W → g i ≠ i → c (g i) ≠ c i := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with hW | hW
    · exact ⟨fun _ => 0, by simp [hW]⟩
    · have hex : ∃ v ∈ W, (W.filter (fun u => g u = v ∧ u ≠ v)).card ≤ 1 := by
        by_contra hcon
        push_neg at hcon
        have hsum : ∑ v ∈ W, (W.filter (fun u => g u = v ∧ u ≠ v)).card ≤ W.card := by
          calc ∑ v ∈ W, (W.filter (fun u => g u = v ∧ u ≠ v)).card
              ≤ ∑ v ∈ W, (W.filter (fun u => g u = v)).card := by
                apply Finset.sum_le_sum
                intro v _
                apply Finset.card_le_card
                intro u hu
                simp only [Finset.mem_filter] at hu ⊢
                exact ⟨hu.1, hu.2.1⟩
            _ = ∑ v ∈ W, ∑ u ∈ W, (if g u = v then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro v _
                rw [Finset.card_filter]
            _ = ∑ u ∈ W, ∑ v ∈ W, (if g u = v then 1 else 0) := Finset.sum_comm
            _ = ∑ u ∈ W, (if g u ∈ W then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.sum_ite_eq]
            _ ≤ ∑ u ∈ W, 1 := by
                apply Finset.sum_le_sum
                intro u _
                split_ifs <;> simp
            _ = W.card := by simp
        have h2 : 2 * W.card ≤ ∑ v ∈ W, (W.filter (fun u => g u = v ∧ u ≠ v)).card := by
          calc 2 * W.card = ∑ v ∈ W, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun v hv => hcon v hv)
        have hpos := hW.card_pos
        omega
      obtain ⟨v, hv, hdeg⟩ := hex
      obtain ⟨c, hc⟩ := ih (W.erase v) (Finset.erase_ssubset hv)
      let B : Finset (Fin 3) := ((W.filter (fun u => g u = v ∧ u ≠ v)).image c) ∪
        (if g v ∈ W ∧ g v ≠ v then {c (g v)} else ∅)
      have hB : B.card ≤ 2 := by
        have e1 := Finset.card_image_le (s := W.filter (fun u => g u = v ∧ u ≠ v)) (f := c)
        have e2 : (if g v ∈ W ∧ g v ≠ v then {c (g v)} else (∅ : Finset (Fin 3))).card ≤ 1 := by
          split_ifs <;> simp
        have e3 := Finset.card_union_le ((W.filter (fun u => g u = v ∧ u ≠ v)).image c)
          (if g v ∈ W ∧ g v ≠ v then {c (g v)} else (∅ : Finset (Fin 3)))
        exact le_trans e3 (by omega)
      have hk : ∃ k : Fin 3, k ∉ B := by
        by_contra hh
        push_neg at hh
        have hsub : (Finset.univ : Finset (Fin 3)) ⊆ B := fun k _ => hh k
        have := Finset.card_le_card hsub
        simp at this
        omega
      obtain ⟨k, hkB⟩ := hk
      refine ⟨Function.update c v k, ?_⟩
      intro i hi hgi hne
      by_cases hiv : i = v
      · subst hiv
        rw [Function.update_of_ne hne, Function.update_self]
        intro h
        apply hkB
        simp only [B, Finset.mem_union]
        right
        rw [if_pos ⟨hgi, hne⟩]
        simp [h]
      · by_cases hgv : g i = v
        · rw [hgv, Function.update_self, Function.update_of_ne hiv]
          intro h
          apply hkB
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          left
          exact ⟨i, ⟨hi, hgv, hiv⟩, h.symm⟩
        · rw [Function.update_of_ne hgv, Function.update_of_ne hiv]
          exact hc i (Finset.mem_erase.mpr ⟨hiv, hi⟩) (Finset.mem_erase.mpr ⟨hgv, hgi⟩) hne

theorem katetov {I : Type} (g : I → I) : ∃ c : I → Fin 3, ∀ i : I, g i ≠ i → c (g i) ≠ c i := by
  classical
  let G : SimpleGraph I := SimpleGraph.fromRel (fun i j => g i = j)
  have hfin : ∀ G' : G.Subgraph, G'.verts.Finite → G'.coe →g (⊤ : SimpleGraph (Fin 3)) := by
    intro G' hG'
    have hcol := fin_col g hG'.toFinset
    have hc := Classical.choose_spec hcol
    refine ⟨fun v => Classical.choose hcol v.1, ?_⟩
    intro a b hab
    have hG : a.1 ≠ b.1 ∧ (g a.1 = b.1 ∨ g b.1 = a.1) :=
      (SimpleGraph.fromRel_adj _ _ _).mp (G'.adj_sub hab)
    have ha : a.1 ∈ hG'.toFinset := (Set.Finite.mem_toFinset hG').mpr a.2
    have hb : b.1 ∈ hG'.toFinset := (Set.Finite.mem_toFinset hG').mpr b.2
    rw [SimpleGraph.top_adj]
    rcases hG.2 with h | h
    · have := hc a.1 ha (h ▸ hb) (by rw [h]; exact fun e => hG.1 e.symm)
      rw [h] at this
      exact fun e => this e.symm
    · have := hc b.1 hb (h ▸ ha) (by rw [h]; exact hG.1)
      rw [h] at this
      exact this
  obtain ⟨φ⟩ := SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom hfin
  refine ⟨fun i => φ i, fun i hi => ?_⟩
  have hadj : G.Adj (g i) i := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hi, Or.inr rfl⟩
  have := φ.map_rel hadj
  rw [SimpleGraph.top_adj] at this
  exact this

theorem rk {I : Type} (U : UltrafilterData I) (g : I → I)
    (hg : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) : U.U (fun i => g i = i) := by
  obtain ⟨c, hc⟩ := katetov g
  rcases U.ultra (fun i => g i = i) with h | h
  · exact h
  · exfalso
    have hk : ∃ k : Fin 3, U.U (fun i => c i = k) := by
      by_contra hn
      push_neg at hn
      have h0 := (U.ultra (fun i => c i = 0)).resolve_left (hn 0)
      have h1 := (U.ultra (fun i => c i = 1)).resolve_left (hn 1)
      have h2 := (U.ultra (fun i => c i = 2)).resolve_left (hn 2)
      apply U.empty
      apply U.upward _ (U.inter h0 (U.inter h1 h2))
      intro i hi
      obtain ⟨a, b, d⟩ := hi
      have : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
      exact this (c i) a b d
    obtain ⟨k, hk⟩ := hk
    have hk' := hg (fun i => c i = k) hk
    apply U.empty
    apply U.upward _ (U.inter h (U.inter hk hk'))
    intro i hi
    obtain ⟨a, b, d⟩ := hi
    exact hc i a (d.trans b.symm)

theorem rig {I V : Type} (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hP : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hF : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  have hgen : kI (ultGen U) = ultGen U := by
    obtain ⟨h, hh⟩ := Quotient.exists_rep (kI (ultGen U))
    have hpush : ∀ P : I → Prop, U.U P → U.U (fun i => P (h i)) := by
      intro P hUP
      have h1 : ultPred U P (ultGen U) := ⟨id, rfl, hUP⟩
      have h2 := hP P _ h1
      rw [← hh] at h2
      obtain ⟨g', hg', hUg⟩ := h2
      have heq : U.U (fun i => g' i = h i) := Quotient.exact hg'
      apply U.upward _ (U.inter heq hUg)
      intro i hi
      rw [← hi.1]
      exact hi.2
    have hfix := rk U h hpush
    rw [← hh]
    exact Quotient.sound hfix
  refine ⟨hgen, fun y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  have e1 : ultFunc U f (ultGen U) = Quotient.mk (ultSetoid I V U) f := rfl
  rw [← e1, hF, hgen]

end W20k

theorem OMA.solution : type_of% @OMA.S_mo_323325.main :=
  ⟨fun g => W20k.katetov g, fun U g hg => W20k.rk U g hg,
    fun U k kI hP hF => W20k.rig U k kI hP hF,
    fun U e hP hF => (W20k.rig U e e hP hF).2⟩
