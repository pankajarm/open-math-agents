import OMAStatements.S_mo_360089_c2
import Mathlib

namespace PantsGraph
open OMA.S_mo_360089_c2

private lemma extend {V : Type} [Fintype V] (h : Fintype.card V = 6) (s : Finset (Fin 6)) (f : Fin 6 → V)
    (hf : Set.InjOn f s) : ∃ e : Fin 6 ≃ V, ∀ i ∈ s, e i = f i := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset V)) (s := s) (f := f)
    (by simp [h]) (by simp) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (by simp)), fun i hi => hg i hi⟩

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
private lemma bits1 : ∀ a b c d e f g h i x y z : Bool,
    (a.toNat + b.toNat + c.toNat = 1) → (d.toNat + e.toNat + f.toNat = 1) → (g.toNat + h.toNat + i.toNat = 1) →
    (a.toNat + d.toNat + g.toNat + x.toNat + y.toNat = 3) → (b.toNat + e.toNat + h.toNat + x.toNat + z.toNat = 3) →
    (c.toNat + f.toNat + i.toNat + y.toNat + z.toNat = 3) →
    (x = true ∧ y = true ∧ z = true) ∧ ∃ r s t : Fin 3, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧
      a = decide (r = 0) ∧ b = decide (r = 1) ∧ c = decide (r = 2) ∧
      d = decide (s = 0) ∧ e = decide (s = 1) ∧ f = decide (s = 2) ∧
      g = decide (t = 0) ∧ h = decide (t = 1) ∧ i = decide (t = 2) := by
  decide +kernel

private lemma deg {V : Type} [Fintype V] (S : SimpleGraph V) [DecidableRel S.Adj] (hr : S.IsRegularOfDegree 3)
    (e : Fin 6 ≃ V) (i : Fin 6) :
    (decide (S.Adj (e i) (e 0))).toNat + (decide (S.Adj (e i) (e 1))).toNat + (decide (S.Adj (e i) (e 2))).toNat +
    (decide (S.Adj (e i) (e 3))).toNat + (decide (S.Adj (e i) (e 4))).toNat + (decide (S.Adj (e i) (e 5))).toNat = 3 := by
  classical
  have h := hr (e i)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter,
    ← e.sum_comp, Fin.sum_univ_six] at h
  simpa [Bool.toNat, Bool.cond_decide] using h

private lemma isoK {V : Type} (S : SimpleGraph V) (e : Fin 6 ≃ V)
    (h : ∀ i j : Fin 6, S.Adj (e i) (e j) ↔ (i.val < 3 ∧ 3 ≤ j.val ∨ 3 ≤ i.val ∧ j.val < 3)) : Nonempty (S ≃g K33) := by
  let k : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  refine ⟨(RelIso.symm ⟨k.trans e, ?_⟩)⟩
  intro a b
  have key : ∀ a b : Fin 3 ⊕ Fin 3, ((k a).val < 3 ∧ 3 ≤ (k b).val ∨ 3 ≤ (k a).val ∧ (k b).val < 3) ↔ K33.Adj a b := by
    have kl : ∀ a, (k (.inl a)).val = a.val := fun a => rfl
    have kr : ∀ a, (k (.inr a)).val = 3 + a.val := fun a => rfl
    rintro (a | a) (b | b) <;> simp only [kl, kr] <;> simp <;> omega
  exact (h (k a) (k b)).trans (key a b)

private lemma isoP {V : Type} (S : SimpleGraph V) (e : Fin 6 ≃ V) (p : Fin 3 → Fin 3) (hp : Function.Injective p)
    (h1 : ∀ i j : Fin 3, S.Adj (e (Fin.castAdd 3 i)) (e (Fin.castAdd 3 j)) ↔ i ≠ j)
    (h2 : ∀ i j : Fin 3, S.Adj (e (Fin.natAdd 3 i)) (e (Fin.natAdd 3 j)) ↔ i ≠ j)
    (h3 : ∀ i j : Fin 3, S.Adj (e (Fin.castAdd 3 i)) (e (Fin.natAdd 3 j)) ↔ p i = j) : Nonempty (S ≃g prism) := by
  let F : Fin 3 × Bool → V := fun x => if x.2 then e (Fin.natAdd 3 (p x.1)) else e (Fin.castAdd 3 x.1)
  have hF : Function.Injective F := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hij <;> simp only [F, if_true, Bool.false_eq_true, if_false] at hij
    · simpa [Fin.ext_iff] using hij
    · have := congrArg Fin.val (e.injective hij); simp at this; omega
    · have := congrArg Fin.val (e.injective hij); simp at this; omega
    · have := congrArg Fin.val (e.injective hij); simp at this
      rw [hp (Fin.ext this)]
  have hb : Function.Bijective F := by
    have : Fintype V := Fintype.ofEquiv _ e
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hF, by rw [← Fintype.card_congr e]; simp⟩
  refine ⟨(RelIso.symm ⟨Equiv.ofBijective F hb, ?_⟩)⟩
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp only [Equiv.ofBijective_apply, F, if_true, Bool.false_eq_true, if_false]
  · rw [h1]; simp [SimpleGraph.boxProd_adj]
  · rw [h3]; simp [SimpleGraph.boxProd_adj, hp.eq_iff]
  · rw [S.adj_comm, h3]; simp [SimpleGraph.boxProd_adj, hp.eq_iff, eq_comm]
  · rw [h2]; simp [SimpleGraph.boxProd_adj, hp.eq_iff]

private lemma cls {V : Type} [Fintype V] (S : SimpleGraph V) [DecidableRel S.Adj] (hV : Fintype.card V = 6)
    (hr : S.IsRegularOfDegree 3) : Nonempty (S ≃g K33) ∨ Nonempty (S ≃g prism) := by
  classical
  by_cases ht : ∃ a b c, S.Adj a b ∧ S.Adj b c ∧ S.Adj a c
  · right
    obtain ⟨a, b, c, hab, hbc, hac⟩ := ht
    obtain ⟨e, he⟩ := extend hV {0, 1, 2} ![a, b, c, a, a, a] (by
      intro i hi j hj hij
      simp at hi hj
      have := hab.ne; have := hbc.ne; have := hac.ne
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp_all)
    have e0 : e 0 = a := he 0 (by simp)
    have e1 : e 1 = b := he 1 (by simp)
    have e2 : e 2 = c := he 2 (by simp)
    have h01 : S.Adj (e 0) (e 1) := by rw [e0, e1]; exact hab
    have h12 : S.Adj (e 1) (e 2) := by rw [e1, e2]; exact hbc
    have h02 : S.Adj (e 0) (e 2) := by rw [e0, e2]; exact hac
    have d0 := deg S hr e 0
    have d1 := deg S hr e 1
    have d2 := deg S hr e 2
    have d3 := deg S hr e 3
    have d4 := deg S hr e 4
    have d5 := deg S hr e 5
    simp only [h01, h02, h12, h01.symm, h02.symm, h12.symm, S.irrefl, decide_true, decide_false, Bool.toNat_true,
      Bool.toNat_false] at d0 d1 d2 d3 d4 d5
    have cm : ∀ i j, decide (S.Adj (e i) (e j)) = decide (S.Adj (e j) (e i)) := fun i j => by simp [S.adj_comm]
    rw [cm 3 0, cm 3 1, cm 3 2] at d3
    rw [cm 4 0, cm 4 1, cm 4 2, cm 4 3] at d4
    rw [cm 5 0, cm 5 1, cm 5 2, cm 5 3,
      cm 5 4] at d5
    obtain ⟨⟨hx, hy, hz⟩, r, s, t, hrs, hst, hrt, h⟩ := bits1 _ _ _ _ _ _ _ _ _ _ _ _
      (by omega : (decide (S.Adj (e 0) (e 3))).toNat + (decide (S.Adj (e 0) (e 4))).toNat + (decide (S.Adj (e 0) (e 5))).toNat = 1)
      (by omega : (decide (S.Adj (e 1) (e 3))).toNat + (decide (S.Adj (e 1) (e 4))).toNat + (decide (S.Adj (e 1) (e 5))).toNat = 1)
      (by omega : (decide (S.Adj (e 2) (e 3))).toNat + (decide (S.Adj (e 2) (e 4))).toNat + (decide (S.Adj (e 2) (e 5))).toNat = 1)
      (by omega : _ + _ + _ + (decide (S.Adj (e 3) (e 4))).toNat + (decide (S.Adj (e 3) (e 5))).toNat = 3)
      (by omega : _ + _ + _ + _ + (decide (S.Adj (e 4) (e 5))).toNat = 3) (by omega)
    simp only [decide_eq_true_eq, decide_eq_decide] at hx hy hz h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    refine isoP S e ![r, s, t] ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hrs, hst, hrt, hrs.symm, hst.symm, hrt.symm]
    · intro i j; fin_cases i <;> fin_cases j
      · simp
      · simpa using h01
      · simpa using h02
      · simpa using h01.symm
      · simp
      · simpa using h12
      · simpa using h02.symm
      · simpa using h12.symm
      · simp
    · intro i j; fin_cases i <;> fin_cases j
      · simp
      · simpa using hx
      · simpa using hy
      · simpa using hx.symm
      · simp
      · simpa using hz
      · simpa using hy.symm
      · simpa using hz.symm
      · simp
    · intro i j; fin_cases i <;> fin_cases j
      exacts [a1, a2, a3, a4, a5, a6, a7, a8, a9]
  · left
    have nt : ∀ a b c, S.Adj a b → S.Adj a c → ¬ S.Adj b c := fun a b c h1 h2 h3 => ht ⟨a, b, c, h1, h3, h2⟩
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hv := hr v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three] at hv
    obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := hv
    have hm : ∀ w, S.Adj v w ↔ w = a ∨ w = b ∨ w = c := fun w => by
      rw [← SimpleGraph.mem_neighborFinset, hN]; simp
    have va := ((hm a).2 (by simp)); have vb := ((hm b).2 (by simp)); have vc := ((hm c).2 (by simp))
    obtain ⟨e, he⟩ := extend hV {0, 3, 4, 5} ![v, v, v, a, b, c] (by
      intro i hi j hj hij
      simp at hi hj
      have := va.ne; have := vb.ne; have := vc.ne
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> simp_all)
    have e0 : e 0 = v := he 0 (by simp)
    have e3 : e 3 = a := he 3 (by simp)
    have e4 : e 4 = b := he 4 (by simp)
    have e5 : e 5 = c := he 5 (by simp)
    rw [← e0, ← e3] at va
    rw [← e0, ← e4] at vb
    rw [← e0, ← e5] at vc
    have n34 := nt _ _ _ va vb
    have n35 := nt _ _ _ va vc
    have n45 := nt _ _ _ vb vc
    have d0 := deg S hr e 0
    have d3 := deg S hr e 3
    have d4 := deg S hr e 4
    have d5 := deg S hr e 5
    have d1 := deg S hr e 1
    have d2 := deg S hr e 2
    have n43 : ¬ S.Adj (e 4) (e 3) := fun h => n34 (S.adj_symm h)
    have n53 : ¬ S.Adj (e 5) (e 3) := fun h => n35 (S.adj_symm h)
    have n54 : ¬ S.Adj (e 5) (e 4) := fun h => n45 (S.adj_symm h)
    simp only [va, vb, vc, va.symm, vb.symm, vc.symm, n34, n35, n45, n43, n53, n54, S.irrefl, decide_true, decide_false,
      Bool.toNat_true, Bool.toNat_false] at d0 d1 d2 d3 d4 d5
    have b1 : ∀ x : Bool, x.toNat ≤ 1 := Bool.toNat_le
    have pos : ∀ {p : Prop} [Decidable p], (decide p).toNat = 1 → p := fun {p} _ h => by
      by_contra hp; simp [hp] at h
    have neg : ∀ {p : Prop} [Decidable p], (decide p).toNat = 0 → ¬ p := fun {p} _ h hp => by simp [hp] at h
    have h31 : S.Adj (e 3) (e 1) := pos (by have := b1 (decide (S.Adj (e 3) (e 1))); have := b1 (decide (S.Adj (e 3) (e 2))); omega)
    have h32 : S.Adj (e 3) (e 2) := pos (by have := b1 (decide (S.Adj (e 3) (e 1))); have := b1 (decide (S.Adj (e 3) (e 2))); omega)
    have h41 : S.Adj (e 4) (e 1) := pos (by have := b1 (decide (S.Adj (e 4) (e 1))); have := b1 (decide (S.Adj (e 4) (e 2))); omega)
    have h42 : S.Adj (e 4) (e 2) := pos (by have := b1 (decide (S.Adj (e 4) (e 1))); have := b1 (decide (S.Adj (e 4) (e 2))); omega)
    have h51 : S.Adj (e 5) (e 1) := pos (by have := b1 (decide (S.Adj (e 5) (e 1))); have := b1 (decide (S.Adj (e 5) (e 2))); omega)
    have h52 : S.Adj (e 5) (e 2) := pos (by have := b1 (decide (S.Adj (e 5) (e 1))); have := b1 (decide (S.Adj (e 5) (e 2))); omega)
    have n01 : ¬ S.Adj (e 0) (e 1) := neg (by omega)
    have n02 : ¬ S.Adj (e 0) (e 2) := neg (by omega)
    have n12 : ¬ S.Adj (e 1) (e 2) := nt _ _ _ h31 h32
    have n10 : ¬ S.Adj (e 1) (e 0) := fun h => n01 (S.adj_symm h)
    have n20 : ¬ S.Adj (e 2) (e 0) := fun h => n02 (S.adj_symm h)
    have n21 : ¬ S.Adj (e 2) (e 1) := fun h => n12 (S.adj_symm h)
    refine isoK S e fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [va, vb, vc, va.symm, vb.symm, vc.symm, n34, n35, n45, n43, n53, n54, h31, h32, h41, h42, h51, h52,
        h31.symm, h32.symm, h41.symm, h42.symm, h51.symm, h52.symm, n01, n02, n12, n10, n20, n21]

end PantsGraph

open PantsGraph OMA.S_mo_360089_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360089_c2.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ C _ hG hC ht
    have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨⟨x⟩, _⟩ := Nat.card_pos_iff.1 (show 0 < Nat.card C by omega)
    have h := MulAction.index_stabilizer_of_transitive G x
    rw [hC] at h
    have : 9 ∣ 240 := (h ▸ Subgroup.index_dvd_card (MulAction.stabilizer G x)).trans hG
    omega
  · intro V _ S _ hV hr
    refine ⟨cls S hV hr, ?_⟩
    rintro ⟨⟨f⟩, ⟨g⟩⟩
    let k := g.symm.trans f
    have t : ∀ x y z : Fin 3 ⊕ Fin 3, K33.Adj x y → K33.Adj y z → ¬ K33.Adj x z := by
      rintro (x | x) (y | y) (z | z) <;> simp
    have h : ∀ x y, prism.Adj x y → K33.Adj (k x) (k y) := fun x y h => k.map_rel_iff.2 h
    exact t _ _ _ (h (0, false) (1, false) (by simp)) (h (1, false) (2, false) (by simp))
      (h (0, false) (2, false) (by simp))
