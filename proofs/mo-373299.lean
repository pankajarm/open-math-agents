import OMAStatements.S_mo_373299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  refine ⟨?_, ?_⟩
  · intro m1 m2 m3 h1 h2 h3 h12 h13 h23
    ext v
    simp only [OMA.S_mo_373299.step, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true]
    by_contra H
    push Not at H
    obtain ⟨⟨⟨hv0, hv1⟩, hv2, hv3⟩, ⟨hw0, hw1⟩, hw2, hw3⟩ := H
    set a := m1 0 with ha
    set b := m2 0 with hb
    set c := m2 a with hc
    set w := m3 v with hw
    set u := m2 v with hu
    have e1 : ∀ x, m1 (m1 x) = x := fun x => (h1 x).1
    have e2 : ∀ x, m2 (m2 x) = x := fun x => (h2 x).1
    have i2 : ∀ x y, m2 x = m2 y → x = y := fun x y h => by rw [← e2 x, h, e2]
    have ma : m1 a = 0 := e1 0
    have mb : m2 b = 0 := e2 0
    have mc : m2 c = a := e2 a
    have a0 : a ≠ 0 := (h1 0).2
    have b0 : b ≠ 0 := (h2 0).2
    have ba : b ≠ a := fun h => h12 0 h.symm
    have c0 : c ≠ 0 := fun h => by
      apply ba; rw [hb, ← h, hc, e2]
    have ca : c ≠ a := (h2 a).2
    have cb : c ≠ b := fun h => a0 (i2 _ _ h)
    have notS : ∀ x, x ≠ 0 → m1 x ≠ 0 → m2 x ≠ 0 → m1 (m2 x) ≠ 0 →
        x ≠ 0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      intro x p0 p1 p2 p3
      refine ⟨p0, fun h => p1 (h ▸ ma), fun h => p2 (h ▸ mb), fun h => p3 (by rw [h, mc, ma])⟩
    obtain ⟨-, va, vb, vc⟩ := notS v hv0 hv1 hv2 hv3
    obtain ⟨-, wa, wb, wc⟩ := notS w hw0 hw1 hw2 hw3
    obtain ⟨u0, ua, ub, uc⟩ := notS u hv2 hv3 (by rw [hu, e2]; exact hv0) (by rw [hu, e2]; exact hv1)
    have wv : w ≠ v := (h3 v).2
    have uv : u ≠ v := (h2 v).2
    have uw : u ≠ w := h23 v
    have hcard : ({u, w, v, c, b, a, 0} : Finset (Fin 6)).card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · rfl
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      all_goals
        (repeat' apply And.intro) <;>
          first | assumption | (intro h; exact absurd h.symm ‹_›)
    have := Finset.card_le_univ ({u, w, v, c, b, a, 0} : Finset (Fin 6))
    simp only [hcard, Fintype.card_fin] at this
    omega
  · refine ⟨![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1], ?_⟩
    unfold OMA.S_mo_373299.IsPM
    decide
