import OMAStatements.S_mo_461420
import Mathlib

namespace OMA.W215

theorem mt_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : OMA.S_mo_461420.Copies V) :
    OMA.S_mo_461420.metricTable G x y ≤ 2 := by
  unfold OMA.S_mo_461420.metricTable; split_ifs <;> omega

theorem mt_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : OMA.S_mo_461420.Copies V) :
    OMA.S_mo_461420.metricTable G x y = 0 ↔ x = y := by
  unfold OMA.S_mo_461420.metricTable; split_ifs <;> simp_all

theorem mt_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : OMA.S_mo_461420.Copies V)
    (h : OMA.S_mo_461420.metricTable G x y ≤ 1) :
    x = y ∨ (x.1 = y.1 ∧ G.Adj x.2 y.2) := by
  unfold OMA.S_mo_461420.metricTable at h; split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · omega

theorem mt_le_one' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : OMA.S_mo_461420.Copies V)
    (h : x = y ∨ (x.1 = y.1 ∧ G.Adj x.2 y.2)) :
    OMA.S_mo_461420.metricTable G x y ≤ 1 := by
  unfold OMA.S_mo_461420.metricTable; split_ifs <;> simp_all

end OMA.W215

open OMA.W215 in
theorem OMA.solution : type_of% @OMA.S_mo_461420.main := by
  intro V _ _ _ G _ d
  refine ⟨mt_zero G, ?_, ?_, ?_⟩
  · intro x y
    show OMA.S_mo_461420.metricTable G x y = OMA.S_mo_461420.metricTable G y x
    unfold OMA.S_mo_461420.metricTable
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : ¬ y = x := fun h => hxy h.symm
      rw [if_neg hxy, if_neg hyx]
      by_cases h : x.1 = y.1 ∧ G.Adj x.2 y.2
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  · intro x y z
    show OMA.S_mo_461420.metricTable G x z ≤
      OMA.S_mo_461420.metricTable G x y + OMA.S_mo_461420.metricTable G y z
    have h2 := mt_le_two G x z
    by_cases hxy : x = y
    · subst hxy; rw [(mt_zero G x x).2 rfl]; omega
    by_cases hyz : y = z
    · subst hyz; rw [(mt_zero G y y).2 rfl]; omega
    have a1 : OMA.S_mo_461420.metricTable G x y ≠ 0 := fun h => hxy ((mt_zero G x y).1 h)
    have a2 : OMA.S_mo_461420.metricTable G y z ≠ 0 := fun h => hyz ((mt_zero G y z).1 h)
    omega
  · intro k
    constructor
    · intro hdbl
      obtain ⟨centers, hcard, hcov⟩ :=
        hdbl ((0 : Fin (Fintype.card V + 1)), Classical.arbitrary V) 2 (by norm_num)
      obtain ⟨i, -, hi⟩ := Finset.exists_card_fiber_le_of_card_le_mul
        (s := centers) (t := (Finset.univ : Finset (Fin (Fintype.card V + 1))))
        (f := Prod.fst) (n := k) Finset.univ_nonempty (by simpa using hcard)
      refine ⟨(centers.filter (fun x => x.1 = i)).image Prod.snd,
        (Finset.card_image_le).trans hi, ?_⟩
      intro v
      obtain ⟨y, hy, hyd⟩ := hcov (i, v) (by exact_mod_cast (mt_le_two G _ _).trans (by norm_num))
      have hyd' : d y (i, v) ≤ 1 := by
        have : (d y (i, v) : ℝ) ≤ 1 := by linarith
        exact_mod_cast this
      rcases mt_le_one G _ _ hyd' with h | h
      · refine ⟨v, ?_, Or.inl rfl⟩
        rw [Finset.mem_image]
        exact ⟨y, Finset.mem_filter.2 ⟨hy, by rw [h]⟩, by rw [h]⟩
      · refine ⟨y.2, ?_, Or.inr h.2⟩
        rw [Finset.mem_image]
        exact ⟨y, Finset.mem_filter.2 ⟨hy, h.1⟩, rfl⟩
    · rintro ⟨D, hD, hdom⟩ c r hr
      have hk : 1 ≤ k := by
        obtain ⟨y, hy, -⟩ := hdom (Classical.arbitrary V)
        have := Finset.card_pos.2 ⟨y, hy⟩
        omega
      by_cases hr2 : r < 2
      · refine ⟨Finset.univ.image (fun v => (c.1, v)), ?_, ?_⟩
        · refine (Finset.card_image_le).trans ?_
          rw [Finset.card_univ]
          nlinarith
        · intro x hx
          have hx1 : d c x ≤ 1 := by
            have : (d c x : ℝ) < 2 := lt_of_le_of_lt hx hr2
            have : d c x < 2 := by exact_mod_cast this
            omega
          refine ⟨x, ?_, ?_⟩
          · rw [Finset.mem_image]
            refine ⟨x.2, Finset.mem_univ _, ?_⟩
            rcases mt_le_one G _ _ hx1 with h | h
            · rw [h]
            · rw [h.1]
          · have : d x x = 0 := (mt_zero G x x).2 rfl
            rw [this]; simp; linarith
      · refine ⟨Finset.univ ×ˢ D, ?_, ?_⟩
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left _ hD
        · intro x _
          obtain ⟨y, hy, hyx⟩ := hdom x.2
          refine ⟨(x.1, y), Finset.mem_product.2 ⟨Finset.mem_univ _, hy⟩, ?_⟩
          have : d (x.1, y) x ≤ 1 := by
            apply mt_le_one'
            rcases hyx with h | h
            · left; rw [h]
            · right; exact ⟨rfl, h⟩
          have : (d (x.1, y) x : ℝ) ≤ 1 := by exact_mod_cast this
          linarith

