import OMAStatements.S_arxiv_2610_03633_c2
import Mathlib

namespace WH04E

open OMA.S_arxiv_2610_03633_c2

variable {X : Type} [MetricSpace X] {q : ℕ} (Z : Fin q → X)

/-- Candidate pairs `(j, i)`: the ball around `Z j` of radius `dist (Z i) (Z j)` is large. -/
noncomputable def cands : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun p => (q + 1) / 2 ≤ ballCount Z p.1 (dist (Z p.2) (Z p.1)))

lemma reduce (j : Fin q) (ρ' : ℝ) (h : (q + 1) / 2 ≤ ballCount Z j ρ') (hq : 0 < q) :
    ∃ i, (j, i) ∈ cands Z ∧ dist (Z i) (Z j) ≤ ρ' := by
  set T := Finset.univ.filter (fun i => dist (Z i) (Z j) ≤ ρ') with hT
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos]
    have : 1 ≤ (q + 1) / 2 := by omega
    have hTc : T.card = ballCount Z j ρ' := rfl
    omega
  obtain ⟨i, hiT, himax⟩ := T.exists_max_image (fun i => dist (Z i) (Z j)) hTne
  refine ⟨i, ?_, (Finset.mem_filter.mp hiT).2⟩
  simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and]
  refine le_trans h ?_
  unfold ballCount
  apply Finset.card_le_card
  intro i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
  exact himax i' (by simp [hT, hi'])

lemma exists_sel (hq : 0 < q) : ∃ k ρ, IsSelection Z k ρ := by
  have hne : (cands Z).Nonempty := by
    let j : Fin q := ⟨0, hq⟩
    have hall : (q + 1) / 2 ≤ ballCount Z j
        ((Finset.univ : Finset (Fin q)).sup' ⟨j, Finset.mem_univ _⟩ (fun i => dist (Z i) (Z j))) := by
      unfold ballCount
      rw [Finset.filter_true_of_mem (fun i _ => Finset.le_sup' (fun i => dist (Z i) (Z j))
        (Finset.mem_univ i))]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, -⟩ := reduce Z j _ hall hq
    exact ⟨_, hi⟩
  obtain ⟨p, hp, hmin⟩ := (cands Z).exists_min_image (fun p => dist (Z p.2) (Z p.1)) hne
  refine ⟨p.1, dist (Z p.2) (Z p.1), ?_, ?_⟩
  · exact (Finset.mem_filter.mp hp).2
  · intro j ρ' h
    obtain ⟨i, hi, hle⟩ := reduce Z j ρ' h hq
    exact le_trans (hmin (j, i) hi) hle

lemma guarantee (z : X) (r : ℝ) (k : Fin q) (ρ : ℝ)
    (hG : q < 2 * (Finset.univ.filter (fun i => dist (Z i) z ≤ r)).card)
    (hS : IsSelection Z k ρ) : dist (Z k) z ≤ 3 * r := by
  set G := Finset.univ.filter (fun i => dist (Z i) z ≤ r) with hGdef
  have hGne : G.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨j, hj⟩ := hGne
  have hjz : dist (Z j) z ≤ r := (Finset.mem_filter.mp hj).2
  -- the ball of radius 2r around a good point holds all good points
  have hcnt : (q + 1) / 2 ≤ ballCount Z j (2 * r) := by
    have : G.card ≤ ballCount Z j (2 * r) := by
      unfold ballCount
      apply Finset.card_le_card
      intro i hi
      simp only [hGdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      calc dist (Z i) (Z j) ≤ dist (Z i) z + dist z (Z j) := dist_triangle _ _ _
        _ ≤ r + r := by rw [dist_comm z]; linarith
        _ = 2 * r := by ring
    omega
  have hρ : ρ ≤ 2 * r := hS.2 j (2 * r) hcnt
  set B := Finset.univ.filter (fun i => dist (Z i) (Z k) ≤ ρ) with hBdef
  have hB : (q + 1) / 2 ≤ B.card := hS.1
  have hcard : (Finset.univ : Finset (Fin q)).card < B.card + G.card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ B) (Finset.subset_univ G) hcard
  rw [Finset.mem_inter] at hi
  obtain ⟨hiB, hiG⟩ := hi
  have h1 : dist (Z i) (Z k) ≤ ρ := (Finset.mem_filter.mp hiB).2
  have h2 : dist (Z i) z ≤ r := (Finset.mem_filter.mp hiG).2
  calc dist (Z k) z ≤ dist (Z k) (Z i) + dist (Z i) z := dist_triangle _ _ _
    _ ≤ ρ + r := by rw [dist_comm]; linarith
    _ ≤ 3 * r := by linarith

end WH04E

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633_c2.main := by
  intro X _ q Z
  exact ⟨fun hq => WH04E.exists_sel Z hq, fun z r k ρ hG hS => WH04E.guarantee Z z r k ρ hG hS⟩
