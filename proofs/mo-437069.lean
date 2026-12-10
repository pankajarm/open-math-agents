import OMAStatements.S_mo_437069
import Mathlib

namespace OMA.W294_437069

theorem pred_exists {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (v w : V) (k : ℕ)
    (h : G.dist v w = k + 1) : ∃ u, G.Adj w u ∧ G.dist v u = k := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w v
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | cons ha q =>
    rename_i u
    refine ⟨u, ha, le_antisymm ?_ ?_⟩
    · rw [SimpleGraph.dist_comm]
      have hq : q.length = k := by simp at hp; omega
      rw [← hq]; exact SimpleGraph.dist_le q
    · have t := hc.dist_triangle (u := v) (v := u) (w := w)
      have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm
      omega

theorem sph_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (v : V) (c : ℕ)
    (hc : ∀ u, G.dist v u = i →
      ((G.neighborFinset u).filter (fun w => G.dist v w = i + 1)).card ≤ c)
    (hconn : G.Connected) :
    (Finset.univ.filter (fun w => G.dist v w = i + 1)).card ≤
      c * (Finset.univ.filter (fun w => G.dist v w = i)).card := by
  classical
  have hsub : Finset.univ.filter (fun w => G.dist v w = i + 1) ⊆
      (Finset.univ.filter (fun w => G.dist v w = i)).biUnion
        (fun u => (G.neighborFinset u).filter (fun w => G.dist v w = i + 1)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨u, hu, hd⟩ := pred_exists G hconn v w i hw
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact ⟨u, hd, hu.symm, hw⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Finset.univ.filter (fun w => G.dist v w = i), c := by
        apply Finset.sum_le_sum
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hc u hu
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem sph_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (d : ℕ) (hd : G.IsRegularOfDegree d) (v : V) :
    ∀ j : ℕ, (Finset.univ.filter (fun w => G.dist v w = j + 1)).card ≤ d * (d - 1) ^ j := by
  classical
  have h0 : (Finset.univ.filter (fun w => G.dist v w = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp ha).resolve_right
      (fun h => h (hconn.preconnected v a))
    have hb' := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hb).resolve_right
      (fun h => h (hconn.preconnected v b))
    rw [← ha', ← hb']
  intro j
  induction j with
  | zero =>
    have := sph_succ_le G 0 v d (fun u _ => by
      calc _ ≤ (G.neighborFinset u).card := Finset.card_filter_le _ _
        _ = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq]) hconn
    simp only [pow_zero, mul_one]
    calc _ ≤ _ := this
      _ ≤ d * 1 := Nat.mul_le_mul_left _ h0
      _ = d := mul_one d
  | succ j ih =>
    have := sph_succ_le G (j + 1) v (d - 1) (fun u hu => by
      obtain ⟨p, hp, hpd⟩ := pred_exists G hconn v u j hu
      have hsub : (G.neighborFinset u).filter (fun w => G.dist v w = j + 1 + 1) ⊆
          (G.neighborFinset u).erase p := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        refine Finset.mem_erase.mpr ⟨?_, hw.1⟩
        rintro rfl
        omega
      calc _ ≤ _ := Finset.card_le_card hsub
        _ = (G.neighborFinset u).card - 1 :=
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hp)
        _ = d - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq]) hconn
    calc _ ≤ _ := this
      _ ≤ (d - 1) * (d * (d - 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (j + 1) := by ring

theorem geom_bound (l : ℕ) (hl : 2 ≤ l) :
    ∀ r : ℕ, 1 + (l + 1) * ∑ i ∈ Finset.range r, l ^ i ≤ 3 * l ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ l ^ r := Nat.zero_le _
    nlinarith

end OMA.W294_437069

open OMA.W294_437069 in
theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hconn d hd v r
  classical
  have part1 : (OMA.S_mo_437069.reachedVertices G v r).card ≤
      1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
    have hsub : OMA.S_mo_437069.reachedVertices G v r ⊆ (Finset.range (r + 1)).biUnion
        (fun i => Finset.univ.filter (fun w => G.dist v w = i)) := by
      intro w hw
      unfold OMA.S_mo_437069.reachedVertices at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨_, Nat.lt_succ_of_le hw, rfl⟩
    have h0 : (Finset.univ.filter (fun w => G.dist v w = 0)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha' := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp ha).resolve_right
        (fun h => h (hconn.preconnected v a))
      have hb' := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hb).resolve_right
        (fun h => h (hconn.preconnected v b))
      rw [← ha', ← hb']
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range r, (Finset.univ.filter (fun w => G.dist v w = i + 1)).card
            + (Finset.univ.filter (fun w => G.dist v w = 0)).card := Finset.sum_range_succ' _ _
      _ ≤ ∑ i ∈ Finset.range r, d * (d - 1) ^ i + 1 := by
          gcongr with i hi
          exact sph_bound G hconn d hd v i
      _ = _ := by rw [Finset.mul_sum, add_comm]
  refine ⟨part1, ?_⟩
  intro l M p hl hdl hlr hcard
  subst hdl
  have hK : (OMA.S_mo_437069.reachedVertices G v r).card ≤ 3 * M := by
    have := geom_bound l hl r
    simp only [Nat.add_sub_cancel] at part1
    omega
  rw [hcard]
  push_cast
  rcases Nat.eq_zero_or_pos (M * p) with hMp | hMp
  · have : (M : ℝ) * p = 0 := by exact_mod_cast hMp
    have h2 : (M : ℝ) ^ 2 * p = 0 := by
      have e : (M : ℝ) ^ 2 * p = M * (M * p) := by ring
      rw [e, this, mul_zero]
    rw [h2, this]; simp
  · have hpos : (0 : ℝ) < M * p := by exact_mod_cast hMp
    have hMpos : (0 : ℝ) < M := by
      have : 0 < M := Nat.pos_of_mul_pos_right hMp
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < M ^ 2 * p := by nlinarith
    rw [div_le_div_iff₀ hpos2 hpos]
    have hK' : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤ 3 * M := by exact_mod_cast hK
    nlinarith

