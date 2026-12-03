import OMAStatements.S_arxiv_2506_23498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hb hs ε hε
  have hlim := hs.hasSum.tendsto_sum_nat
  have hev : ∀ᶠ N in Filter.atTop, ∑' j, b j - ε / 4 < ∑ j ∈ Finset.range N, b j :=
    hlim.eventually (lt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hN' : ∑' j, b j - ε / 4 < ∑ j ∈ Finset.range N, b j := hN N le_rfl
  refine (Set.finite_Iio (Nat.ceil (2 * (N : ℝ) / ε) + 1)).subset ?_
  intro m ⟨hm_pos, hm_le⟩
  change m < Nat.ceil (2 * (N : ℝ) / ε) + 1
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hSfin : ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).Finite := by
    have h0 := hs.tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity))
    rcases Filter.eventually_atTop.mp h0 with ⟨M, hM⟩
    refine (Set.finite_Iio M).subset fun j hj => ?_
    by_contra hlt
    exact not_lt_of_gt (hM j (not_lt.mp hlt)) hj
  let F : Finset ℕ := hSfin.toFinset
  have hcard_eq : ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ hSfin
  have hsplit : F.card = (F ∩ Finset.range N).card + (F \ Finset.range N).card :=
    (Finset.card_inter_add_card_sdiff F (Finset.range N)).symm
  have hle1 : (F ∩ Finset.range N).card ≤ N := by
    calc (F ∩ Finset.range N).card ≤ (Finset.range N).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = N := Finset.card_range N
  have hsum_low : ((F \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ))) ≤
      ∑ j ∈ F \ Finset.range N, b j := by
    calc ((F \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ)))
        = ∑ _j ∈ F \ Finset.range N, (1 / (2 * (m : ℝ))) := by simp
      _ ≤ ∑ j ∈ F \ Finset.range N, b j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjF : j ∈ F := (Finset.mem_sdiff.mp hj).1
          exact le_of_lt (hSfin.mem_toFinset.mp hjF)
  have hsum_up : ∑ j ∈ Finset.range N, b j + ∑ j ∈ F \ Finset.range N, b j ≤ ∑' j, b j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    exact hs.sum_le_tsum _ (fun j _ => (hb j).le)
  have hcard2 : ((F \ Finset.range N).card : ℝ) < (m : ℝ) * ε / 2 := by
    have h1 : ((F \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ))) < ε / 4 := by linarith
    have h2 : ((F \ Finset.range N).card : ℝ) < (ε / 4) * (2 * (m : ℝ)) := by
      rwa [mul_one_div, div_lt_iff₀ (by positivity)] at h1
    linarith
  have hcard_r : (F.card : ℝ) < (N : ℝ) + (m : ℝ) * ε / 2 := by
    rw [hsplit, Nat.cast_add]
    have hle1r : ((F ∩ Finset.range N).card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle1
    linarith
  rw [hcard_eq] at hm_le
  have hm_lt : (m : ℝ) < 2 * (N : ℝ) / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have hm_le_ceil : m ≤ Nat.ceil (2 * (N : ℝ) / ε) := by
    exact_mod_cast le_trans hm_lt.le (Nat.le_ceil _)
  omega
