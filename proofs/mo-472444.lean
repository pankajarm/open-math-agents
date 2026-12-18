import OMAStatements.S_mo_472444
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open OMA.S_mo_472444

private lemma unitDist_cliqueFree_four : unitDistGraph.CliqueFree 4 := by
  intro s hs
  obtain ⟨hclique, hcard⟩ := hs
  have h1 : ∃ p0 ∈ s, True := by
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨p0, hp0, trivial⟩
  obtain ⟨p0, hp0, _⟩ := h1
  have h2 : ∃ p1 ∈ s.erase p0, True := by
    have : 0 < (s.erase p0).card := by rw [Finset.card_erase_of_mem hp0]; omega
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp this
    exact ⟨p1, hp1, trivial⟩
  obtain ⟨p1, hp1e, _⟩ := h2
  have h3 : ∃ p2 ∈ (s.erase p0).erase p1, True := by
    have : 0 < ((s.erase p0).erase p1).card := by
      rw [Finset.card_erase_of_mem hp1e, Finset.card_erase_of_mem hp0]; omega
    obtain ⟨p2, hp2⟩ := Finset.card_pos.mp this
    exact ⟨p2, hp2, trivial⟩
  obtain ⟨p2, hp2e, _⟩ := h3
  have h4 : ∃ p3 ∈ ((s.erase p0).erase p1).erase p2, True := by
    have : 0 < (((s.erase p0).erase p1).erase p2).card := by
      rw [Finset.card_erase_of_mem hp2e, Finset.card_erase_of_mem hp1e,
          Finset.card_erase_of_mem hp0]; omega
    obtain ⟨p3, hp3⟩ := Finset.card_pos.mp this
    exact ⟨p3, hp3, trivial⟩
  obtain ⟨p3, hp3e, _⟩ := h4
  have hp1 : p1 ∈ s := Finset.mem_of_mem_erase hp1e
  have hp2 : p2 ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2e)
  have hp3 : p3 ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3e))
  have h01 : p0 ≠ p1 := (Finset.ne_of_mem_erase hp1e).symm
  have h02 : p0 ≠ p2 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp2e)).symm
  have h03 : p0 ≠ p3 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3e))).symm
  have h12 : p1 ≠ p2 := (Finset.ne_of_mem_erase hp2e).symm
  have h13 : p1 ≠ p3 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp3e)).symm
  have h23 : p2 ≠ p3 := (Finset.ne_of_mem_erase hp3e).symm
  have d01 : (p1.1 - p0.1) ^ 2 + (p1.2 - p0.2) ^ 2 = 1 := hclique hp1 hp0 h01.symm
  have d02 : (p2.1 - p0.1) ^ 2 + (p2.2 - p0.2) ^ 2 = 1 := hclique hp2 hp0 h02.symm
  have d03 : (p3.1 - p0.1) ^ 2 + (p3.2 - p0.2) ^ 2 = 1 := hclique hp3 hp0 h03.symm
  have d12 : (p1.1 - p2.1) ^ 2 + (p1.2 - p2.2) ^ 2 = 1 := hclique hp1 hp2 h12
  have d13 : (p1.1 - p3.1) ^ 2 + (p1.2 - p3.2) ^ 2 = 1 := hclique hp1 hp3 h13
  have d23 : (p2.1 - p3.1) ^ 2 + (p2.2 - p3.2) ^ 2 = 1 := hclique hp2 hp3 h23
  set a1 := p1.1 - p0.1; set a2 := p1.2 - p0.2
  set b1 := p2.1 - p0.1; set b2 := p2.2 - p0.2
  set c1 := p3.1 - p0.1; set c2 := p3.2 - p0.2
  have hab : a1 * b1 + a2 * b2 = 1 / 2 := by
    have : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = 1 := by
      have h1' : a1 - b1 = p1.1 - p2.1 := by ring
      have h2' : a2 - b2 = p1.2 - p2.2 := by ring
      rw [h1', h2']; exact d12
    linarith
  have hac : a1 * c1 + a2 * c2 = 1 / 2 := by
    have : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = 1 := by
      have h1' : a1 - c1 = p1.1 - p3.1 := by ring
      have h2' : a2 - c2 = p1.2 - p3.2 := by ring
      rw [h1', h2']; exact d13
    linarith
  have hbc : b1 * c1 + b2 * c2 = 1 / 2 := by
    have : (b1 - c1) ^ 2 + (b2 - c2) ^ 2 = 1 := by
      have h1' : b1 - c1 = p2.1 - p3.1 := by ring
      have h2' : b2 - c2 = p2.2 - p3.2 := by ring
      rw [h1', h2']; exact d23
    linarith
  set u1 := b1 - a1 / 2; set u2 := b2 - a2 / 2
  set v1 := c1 - a1 / 2; set v2 := c2 - a2 / 2
  have hua : a1 * u1 + a2 * u2 = 0 := by
    have : a1 * u1 + a2 * u2 = (a1 * b1 + a2 * b2) - (a1 ^ 2 + a2 ^ 2) / 2 := by ring
    linarith
  have hva : a1 * v1 + a2 * v2 = 0 := by
    have : a1 * v1 + a2 * v2 = (a1 * c1 + a2 * c2) - (a1 ^ 2 + a2 ^ 2) / 2 := by ring
    linarith
  have hdet : u1 * v2 - u2 * v1 = 0 := by
    have h1' : a1 * (u1 * v2 - u2 * v1) = 0 := by
      calc a1 * (u1 * v2 - u2 * v1) = (a1 * u1 + a2 * u2) * v2 - (a1 * v1 + a2 * v2) * u2 := by ring
        _ = 0 := by rw [hua, hva]; ring
    have h2' : a2 * (u1 * v2 - u2 * v1) = 0 := by
      calc a2 * (u1 * v2 - u2 * v1) = (a1 * v1 + a2 * v2) * u1 - (a1 * u1 + a2 * u2) * v1 := by ring
        _ = 0 := by rw [hua, hva]; ring
    have hsq : (a1 ^ 2 + a2 ^ 2) * (u1 * v2 - u2 * v1) ^ 2 = 0 := by
      calc (a1 ^ 2 + a2 ^ 2) * (u1 * v2 - u2 * v1) ^ 2
          = (a1 * (u1 * v2 - u2 * v1)) ^ 2 + (a2 * (u1 * v2 - u2 * v1)) ^ 2 := by ring
        _ = 0 := by rw [h1', h2']; ring
    rw [d01, one_mul] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hu2 : u1 ^ 2 + u2 ^ 2 = 3 / 4 := by
    have : u1 ^ 2 + u2 ^ 2 = (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) + (a1 ^ 2 + a2 ^ 2) / 4 := by ring
    linarith
  have hv2 : v1 ^ 2 + v2 ^ 2 = 3 / 4 := by
    have : v1 ^ 2 + v2 ^ 2 = (c1 ^ 2 + c2 ^ 2) - (a1 * c1 + a2 * c2) + (a1 ^ 2 + a2 ^ 2) / 4 := by ring
    linarith
  have huv : u1 * v1 + u2 * v2 = 1 / 4 := by
    have : u1 * v1 + u2 * v2 = (b1 * c1 + b2 * c2) - (a1 * b1 + a2 * b2) / 2 -
        (a1 * c1 + a2 * c2) / 2 + (a1 ^ 2 + a2 ^ 2) / 4 := by ring
    linarith
  have hlag : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) = (u1 * v1 + u2 * v2) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by
    ring
  rw [hu2, hv2, huv, hdet] at hlag
  norm_num at hlag

private noncomputable def moserPts : Fin 7 → ℝ × ℝ := fun i =>
  let s := Real.sqrt 11
  let t := Real.sqrt 3
  match i with
  | 0 => (0, 0)
  | 1 => (-1 / 4 - s / (4 * t), s / 4 - 1 / (4 * t))
  | 2 => (-1 / 4 + s / (4 * t), s / 4 + 1 / (4 * t))
  | 3 => (-1 / 2, s / 2)
  | 4 => (1 / 4 + s / (4 * t), s / 4 - 1 / (4 * t))
  | 5 => (1 / 4 - s / (4 * t), s / 4 + 1 / (4 * t))
  | 6 => (1 / 2, s / 2)

private lemma moser_not_3col : ¬ Nonempty ((unitDistGraph.comap moserPts).Coloring (Fin 3)) := by
  rintro ⟨c⟩
  have hs2 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have ht2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : Real.sqrt 3 ≠ 0 := by positivity
  have h01 : (unitDistGraph.comap moserPts).Adj 0 1 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h02 : (unitDistGraph.comap moserPts).Adj 0 2 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h12 : (unitDistGraph.comap moserPts).Adj 1 2 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h13 : (unitDistGraph.comap moserPts).Adj 1 3 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h23 : (unitDistGraph.comap moserPts).Adj 2 3 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h04 : (unitDistGraph.comap moserPts).Adj 0 4 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h05 : (unitDistGraph.comap moserPts).Adj 0 5 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h45 : (unitDistGraph.comap moserPts).Adj 4 5 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h46 : (unitDistGraph.comap moserPts).Adj 4 6 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h56 : (unitDistGraph.comap moserPts).Adj 5 6 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    field_simp
    nlinarith [hs2, ht2]
  have h36 : (unitDistGraph.comap moserPts).Adj 3 6 := by
    simp only [SimpleGraph.comap_adj, unitDistGraph, moserPts]
    norm_num
  have c01 : c 0 ≠ c 1 := c.valid h01
  have c02 : c 0 ≠ c 2 := c.valid h02
  have c12 : c 1 ≠ c 2 := c.valid h12
  have c13 : c 1 ≠ c 3 := c.valid h13
  have c23 : c 2 ≠ c 3 := c.valid h23
  have c04 : c 0 ≠ c 4 := c.valid h04
  have c05 : c 0 ≠ c 5 := c.valid h05
  have c45 : c 4 ≠ c 5 := c.valid h45
  have c46 : c 4 ≠ c 6 := c.valid h46
  have c56 : c 5 ≠ c 6 := c.valid h56
  have c36 : c 3 ≠ c 6 := c.valid h36
  have hc0 : (c 0).val < 3 := (c 0).isLt
  have hc1 : (c 1).val < 3 := (c 1).isLt
  have hc2 : (c 2).val < 3 := (c 2).isLt
  have hc3 : (c 3).val < 3 := (c 3).isLt
  have hc4 : (c 4).val < 3 := (c 4).isLt
  have hc5 : (c 5).val < 3 := (c 5).isLt
  have hc6 : (c 6).val < 3 := (c 6).isLt
  simp only [ne_eq, Fin.ext_iff] at c01 c02 c12 c13 c23 c04 c05 c45 c46 c56 c36
  omega

private noncomputable def brickColoring : unitDistGraph.Coloring (Fin 7) :=
  SimpleGraph.Coloring.mk
    (fun p =>
      let r : ℤ := ⌊2 * p.2⌋
      let c : ℤ := ⌊(5 / 4 : ℝ) * p.1 + (r : ℝ) / 3⌋
      ⟨((c + 2 * r) % 7).toNat, by
        have h1 : 0 ≤ (c + 2 * r) % 7 := Int.emod_nonneg _ (by norm_num)
        have h2 : (c + 2 * r) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
        omega⟩)
    (by
      intro p q hadj hcol
      change (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 at hadj
      let rp : ℤ := ⌊2 * p.2⌋
      let rq : ℤ := ⌊2 * q.2⌋
      let cp : ℤ := ⌊(5 / 4 : ℝ) * p.1 + (rp : ℝ) / 3⌋
      let cq : ℤ := ⌊(5 / 4 : ℝ) * q.1 + (rq : ℝ) / 3⌋
      have hmod : (cp + 2 * rp) % 7 = (cq + 2 * rq) % 7 := by
        have hval : ((cp + 2 * rp) % 7).toNat = ((cq + 2 * rq) % 7).toNat := congrArg Fin.val hcol
        have hp1 : 0 ≤ (cp + 2 * rp) % 7 := Int.emod_nonneg _ (by norm_num)
        have hq1 : 0 ≤ (cq + 2 * rq) % 7 := Int.emod_nonneg _ (by norm_num)
        omega
      have hdvd : (7 : ℤ) ∣ (cp - cq) + 2 * (rp - rq) := by
        have : ((cp + 2 * rp) - (cq + 2 * rq)) % 7 = 0 := by omega
        have heq : (cp - cq) + 2 * (rp - rq) = (cp + 2 * rp) - (cq + 2 * rq) := by ring
        rw [heq]
        exact Int.dvd_of_emod_eq_zero this
      have hrp1 : (rp : ℝ) ≤ 2 * p.2 := Int.floor_le _
      have hrp2 : 2 * p.2 < (rp : ℝ) + 1 := Int.lt_floor_add_one _
      have hrq1 : (rq : ℝ) ≤ 2 * q.2 := Int.floor_le _
      have hrq2 : 2 * q.2 < (rq : ℝ) + 1 := Int.lt_floor_add_one _
      have hcp1 : (cp : ℝ) ≤ (5 / 4 : ℝ) * p.1 + (rp : ℝ) / 3 := Int.floor_le _
      have hcp2 : (5 / 4 : ℝ) * p.1 + (rp : ℝ) / 3 < (cp : ℝ) + 1 := Int.lt_floor_add_one _
      have hcq1 : (cq : ℝ) ≤ (5 / 4 : ℝ) * q.1 + (rq : ℝ) / 3 := Int.floor_le _
      have hcq2 : (5 / 4 : ℝ) * q.1 + (rq : ℝ) / 3 < (cq : ℝ) + 1 := Int.lt_floor_add_one _
      set dr : ℤ := rp - rq
      set dc : ℤ := cp - cq
      have hdr_cast : (dr : ℝ) = (rp : ℝ) - (rq : ℝ) := Int.cast_sub rp rq
      have hdc_cast : (dc : ℝ) = (cp : ℝ) - (cq : ℝ) := Int.cast_sub cp cq
      have hdy_lo : ((dr : ℝ) - 1) / 2 < p.2 - q.2 := by linarith
      have hdy_hi : p.2 - q.2 < ((dr : ℝ) + 1) / 2 := by linarith
      have hdx_lo : (4 / 5 : ℝ) * ((dc : ℝ) - (dr : ℝ) / 3 - 1) < p.1 - q.1 := by linarith
      have hdx_hi : p.1 - q.1 < (4 / 5 : ℝ) * ((dc : ℝ) - (dr : ℝ) / 3 + 1) := by linarith
      by_cases hdr_big : 3 ≤ dr ∨ dr ≤ -3
      · rcases hdr_big with h3 | h3
        · have h3' : (3 : ℝ) ≤ (dr : ℝ) := by exact_mod_cast h3
          nlinarith only [hadj, hdy_lo, h3']
        · have h3' : (dr : ℝ) ≤ -3 := by exact_mod_cast h3
          nlinarith only [hadj, hdy_hi, h3']
      · have hdr_range : dr = -2 ∨ dr = -1 ∨ dr = 0 ∨ dr = 1 ∨ dr = 2 := by omega
        obtain ⟨m, hm⟩ := hdvd
        rcases hdr_range with h | h | h | h | h
        · have hdc : dc = 7 * m + 4 := by omega
          have hne : 3 * m + 2 ≠ 0 := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h7 : (3 : ℝ) * (dc : ℝ) - (dr : ℝ) ≤ -7 := by
              have : 3 * dc - dr ≤ -7 := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_hi, h7]
          · have h7 : (7 : ℝ) ≤ 3 * (dc : ℝ) - (dr : ℝ) := by
              have : 7 ≤ 3 * dc - dr := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_lo, h7]
        · have hdc : dc = 7 * m + 2 := by omega
          have hne : 3 * m + 1 ≠ 0 := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h7 : (3 : ℝ) * (dc : ℝ) - (dr : ℝ) ≤ -7 := by
              have : 3 * dc - dr ≤ -7 := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_hi, h7]
          · have h7 : (7 : ℝ) ≤ 3 * (dc : ℝ) - (dr : ℝ) := by
              have : 7 ≤ 3 * dc - dr := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_lo, h7]
        · have hdc : dc = 7 * m := by omega
          have hdr0 : (dr : ℝ) = 0 := by rw [h]; norm_num
          by_cases hm0 : m = 0
          · have hdc0 : (dc : ℝ) = 0 := by rw [hdc, hm0]; norm_num
            nlinarith only [hadj, hdx_lo, hdx_hi, hdy_lo, hdy_hi, hdr0, hdc0]
          · rcases lt_or_gt_of_ne hm0 with hlt | hgt
            · have h7 : (dc : ℝ) ≤ -7 := by
                have : dc ≤ -7 := by omega
                exact_mod_cast this
              nlinarith only [hadj, hdx_hi, hdr0, h7]
            · have h7 : (7 : ℝ) ≤ (dc : ℝ) := by
                have : 7 ≤ dc := by omega
                exact_mod_cast this
              nlinarith only [hadj, hdx_lo, hdr0, h7]
        · have hdc : dc = 7 * m - 2 := by omega
          have hne : 3 * m - 1 ≠ 0 := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h7 : (3 : ℝ) * (dc : ℝ) - (dr : ℝ) ≤ -7 := by
              have : 3 * dc - dr ≤ -7 := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_hi, h7]
          · have h7 : (7 : ℝ) ≤ 3 * (dc : ℝ) - (dr : ℝ) := by
              have : 7 ≤ 3 * dc - dr := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_lo, h7]
        · have hdc : dc = 7 * m - 4 := by omega
          have hne : 3 * m - 2 ≠ 0 := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h7 : (3 : ℝ) * (dc : ℝ) - (dr : ℝ) ≤ -7 := by
              have : 3 * dc - dr ≤ -7 := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_hi, h7]
          · have h7 : (7 : ℝ) ≤ 3 * (dc : ℝ) - (dr : ℝ) := by
              have : 7 ≤ 3 * dc - dr := by omega
              exact_mod_cast this
            nlinarith only [hadj, hdx_lo, h7])

theorem OMA.solution : type_of% @OMA.S_mo_472444.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: K3 embeds, K4 does not
    refine ⟨?_, unitDist_cliqueFree_four⟩
    refine ⟨fun i => match i with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1 / 2, Real.sqrt 3 / 2), ?_⟩
    intro i j hij
    have ht2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [unitDistGraph]; try nlinarith [ht2])
  · -- Part 2: Moser spindle gives non-3-colorable subgraph, hence χ(ℝ²) ≥ 4
    refine ⟨⟨moserPts, moser_not_3col⟩, ?_⟩
    rintro ⟨c⟩
    exact moser_not_3col ⟨c.comp (SimpleGraph.Hom.comap moserPts unitDistGraph)⟩
  · -- Part 3: Hadwiger-Isbell upper bound χ(ℝ²) ≤ 7
    refine ⟨⟨brickColoring⟩, fun n f => ⟨brickColoring.comp (SimpleGraph.Hom.comap f unitDistGraph)⟩⟩
  · -- Part 4: Clique-gluing and critical minimum-degree bottlenecks
    constructor
    · -- (a) Clique-gluing preserves k-colorability
      classical
      intro V G A B k hcov hno_cross hclique ⟨cA⟩ ⟨cB⟩
      let S : Finset (Fin k) := Finset.univ.filter fun a => ∃ u : V, ∃ hu : u ∈ A ∩ B, cB ⟨u, hu.2⟩ = a
      have hinjB : ∀ u v : V, ∀ hu : u ∈ A ∩ B, ∀ hv : v ∈ A ∩ B,
          cB ⟨u, hu.2⟩ = cB ⟨v, hv.2⟩ → u = v := by
        intro u v hu hv heq
        by_contra hne
        exact cB.valid (v := ⟨u, hu.2⟩) (w := ⟨v, hv.2⟩) (hclique u v hu hv hne) heq
      have hinjA : ∀ u v : V, ∀ hu : u ∈ A ∩ B, ∀ hv : v ∈ A ∩ B,
          cA ⟨u, hu.1⟩ = cA ⟨v, hv.1⟩ → u = v := by
        intro u v hu hv heq
        by_contra hne
        exact cA.valid (v := ⟨u, hu.1⟩) (w := ⟨v, hv.1⟩) (hclique u v hu hv hne) heq
      let f : ∀ a : Fin k, a ∈ S → Fin k := fun a ha =>
        have h : ∃ u : V, ∃ hu : u ∈ A ∩ B, cB ⟨u, hu.2⟩ = a := (Finset.mem_filter.mp ha).2
        cA ⟨h.choose, h.choose_spec.1.1⟩
      have hf_inj : ∀ a1 ha1 a2 ha2, f a1 ha1 = f a2 ha2 → a1 = a2 := by
        intro a1 ha1 a2 ha2 heq
        have h1 : ∃ u : V, ∃ hu : u ∈ A ∩ B, cB ⟨u, hu.2⟩ = a1 := (Finset.mem_filter.mp ha1).2
        have h2 : ∃ u : V, ∃ hu : u ∈ A ∩ B, cB ⟨u, hu.2⟩ = a2 := (Finset.mem_filter.mp ha2).2
        have hu : h1.choose = h2.choose :=
          hinjA h1.choose h2.choose h1.choose_spec.1 h2.choose_spec.1 heq
        rw [← h1.choose_spec.2, ← h2.choose_spec.2]
        congr 1
        exact Subtype.ext hu
      let T : Finset (Fin k) := S.attach.image fun x => f x.1 x.2
      have hcard_eq : S.card = T.card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach (s := S)).symm
        · intro x y hxy
          exact Subtype.ext (hf_inj x.1 x.2 y.1 y.2 hxy)
      let eComp : {a : Fin k // a ∈ Finset.univ \ S} ≃ {a : Fin k // a ∈ Finset.univ \ T} :=
        Fintype.equivOfCardEq (by simp [hcard_eq])
      let σ : Fin k → Fin k := fun a =>
        if ha : a ∈ S then f a ha else (eComp ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1
      have hσ_inj : Function.Injective σ := by
        intro a1 a2 h
        by_cases h1 : a1 ∈ S <;> by_cases h2 : a2 ∈ S
        · simp only [σ, dif_pos h1, dif_pos h2] at h
          exact hf_inj a1 h1 a2 h2 h
        · simp only [σ, dif_pos h1, dif_neg h2] at h
          have hT : f a1 h1 ∈ T := Finset.mem_image.mpr ⟨⟨a1, h1⟩, Finset.mem_attach _ _, rfl⟩
          have hnotT := (Finset.mem_sdiff.mp (eComp ⟨a2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a2, h2⟩⟩).2).2
          exact absurd (h ▸ hT) hnotT
        · simp only [σ, dif_neg h1, dif_pos h2] at h
          have hT : f a2 h2 ∈ T := Finset.mem_image.mpr ⟨⟨a2, h2⟩, Finset.mem_attach _ _, rfl⟩
          have hnotT := (Finset.mem_sdiff.mp (eComp ⟨a1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a1, h1⟩⟩).2).2
          exact absurd (h.symm ▸ hT) hnotT
        · simp only [σ, dif_neg h1, dif_neg h2] at h
          have heq := eComp.injective (Subtype.ext h)
          exact congrArg Subtype.val heq
      have hσ_agree : ∀ u : V, ∀ hu : u ∈ A ∩ B, σ (cB ⟨u, hu.2⟩) = cA ⟨u, hu.1⟩ := by
        intro u hu
        have hmem : cB ⟨u, hu.2⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩
        simp only [σ, dif_pos hmem, f]
        have h : ∃ v : V, ∃ hv : v ∈ A ∩ B, cB ⟨v, hv.2⟩ = cB ⟨u, hu.2⟩ := ⟨u, hu, rfl⟩
        have heq : h.choose = u := hinjB h.choose u h.choose_spec.1 hu h.choose_spec.2
        congr 1
        exact Subtype.ext heq
      refine ⟨SimpleGraph.Coloring.mk (fun v =>
        if hv : v ∈ A then cA ⟨v, hv⟩ else σ (cB ⟨v, (hcov v).resolve_left hv⟩)) ?_⟩
      intro u v hadj
      rcases hno_cross u v hadj with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
      · simp only [dif_pos huA, dif_pos hvA]
        exact cA.valid hadj
      · have hcu : (if hu : u ∈ A then cA ⟨u, hu⟩ else σ (cB ⟨u, (hcov u).resolve_left hu⟩)) =
            σ (cB ⟨u, huB⟩) := by
          split_ifs with huA
          · exact (hσ_agree u ⟨huA, huB⟩).symm
          · rfl
        have hcv : (if hv : v ∈ A then cA ⟨v, hv⟩ else σ (cB ⟨v, (hcov v).resolve_left hv⟩)) =
            σ (cB ⟨v, hvB⟩) := by
          split_ifs with hvA
          · exact (hσ_agree v ⟨hvA, hvB⟩).symm
          · rfl
        rw [hcu, hcv]
        intro heq
        exact cB.valid (v := ⟨u, huB⟩) (w := ⟨v, hvB⟩) hadj (hσ_inj heq)
    · -- (b) Critical minimum-degree obstruction
      intro n k G _ v hnot ⟨c⟩
      have hsurj : ∀ a : Fin k, ∃ u ∈ Finset.univ.filter (fun u : Fin n => G.Adj v u),
          ∃ hu : u ≠ v, c ⟨u, hu⟩ = a := by
        intro a
        by_contra hno
        push_neg at hno
        apply hnot
        refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then a else c ⟨u, hu⟩) ?_⟩
        intro u1 u2 hadj
        by_cases h1 : u1 = v
        · subst h1
          have h2 : u2 ≠ u1 := hadj.ne.symm
          simp only [dif_pos rfl, dif_neg h2]
          exact (hno u2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) h2).symm
        · by_cases h2 : u2 = v
          · subst h2
            simp only [dif_neg h1, dif_pos rfl]
            exact hno u1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩) h1
          · simp only [dif_neg h1, dif_neg h2]
            exact c.valid hadj
      let N := Finset.univ.filter (fun u : Fin n => G.Adj v u)
      have hsub : (Finset.univ : Finset (Fin k)) ⊆
          N.attach.image (fun x => c ⟨x.1, ((Finset.mem_filter.mp x.2).2).ne.symm⟩) := by
        intro a _
        obtain ⟨u, huN, hu_ne, hca⟩ := hsurj a
        exact Finset.mem_image.mpr ⟨⟨u, huN⟩, Finset.mem_attach _ _, hca⟩
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ ≤ (N.attach.image (fun x => c ⟨x.1, ((Finset.mem_filter.mp x.2).2).ne.symm⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ N.attach.card := Finset.card_image_le
        _ = N.card := Finset.card_attach
