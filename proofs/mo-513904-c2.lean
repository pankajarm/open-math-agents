import OMAStatements.S_mo_513904_c2
open OMA.S_mo_513904_c2 Filter Topology Finset

private lemma majorant (r s : ℕ) :
    12 * (r:ℝ) + 96 * tail s + 12 * ((s:ℝ) - r) ≤ (5:ℝ)^s - 1 + 8 * (s%2:ℕ) := by
  by_cases h : 4 ≤ s
  · have hb : 12 * (s:ℝ) + 97 ≤ (5:ℝ)^s := by
      induction s, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ, Nat.cast_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [tail, if_pos (by omega)]
    linarith [Nat.cast_nonneg (α := ℝ) (s%2)]
  · have he : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases he with rfl|rfl|rfl|rfl <;> norm_num [tail] <;> linarith

private lemma finiteBound (S : Finset Model) (r s : Model → ℕ)
    (hs : S.Nonempty) (hr : ∀ E ∈ S, r E ≤ s E) :
    0 ≤ avg S (fun E => (s E : ℝ) - r E) ∧
    12 * avg S (fun E => r E) + 96 * avg S (fun E => tail (s E)) +
        12 * avg S (fun E => (s E : ℝ) - r E) ≤
      avg S (fun E => 5 ^ s E) - 1 + 8 * avg S (fun E => (s E % 2 : ℕ)) := by
  have hpos : (0:ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun E he => sub_nonneg.mpr (Nat.cast_le.mpr (hr E he))) hpos.le
  have h := sum_le_sum (s := S) (fun E _ => majorant (r E) (s E))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, sum_const, nsmul_eq_mul,mul_one] at h
  unfold avg
  field_simp
  simp only [sum_sub_distrib]
  linarith

private lemma hasModel {N : ℕ} (hN : 4 ≤ N) : sample N (1,0) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp hd
    have h : (p:ℤ) ∣ 1 := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hd
    have h' : p ∣ 1 := by exact_mod_cast h
    exact (hp.ne_one (Nat.dvd_one.mp h')).elim
  · norm_num
    exact_mod_cast hN

theorem OMA.solution : type_of% @OMA.S_mo_513904_c2.main := by
  refine ⟨finiteBound,?_,⟨3/8,1/2,1/8, by norm_num⟩⟩
  intro T r s hT hr hs w b g hw hb hg ε hε
  have he : 0 < ε/16 := by linarith
  have sm := hs.eventually_lt_const (show (6:ℝ) < 6 + ε by linarith)
  filter_upwards [eventually_ge_atTop 4, sm, hw _ he, hb _ he, hg _ he] with N hN hM hW hB hG
  have ne : (T N).Nonempty := ⟨(1,0),(hT N _).mpr (hasModel hN)⟩
  obtain ⟨hgap,ht⟩ := finiteBound (T N) r s ne (hr N)
  rcases le_total g 0 with hg0|hg0
  · rw [max_eq_right hg0]
    linarith
  · rw [max_eq_left hg0]
    linarith
