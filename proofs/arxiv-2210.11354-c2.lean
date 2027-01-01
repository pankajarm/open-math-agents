import OMAStatements.S_arxiv_2210_11354_c2
import Mathlib

namespace Z4Syl
open OMA.S_arxiv_2210_11354_c2 Finset

lemma s_pos (k : ℕ) : 1 ≤ s k := by cases k <;> simp [s]

lemma s_prod (N : ℕ) : (s N : ℝ) = ∏ i ∈ range N, (s i : ℝ) + 1 := by
  induction N with
  | zero => norm_num [s]
  | succ k ih =>
    rw [prod_range_succ, s]
    push_cast [Nat.cast_sub (s_pos k)]
    have : ∏ i ∈ range k, (s i : ℝ) = s k - 1 := by linarith
    rw [this]; ring

lemma prod_pos' (a : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, 1 ≤ a i) : 0 < ∏ i ∈ range N, (a i : ℝ) :=
  prod_pos fun i hi => by exact_mod_cast h i (mem_range.1 hi)

lemma s_sum (N : ℕ) : 1 - ∑ i ∈ range N, 1 / (s i : ℝ) = 1 / ∏ i ∈ range N, (s i : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h := s_prod k
    have hp := prod_pos' s k fun i _ => s_pos i
    have hs : (0 : ℝ) < s k := by exact_mod_cast s_pos k
    rw [sum_range_succ, prod_range_succ, ← sub_sub, ih]
    have : ∏ i ∈ range k, (s i : ℝ) = s k - 1 := by linarith
    rw [this] at hp ⊢
    have := hp.ne'
    field_simp
    ring

lemma int_gap (a : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, 1 ≤ a i) :
    ∃ z : ℤ, (z : ℝ) = (∏ i ∈ range N, (a i : ℝ)) * (1 - ∑ i ∈ range N, 1 / (a i : ℝ)) := by
  induction N with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih fun i hi => h i (by omega)
    have hk : (0 : ℝ) < a k := by exact_mod_cast h k (by omega)
    refine ⟨a k * z - ∏ i ∈ range k, (a i : ℤ), ?_⟩
    push_cast
    rw [prod_range_succ, sum_range_succ, hz]
    field_simp
    ring

lemma gap (a : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, 1 ≤ a i) (hs : ∑ i ∈ range N, 1 / (a i : ℝ) < 1) :
    1 / ∏ i ∈ range N, (a i : ℝ) ≤ 1 - ∑ i ∈ range N, 1 / (a i : ℝ) := by
  obtain ⟨z, hz⟩ := int_gap a N h
  have hp := prod_pos' a N h
  have h0 : (0 : ℝ) < z := by rw [hz]; exact mul_pos hp (by linarith)
  have h1 : (1 : ℝ) ≤ z := by exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < z)
  rw [div_le_iff₀ hp]
  linarith

lemma abel (a : ℕ → ℕ) (k : ℕ) (d : ℕ → ℝ) (hm : ∀ i, i + 1 < k + 1 → a i ≤ a (i + 1))
    (hD : ∀ j ≤ k, 0 ≤ ∑ i ∈ range j, d i) :
    ∀ j ≤ k, ∑ i ∈ range (j + 1), (a i : ℝ) * d i ≤ a j * ∑ i ∈ range (j + 1), d i := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hD (j + 1) hj
    have h3 : (a j : ℝ) ≤ a (j + 1) := by exact_mod_cast hm j (by omega)
    rw [sum_range_succ, sum_range_succ (fun i => d i) (j + 1), mul_add]
    have := mul_le_mul_of_nonneg_right h3 h2
    linarith

lemma core (N : ℕ) : ∀ a : ℕ → ℕ, (∀ i < N, 1 ≤ a i) → (∀ i, i + 1 < N → a i ≤ a (i + 1)) →
    ∑ i ∈ range N, 1 / (a i : ℝ) < 1 →
    ∑ i ∈ range N, 1 / (s i : ℝ) ≤ ∑ i ∈ range N, 1 / (a i : ℝ) → ∀ i < N, a i = s i := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  rcases N with _ | k
  · intro a _ _ _ _ i hi; omega
  intro a ha hm hlt hle
  have hsub : ∀ j ≤ k + 1, ∑ i ∈ range j, 1 / (a i : ℝ) < 1 := fun j hj =>
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun i _ _ => by positivity) hlt
  have hD : ∀ j ≤ k, 0 ≤ ∑ i ∈ range j, (1 / (s i : ℝ) - 1 / (a i : ℝ)) := by
    intro j hj
    rw [sum_sub_distrib]
    by_contra hcon
    have h1 := IH j (by omega) a (fun i hi => ha i (by omega)) (fun i hi => hm i (by omega))
      (hsub j (by omega)) (by linarith)
    apply hcon
    have h2 : ∑ i ∈ range j, 1 / (a i : ℝ) = ∑ i ∈ range j, 1 / (s i : ℝ) :=
      sum_congr rfl fun i hi => by rw [h1 i (mem_range.1 hi)]
    rw [h2, sub_self]
  have hpa := prod_pos' a (k + 1) ha
  have hps := prod_pos' s (k + 1) fun i _ => s_pos i
  have hprod : ∏ i ∈ range (k + 1), (s i : ℝ) ≤ ∏ i ∈ range (k + 1), (a i : ℝ) := by
    have h1 := gap a (k + 1) ha hlt
    have h2 := s_sum (k + 1)
    exact (one_div_le_one_div hpa hps).1 (by linarith)
  have hab := abel a k (fun i => 1 / (s i : ℝ) - 1 / (a i : ℝ)) hm hD k le_rfl
  have hDl : ∑ i ∈ range (k + 1), (1 / (s i : ℝ) - 1 / (a i : ℝ)) ≤ 0 := by
    rw [sum_sub_distrib]; linarith
  have hle0 : ∑ i ∈ range (k + 1), ((a i : ℝ) / s i - 1) ≤ 0 := by
    have : ∑ i ∈ range (k + 1), ((a i : ℝ) / s i - 1) =
        ∑ i ∈ range (k + 1), (a i : ℝ) * (1 / (s i : ℝ) - 1 / (a i : ℝ)) := by
      refine sum_congr rfl fun i hi => ?_
      have : (0 : ℝ) < a i := by exact_mod_cast ha i (mem_range.1 hi)
      field_simp
    rw [this]
    exact hab.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hDl)
  have hposx : ∀ i ∈ range (k + 1), (0 : ℝ) < (a i : ℝ) / s i := by
    intro i hi
    have h1 : (0 : ℝ) < a i := by exact_mod_cast ha i (mem_range.1 hi)
    have h2 : (0 : ℝ) < s i := by exact_mod_cast s_pos i
    exact div_pos h1 h2
  have hlog : 0 ≤ ∑ i ∈ range (k + 1), Real.log ((a i : ℝ) / s i) := by
    rw [← Real.log_prod (fun i hi => (hposx i hi).ne'), prod_div_distrib]
    exact Real.log_nonneg ((one_le_div hps).2 hprod)
  have hz : ∑ i ∈ range (k + 1), ((a i : ℝ) / s i - 1 - Real.log ((a i : ℝ) / s i)) = 0 := by
    apply le_antisymm
    · rw [sum_sub_distrib]; linarith
    · exact sum_nonneg fun i hi => by linarith [Real.log_le_sub_one_of_pos (hposx i hi)]
  rw [sum_eq_zero_iff_of_nonneg fun i hi => by
    linarith [Real.log_le_sub_one_of_pos (hposx i hi)]] at hz
  intro i hi
  have h1 := hz i (mem_range.2 hi)
  have h2 : (a i : ℝ) / s i = 1 := by
    by_contra hne
    linarith [Real.log_lt_sub_one_of_pos (hposx i (mem_range.2 hi)) hne]
  have h3 : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (s_pos i))
  rw [div_eq_one_iff_eq h3] at h2
  exact_mod_cast h2

lemma deg (n : ℕ) (m : Fin (n + 2) → ℕ) : logDegree n m = 1 - ∑ i, 1 / (m i : ℝ) := by
  rw [logDegree, sum_sub_distrib]
  simp
  ring

lemma coreFin (N : ℕ) (m : Fin N → ℕ) (h1 : ∀ i, 1 ≤ m i) (hlt : ∑ i, 1 / (m i : ℝ) < 1)
    (hle : ∑ i : Fin N, 1 / (s i : ℝ) ≤ ∑ i, 1 / (m i : ℝ)) :
    ∃ e : Equiv.Perm (Fin N), ∀ i, m (e i) = s i := by
  refine ⟨Tuple.sort m, ?_⟩
  let a : ℕ → ℕ := fun i => if h : i < N then m (Tuple.sort m ⟨i, h⟩) else 0
  have ea : ∀ i : Fin N, a i = m (Tuple.sort m i) := fun i => by simp [a]
  have es : ∑ i ∈ range N, 1 / (a i : ℝ) = ∑ i, 1 / (m i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => 1 / (a i : ℝ)) N]
    simp only [ea]
    exact Equiv.sum_comp (Tuple.sort m) fun i => 1 / (m i : ℝ)
  have key := core N a ?_ ?_ (by rw [es]; exact hlt)
    (by rw [es, ← Fin.sum_univ_eq_sum_range (fun i => 1 / (s i : ℝ)) N]; exact hle)
  · intro i
    rw [← ea]; exact key i i.2
  · intro i hi
    have := ea ⟨i, hi⟩
    simp only at this
    rw [this]; exact h1 _
  · intro i hi
    have e1 := ea ⟨i, by omega⟩
    have e2 := ea ⟨i + 1, hi⟩
    simp only at e1 e2
    rw [e1, e2]
    exact Tuple.monotone_sort m (Fin.mk_le_mk.2 (Nat.le_succ i))

lemma degS (n : ℕ) : logDegree n (fun i => s i) = 1 / ((s (n + 2) : ℝ) - 1) := by
  rw [deg, Fin.sum_univ_eq_sum_range (fun i => 1 / (s i : ℝ)) (n + 2), s_sum, s_prod (n + 2)]
  simp

end Z4Syl

open Z4Syl OMA.S_arxiv_2210_11354_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354_c2.main := by
  intro n hn
  have hpos : 0 < logDegree n (fun i => s i) := by
    rw [degS, s_prod (n + 2)]
    have := prod_pos' s (n + 2) fun i _ => s_pos i
    simpa using this
  refine ⟨hpos, by rw [logVolume, degS, div_pow, one_pow], ?_⟩
  intro m h1 h0
  have hlt : ∑ i, 1 / (m i : ℝ) < 1 := by rw [deg] at h0; linarith
  have hmain : logDegree n m ≤ logDegree n (fun i => s i) →
      ∃ e : Equiv.Perm (Fin (n + 2)), ∀ i, m (e i) = s i := by
    intro h
    rw [deg, deg] at h
    exact coreFin (n + 2) m h1 hlt (by linarith)
  have hperm : (∃ e : Equiv.Perm (Fin (n + 2)), ∀ i, m (e i) = s i) →
      logDegree n m = logDegree n (fun i => s i) := by
    rintro ⟨e, he⟩
    rw [deg, deg, ← Equiv.sum_comp e fun i => 1 / (m i : ℝ)]
    simp only [he]
  have hle : logDegree n (fun i => s i) ≤ logDegree n m := by
    rcases le_total (logDegree n (fun i => s i)) (logDegree n m) with h | h
    · exact h
    · exact (hperm (hmain h)).ge
  refine ⟨pow_le_pow_left₀ hpos.le hle n, ?_, ?_⟩
  · intro h
    exact hmain ((pow_left_inj₀ h0.le hpos.le (by omega)).1 h).le
  · intro h
    rw [logVolume, logVolume, hperm h]
