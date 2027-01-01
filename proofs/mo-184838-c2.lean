import OMAStatements.S_mo_184838_c2
import Mathlib

namespace W184838

open OMA.S_mo_184838_c2

lemma diffs_length : ∀ l : List ℕ, (diffs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [diffs, List.length_cons, diffs_length (b :: t)]; simp

lemma diffs_snoc : ∀ (l : List ℕ) (x : ℕ), l ≠ [] → ∃ y, diffs (l ++ [x]) = diffs l ++ [y]
  | [], _, h => absurd rfl h
  | [a], x, _ => ⟨(x - a) + (a - x), rfl⟩
  | a :: b :: t, x, _ => by
    obtain ⟨y, hy⟩ := diffs_snoc (b :: t) x (List.cons_ne_nil _ _)
    refine ⟨y, ?_⟩
    rw [List.cons_append, List.cons_append, diffs, ← List.cons_append, hy, diffs,
      List.cons_append]

lemma iter_snoc (l : List ℕ) (x : ℕ) :
    ∀ r, r < l.length → ∃ y, diffs^[r] (l ++ [x]) = diffs^[r] l ++ [y] ∧
      (diffs^[r] l).length = l.length - r := by
  intro r
  induction r with
  | zero => intro _; exact ⟨x, rfl, rfl⟩
  | succ r ih =>
    intro hr
    obtain ⟨y, hy, hlen⟩ := ih (by omega)
    have hne : diffs^[r] l ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    obtain ⟨z, hz⟩ := diffs_snoc _ y hne
    refine ⟨z, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hy, hz]
    · rw [Function.iterate_succ_apply', diffs_length, hlen]; omega

lemma gil_prefix (l : List ℕ) (x : ℕ) (h : IsGilbreath (l ++ [x]) = true) :
    IsGilbreath l = true := by
  unfold IsGilbreath at *
  rw [List.all_eq_true] at *
  intro r hr
  rw [List.mem_range] at hr
  have := h r (List.mem_range.2 (by simp; omega))
  obtain ⟨y, hy, hlen⟩ := iter_snoc l x r hr
  rw [hy] at this
  have hne : diffs^[r] l ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  rwa [List.head?_append_of_ne_nil _ hne] at this

lemma choices_pos (i : ℕ) (hi : 0 < i) : 0 < (choices i).length := by
  unfold choices
  split_ifs with h
  · simp
  · simp; omega

lemma seqs_length (n : ℕ) : (seqs (n + 1)).length = (seqs n).length * (choices (n + 1)).length := by
  rw [seqs, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]

lemma seqs_pos : ∀ n, 0 < (seqs n).length
  | 0 => by simp [seqs]
  | n + 1 => by rw [seqs_length]; exact Nat.mul_pos (seqs_pos n) (choices_pos _ (by omega))

lemma gil_length (n : ℕ) :
    ((seqs (n + 1)).filter IsGilbreath).length ≤
      ((seqs n).filter IsGilbreath).length * (choices (n + 1)).length := by
  rw [seqs, List.filter_flatMap, List.length_flatMap]
  have key : ∀ d ∈ seqs n,
      (List.filter IsGilbreath ((choices (n + 1)).map (fun x => d ++ [x]))).length ≤
        if IsGilbreath d = true then (choices (n + 1)).length else 0 := by
    intro d _
    split_ifs with hd
    · exact (List.length_filter_le _ _).trans (by simp)
    · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      intro h'
      exact hd (gil_prefix d x h')
  have hsum : ((seqs n).map fun d =>
      (List.filter IsGilbreath ((choices (n + 1)).map (fun x => d ++ [x]))).length).sum ≤
      ((seqs n).map fun d => if IsGilbreath d = true then (choices (n + 1)).length else 0).sum :=
    List.sum_le_sum (by simpa using key)
  refine hsum.trans (le_of_eq ?_)
  clear key hsum
  induction seqs n with
  | nil => simp
  | cons d t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    split_ifs with h <;> simp [add_mul, add_comm]

lemma alpha_succ_le (n : ℕ) : alpha (n + 1) ≤ alpha n := by
  unfold alpha
  have h1 := gil_length n
  have hc : (0 : ℝ) < (choices (n + 1)).length := by exact_mod_cast choices_pos _ (by omega)
  have he : (0 : ℝ) < (seqs n).length := by exact_mod_cast seqs_pos n
  rw [seqs_length, Nat.cast_mul, div_le_div_iff₀ (by positivity) he]
  have : (((seqs (n + 1)).filter IsGilbreath).length : ℝ) ≤
      ((seqs n).filter IsGilbreath).length * (choices (n + 1)).length := by exact_mod_cast h1
  nlinarith

lemma alpha_nonneg (n : ℕ) : 0 ≤ alpha n := by unfold alpha; positivity

end W184838

open W184838 OMA.S_mo_184838_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_184838_c2.main := by
  have hanti : Antitone alpha := antitone_nat_of_succ_le alpha_succ_le
  have hbdd : BddBelow (Set.range alpha) := ⟨0, by rintro _ ⟨n, rfl⟩; exact alpha_nonneg n⟩
  refine ⟨hanti, ⟨⨅ n, alpha n, tendsto_atTop_ciInf hanti hbdd,
    le_ciInf alpha_nonneg, fun n => ciInf_le hbdd n⟩, ?_⟩
  have h1 : ((seqs 10).filter IsGilbreath).length = 2433 := by decide +kernel
  have h2 : (seqs 10).length = 2880 := by decide +kernel
  unfold alpha
  rw [h1, h2]
  norm_num
