import OMAStatements.S_oeis_a055187_c2
import Mathlib

namespace A055187c2
open OMA.S_oeis_a055187_c2

def mx (s : List ℕ) : ℕ := s.foldr max 0

lemma le_mx {s : List ℕ} {x : ℕ} (h : x ∈ s) : x ≤ mx s := by
  induction s with
  | nil => simp at h
  | cons y s ih =>
    simp only [mx, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma mx_mem {s : List ℕ} (h : s ≠ []) : mx s ∈ s := by
  induction s with
  | nil => simp at h
  | cons y s ih =>
    simp only [mx, List.foldr_cons] at ih ⊢
    by_cases hs : s = []
    · subst hs; simp
    · rcases max_choice y (s.foldr max 0) with h | h <;> rw [h]
      · simp
      · exact List.mem_cons_of_mem _ (ih hs)

def N (s : List ℕ) : List ℕ := (List.range (mx s + 1)).filter (fun k => k ∈ s)

lemma mem_N {s : List ℕ} {k : ℕ} : k ∈ N s ↔ k ∈ s := by
  simp only [N, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (le_mx h), h⟩⟩

lemma N_len (s : List ℕ) : (N s).length = s.toFinset.card := by
  have hn : (N s).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hn]
  congr 1; ext k; simp [mem_N]

lemma step_eq (s : List ℕ) : step s = s ++ (N s).flatMap (fun k => [s.count k, k]) := rfl

lemma step_len (s : List ℕ) : (step s).length = s.length + 2 * s.toFinset.card := by
  rw [step_eq, List.length_append, List.length_flatMap, ← N_len]
  simp [mul_comm]

lemma count_mem {s : List ℕ} {k : ℕ} (h : k ∈ s) : s.count k ∈ step s := by
  rw [step_eq, List.mem_append]; right
  exact List.mem_flatMap.2 ⟨k, mem_N.2 h, by simp⟩

lemma step_pos {s : List ℕ} (h : ∀ x ∈ s, 1 ≤ x) : ∀ x ∈ step s, 1 ≤ x := by
  intro x hx
  rw [step_eq, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
    have hk := mem_N.1 hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.count_pos_iff.2 hk
    · exact h _ hk

lemma card_le {s : List ℕ} (h : ∀ x ∈ s, 1 ≤ x) : s.toFinset.card ≤ mx s := by
  have : s.toFinset ⊆ Finset.Icc 1 (mx s) := fun x hx => by
    have hx := List.mem_toFinset.1 hx
    exact Finset.mem_Icc.2 ⟨h x hx, le_mx hx⟩
  simpa using Finset.card_le_card this

lemma mx_mono (s : List ℕ) (hs : s ≠ []) : mx s ≤ mx (step s) :=
  le_mx (by rw [step_eq]; exact List.mem_append_left _ (mx_mem hs))

lemma two_steps {s : List ℕ} (h : ∀ x ∈ s, 1 ≤ x) (hs : s ≠ []) :
    (step (step s)).length ≤ mx (step s) ^ 2 + 4 * mx (step s) := by
  set M := mx (step s) with hM
  have h1 : s.length ≤ s.toFinset.card * M := by
    rw [← List.sum_toFinset_count_eq_length]
    exact Finset.sum_le_card_nsmul _ _ _ fun k hk => le_mx (count_mem (List.mem_toFinset.1 hk))
  have h2 : s.toFinset.card ≤ M := (card_le h).trans (mx_mono s hs)
  have h3 : (step s).toFinset.card ≤ M := card_le (step_pos h)
  rw [step_len, step_len]
  nlinarith

def L (t : ℕ) : List ℕ := step^[t] [1]

lemma L_succ (t : ℕ) : L (t + 1) = step (L t) := Function.iterate_succ_apply' _ _ _

lemma L_ne (t : ℕ) : L t ≠ [] := by
  induction t with
  | zero => simp [L]
  | succ t ih => rw [L_succ, step_eq]; simp [ih]

lemma L_pos (t : ℕ) : ∀ x ∈ L t, 1 ≤ x := by
  induction t with
  | zero => simp [L]
  | succ t ih => rw [L_succ]; exact step_pos ih

lemma L_len (t : ℕ) : (L (t + 1)).length ≤ mx (L t) ^ 2 + 4 * mx (L t) := by
  cases t with
  | zero => decide
  | succ t => rw [L_succ (t + 1), L_succ t]; exact two_steps (L_pos t) (L_ne t)

lemma L_lt (t : ℕ) : (L t).length < (L (t + 1)).length := by
  rw [L_succ, step_len]
  have : 0 < (L t).toFinset.card := Finset.card_pos.2 ⟨_, List.mem_toFinset.2 (mx_mem (L_ne t))⟩
  omega

lemma L_ge (t : ℕ) : t < (L t).length := by
  induction t with
  | zero => simp [L]
  | succ t ih => have := L_lt t; omega

lemma L_pre {s t : ℕ} (h : s ≤ t) : L s <+: L t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih => exact ih.trans (by rw [L_succ, step_eq]; exact List.prefix_append _ _)

lemma pre_get {l l' : List ℕ} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'.getD i 0 = l.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

lemma a_get {i t : ℕ} (hi : i < (L t).length) : a (i + 1) = (L t).getD i 0 := by
  change (L (i + 1)).getD i 0 = _
  have h1 : i < (L (i + 1)).length := (Nat.lt_succ_self i).trans (L_ge (i + 1))
  rcases le_total (i + 1) t with h | h
  · exact (pre_get (L_pre h) h1).symm
  · exact pre_get (L_pre h) hi

lemma S0 : step [1] = [1, 1, 1] := by decide
lemma S1 : step [1, 1, 1] = [1, 1, 1, 3, 1] := by decide
lemma S2 : step [1, 1, 1, 3, 1] = [1, 1, 1, 3, 1, 4, 1, 1, 3] := by decide
lemma S3 : step [1, 1, 1, 3, 1, 4, 1, 1, 3] = [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4] := by decide
lemma S4 : step [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4] = [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8, 1, 1, 2, 3, 3, 2, 4, 1, 6] := by decide

lemma L5 : L 5 = [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8, 1, 1, 2, 3, 3, 2, 4, 1, 6] := by
  rw [L_succ, L_succ, L_succ, L_succ, L_succ, show L 0 = [1] from rfl, S0, S1, S2, S3, S4]

lemma data : (List.range 16).map (fun i => a (i + 1)) = [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8] := by
  have h : (List.range 16).map (fun i => a (i + 1)) = (List.range 16).map (fun i => (L 5).getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    exact a_get (by rw [L5]; simp; omega)
  rw [h, L5]; rfl

lemma sup_ge {n t : ℕ} (h : (L t).length ≤ n) : mx (L t) ≤ (Finset.Icc 1 n).sup a := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mx_mem (L_ne t))
  have h1 : a (i + 1) = mx (L t) := by rw [a_get hi, List.getD_eq_getElem _ _ hi, he]
  rw [← h1]
  exact Finset.le_sup (f := a) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma bound (n : ℕ) (hn : 1 ≤ n) : n + 4 ≤ ((Finset.Icc 1 n).sup a + 2) ^ 2 := by
  have hex : ∃ t, n < (L (t + 1)).length := ⟨n, (Nat.lt_succ_self n).trans (L_ge _)⟩
  classical
  have h1 := Nat.find_spec hex
  have h2 : (L (Nat.find hex)).length ≤ n := by
    rcases h : Nat.find hex with _ | t
    · simpa [L] using hn
    · exact not_lt.1 (Nat.find_min hex (m := t) (by omega))
  have h3 := L_len (Nat.find hex)
  have h4 := sup_ge h2
  nlinarith

lemma ev (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, c < (((Finset.Icc 1 n).sup a : ℕ) : ℝ) / Real.sqrt n := by
  have ht : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (2 / (1 - c)), Filter.eventually_ge_atTop 1] with n h1 h2
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast h2)
  have hb : ((n : ℝ) + 4) ≤ (((Finset.Icc 1 n).sup a : ℕ) + 2 : ℝ) ^ 2 := by exact_mod_cast bound n h2
  have h3 : Real.sqrt n ≤ ((Finset.Icc 1 n).sup a : ℕ) + 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [div_lt_iff₀ (by linarith)] at h1
  rw [lt_div_iff₀ hs]
  nlinarith

end A055187c2

theorem OMA.solution : type_of% @OMA.S_oeis_a055187_c2.main :=
  ⟨A055187c2.data, A055187c2.bound, A055187c2.ev⟩
