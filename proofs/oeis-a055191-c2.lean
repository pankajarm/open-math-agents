import OMAStatements.S_oeis_a055191_c2
import Mathlib

namespace A055191c2
open OMA.S_oeis_a055191_c2

lemma nodup_ed (l : List ℕ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == x) l
      simp only [List.length_cons] at h
      omega

lemma ed_len (s : List ℕ) : s.eraseDups.length = s.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (nodup_ed s)]
  congr 1; ext k; simp [List.mem_eraseDups]

def step (s : List ℕ) : List ℕ := s ++ nextSegment s

lemma step_eq (s : List ℕ) : step s = s ++ s.eraseDups.flatMap (fun k => [s.count k, k]) := rfl

lemma step_len (s : List ℕ) : (step s).length = s.length + 2 * s.toFinset.card := by
  rw [step_eq, List.length_append, List.length_flatMap, ← ed_len]
  simp [mul_comm]

lemma count_mem {s : List ℕ} {k : ℕ} (h : k ∈ s) : s.count k ∈ step s := by
  rw [step_eq, List.mem_append]; right
  exact List.mem_flatMap.2 ⟨k, List.mem_eraseDups.2 h, by simp⟩

lemma count_lt {s : List ℕ} {k : ℕ} (h : k ∈ s) : s.count k < (step s).count k := by
  rw [step_eq, List.count_append]
  have : 0 < (s.eraseDups.flatMap (fun k => [s.count k, k])).count k :=
    List.count_pos_iff.2 (List.mem_flatMap.2 ⟨k, List.mem_eraseDups.2 h, by simp⟩)
  omega

lemma step_pos {s : List ℕ} (h : ∀ x ∈ s, 1 ≤ x) : ∀ x ∈ step s, 1 ≤ x := by
  intro x hx
  rw [step_eq, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
    have hk := List.mem_eraseDups.1 hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.count_pos_iff.2 hk
    · exact h _ hk

abbrev L (t : ℕ) : List ℕ := stage t

lemma L_succ (t : ℕ) : L (t + 1) = step (L t) := rfl

lemma L_five (t : ℕ) : 5 ∈ L t := by
  induction t with
  | zero => simp [L, stage]
  | succ t ih => rw [L_succ, step_eq]; exact List.mem_append_left _ ih

lemma L_pos (t : ℕ) : ∀ x ∈ L t, 1 ≤ x := by
  induction t with
  | zero => simp [L, stage]
  | succ t ih => rw [L_succ]; exact step_pos ih

lemma L_pre {s t : ℕ} (h : s ≤ t) : L s <+: L t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih => exact ih.trans (by rw [L_succ, step_eq]; exact List.prefix_append _ _)

lemma card_mono {s t : ℕ} (h : s ≤ t) : (L s).toFinset.card ≤ (L t).toFinset.card :=
  Finset.card_le_card fun x hx => List.mem_toFinset.2 ((L_pre h).subset (List.mem_toFinset.1 hx))

lemma L_len (t : ℕ) : (L (t + 1)).length ≤ 1 + 2 * (t + 1) * (L t).toFinset.card := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [L_succ (t + 1), step_len]
    have h := card_mono (Nat.le_succ t)
    have : 2 * (t + 1) * (L t).toFinset.card ≤ 2 * (t + 1) * (L (t + 1)).toFinset.card :=
      Nat.mul_le_mul_left _ h
    have e : 2 * (t + 1 + 1) * (L (t + 1)).toFinset.card =
      2 * (t + 1) * (L (t + 1)).toFinset.card + 2 * (L (t + 1)).toFinset.card := by ring
    omega

lemma card_ge (t : ℕ) : t ≤ (L t).toFinset.card := by
  have hm : StrictMono fun s => (L s).count 5 :=
    strictMono_nat_of_lt_succ fun s => by rw [L_succ]; exact count_lt (L_five s)
  have h : (Finset.range t).image (fun s => (L s).count 5) ⊆ (L t).toFinset := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (L s).count 5 ∈ L (s + 1) := count_mem (L_five s)
    exact List.mem_toFinset.2 ((L_pre (Finset.mem_range.1 hs)).subset h1)
  have := Finset.card_le_card h
  rwa [Finset.card_image_of_injective _ hm.injective, Finset.card_range] at this

lemma L_ge (t : ℕ) : t < (L t).length := by
  induction t with
  | zero => simp [L, stage]
  | succ t ih =>
    have : 0 < (L t).toFinset.card := Finset.card_pos.2 ⟨_, List.mem_toFinset.2 (L_five t)⟩
    rw [L_succ, step_len]; omega

lemma pre_get {l l' : List ℕ} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'.getD i 0 = l.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

lemma a_get {i t : ℕ} (hi : i < (L t).length) : a (i + 1) = (L t).getD i 0 := by
  change (L (i + 1)).getD i 0 = _
  have h1 : i < (L (i + 1)).length := (Nat.lt_succ_self i).trans (L_ge (i + 1))
  rcases le_total (i + 1) t with h | h
  · exact (pre_get (L_pre h) h1).symm
  · exact pre_get (L_pre h) hi

lemma S0 : step [5] = [5, 1, 5] := by decide
lemma S1 : step [5, 1, 5] = [5, 1, 5, 2, 5, 1, 1] := by decide
lemma S2 : step [5, 1, 5, 2, 5, 1, 1] = [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2] := by decide
lemma S3 : step [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2] = [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2, 4, 5, 5, 1, 2, 2, 2, 3] := by decide

lemma L4 : L 4 = [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2, 4, 5, 5, 1, 2, 2, 2, 3] := by
  rw [L_succ, L_succ, L_succ, L_succ, show L 0 = [5] from rfl, S0, S1, S2, S3]

lemma data : (List.range 15).map (fun i => a (i + 1)) = [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2, 4, 5] := by
  have h : (List.range 15).map (fun i => a (i + 1)) = (List.range 15).map (fun i => (L 4).getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    exact a_get (by rw [L4]; simp; omega)
  rw [h, L4]; rfl

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  have h : n - 1 < (L n).length := by have := L_ge n; omega
  change 0 < (L n).getD (n - 1) 0
  rw [List.getD_eq_getElem _ _ h]
  exact L_pos n _ (List.getElem_mem h)

lemma card_sup {n t : ℕ} (h : (L t).length ≤ n) : (L t).toFinset.card ≤ ((Finset.Icc 1 n).image a).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
  refine Finset.mem_image.2 ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [a_get hi, List.getD_eq_getElem _ _ hi, he]

lemma bound (n : ℕ) (hn : 1 ≤ n) :
    n ≤ 2 * ((Finset.Icc 1 n).image a).card * (((Finset.Icc 1 n).image a).card + 1) := by
  have hex : ∃ t, n < (L (t + 1)).length := ⟨n, (Nat.lt_succ_self n).trans (L_ge _)⟩
  classical
  have h1 := Nat.find_spec hex
  have h2 : (L (Nat.find hex)).length ≤ n := by
    rcases h : Nat.find hex with _ | t
    · simpa [L, stage] using hn
    · exact not_lt.1 (Nat.find_min hex (m := t) (by omega))
  generalize Nat.find hex = t at h1 h2
  have h3 := L_len t
  have h4 := card_sup h2
  have h5 := card_ge t
  set d := ((Finset.Icc 1 n).image a).card
  have h6 : 2 * (t + 1) * (L t).toFinset.card ≤ 2 * (d + 1) * d :=
    Nat.mul_le_mul (by omega) h4
  have e : 2 * (d + 1) * d = 2 * d * (d + 1) := by ring
  omega

lemma inf : {k : ℕ | 0 < k ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = k}.Infinite := by
  intro hf
  set D := hf.toFinset.card
  have hb := bound (2 * D * (D + 1) + 1) (by omega)
  have hc : ((Finset.Icc 1 (2 * D * (D + 1) + 1)).image a).card ≤ D := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have hn := (Finset.mem_Icc.1 hn).1
    exact hf.mem_toFinset.2 ⟨a_pos n hn, n, hn, rfl⟩
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) (Nat.add_le_add_right hc 1)
  omega

end A055191c2

theorem OMA.solution : type_of% @OMA.S_oeis_a055191_c2.main :=
  ⟨A055191c2.data, A055191c2.a_pos, A055191c2.bound, A055191c2.inf⟩
