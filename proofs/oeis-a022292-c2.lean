import OMAStatements.S_oeis_a022292_c2
import Mathlib

namespace WG22292
open OMA.S_oeis_a022292_c2

lemma rs_succ (K : ℕ → ℕ) (i : ℕ) : runStart K (i+1) = runStart K i + K i := Finset.sum_range_succ _ _

section
variable {K : ℕ → ℕ} (h : IsKolakoski K)
include h

lemma first (i : ℕ) : K (runStart K i) = if i % 2 = 0 then 1 else 2 := by
  refine h.2 i _ le_rfl ?_
  rw [rs_succ]; rcases h.1 i with e | e <;> omega

lemma second (i : ℕ) (hi : K i = 2) : K (runStart K i + 1) = if i % 2 = 0 then 1 else 2 := by
  refine h.2 i _ (by omega) ?_
  rw [rs_succ]; omega

lemma ge (i : ℕ) : i ≤ runStart K i := by
  induction i with
  | zero => simp
  | succ i ih => rw [rs_succ]; rcases h.1 i with e | e <;> omega

lemma le (i : ℕ) : runStart K i ≤ 2 * i := by
  induction i with
  | zero => simp [runStart]
  | succ i ih => rw [rs_succ]; rcases h.1 i with e | e <;> omega

lemma run (j : ℕ) : ∃ r, r ≤ j ∧ runStart K r ≤ j ∧ j < runStart K (r+1) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp [runStart], by rw [rs_succ]; rcases h.1 0 with e | e <;> omega⟩
  | succ j ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih
    by_cases hh : j + 1 < runStart K (r+1)
    · exact ⟨r, by omega, by omega, hh⟩
    · refine ⟨r+1, by omega, by omega, ?_⟩
      rw [rs_succ K (r+1)]; rcases h.1 (r+1) with e | e <;> omega

lemma no222 (j : ℕ) (h0 : K j = 2) (h1 : K (j+1) = 2) (h2 : K (j+2) = 2) : False := by
  obtain ⟨r, -, a, b⟩ := run h j
  have e0 := h.2 r j a b
  have e1 := first h (r+1)
  rw [rs_succ] at b e1
  have : runStart K r + K r = j + 1 ∨ runStart K r + K r = j + 2 := by
    rcases h.1 r with e | e <;> omega
  rcases this with e | e <;> rw [e] at e1 <;> split_ifs at e0 e1 <;> omega

lemma k0 : K 0 = 1 := by simpa [runStart] using first h 0
lemma k1 : K 1 = 2 := by
  have := first h 1
  simpa [runStart, k0 h] using this

lemma bal (m : ℕ) : runStart K m + ((Finset.range m).filter fun j => K j = 1).card = 2 * m := by
  induction m with
  | zero => simp [runStart]
  | succ m ih =>
    rw [rs_succ, Finset.range_add_one, Finset.filter_insert]
    rcases h.1 m with e | e
    · rw [if_pos e, Finset.card_insert_of_notMem (by simp)]; omega
    · rw [if_neg (by omega)]; omega

lemma clause3 (N : ℕ) : ∃ m, N ≤ m ∧ m ≤ 4 * N + 20 ∧ Even m ∧ ¬ OMA.S_oeis_a022292_c2.Balanced K m := by
  by_contra hc
  push Not at hc
  have pair : ∀ j, N ≤ 2 * j → 2 * j ≤ 4 * N + 18 → K (2*j) ≠ K (2*j+1) := by
    intro j h1 h2 he
    have a := hc (2*j) h1 (by omega) ⟨j, by ring⟩
    have b := hc (2*j+2) (by omega) (by omega) ⟨j+1, by ring⟩
    have a' := bal h (2*j)
    have b' := bal h (2*j+2)
    unfold OMA.S_oeis_a022292_c2.Balanced at a b
    rw [rs_succ K (2*j+1), rs_succ K (2*j)] at b'
    rcases h.1 (2*j) with e | e <;> omega
  have odd : ∀ i, K i = 2 → N ≤ runStart K i → runStart K i ≤ 4 * N + 18 → runStart K i % 2 = 1 := by
    intro i hi h1 h2
    by_contra hh
    obtain ⟨j, hj⟩ : ∃ j, runStart K i = 2 * j := ⟨runStart K i / 2, by omega⟩
    have a := first h i
    have b := second h i hi
    rw [hj] at a b h1 h2
    exact pair j h1 h2 (a.trans b.symm)
  have no212 : ∀ i, N ≤ i → i ≤ 2 * N + 7 → K i = 2 → K (i+1) = 1 → K (i+2) = 2 → False := by
    intro i h1 h2 a b c
    have g := ge h i
    have l := le h (i+2)
    have s : runStart K (i+2) = runStart K i + 3 := by
      rw [rs_succ K (i+1), rs_succ K i, a, b]
    have o1 := odd i a (by omega) (by omega)
    have o2 := odd (i+2) c (by omega) (by omega)
    omega
  have ev : ∀ e, e % 2 = 0 → N + 1 ≤ e → e ≤ N + 4 → K e = 2 := by
    intro e he h1 h2
    rcases h.1 e with hh | hh
    swap
    · exact hh
    exfalso
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have g := ge h (d+1)
    have l := le h (d+1)
    obtain ⟨p, hp⟩ : ∃ p, runStart K (d+1) = p + 1 := ⟨runStart K (d+1) - 1, by omega⟩
    have a : K p = 2 := by
      have := h.2 d p (by rw [rs_succ] at hp; rcases h.1 d with e | e <;> omega) (by omega)
      rwa [if_neg (by omega)] at this
    have b := first h (d+1)
    have c := first h (d+2)
    rw [rs_succ K (d+1), hh, hp, if_neg (by omega)] at c
    rw [hp, if_pos he] at b
    exact no212 p (by omega) (by omega) a b c
  obtain ⟨e, he, h1, h2⟩ : ∃ e, e % 2 = 0 ∧ N + 1 ≤ e ∧ e ≤ N + 2 :=
    ⟨2 * ((N+2)/2), by omega, by omega, by omega⟩
  have a := ev e he (by omega) (by omega)
  have c := ev (e+2) (by omega) (by omega) (by omega)
  rcases h.1 (e+1) with b | b
  · exact no212 e (by omega) (by omega) a b c
  · exact no222 h e a b c

lemma vals : K 0 = 1 ∧ K 1 = 2 ∧ K 2 = 2 ∧ K 3 = 1 ∧ K 4 = 1 ∧ K 5 = 2 ∧ K 6 = 1 ∧ K 7 = 2 ∧ K 8 = 2 ∧
    K 9 = 1 ∧ K 10 = 2 ∧ K 11 = 2 ∧ K 12 = 1 ∧ K 13 = 1 := by
  have a0 := k0 h
  have a1 := k1 h
  have s1 : runStart K 1 = 1 := by simp [runStart, a0]
  have a2 : K 2 = 2 := by have := second h 1 a1; rw [s1] at this; simpa using this
  have s2 : runStart K 2 = 3 := by rw [rs_succ, s1, a1]
  have a3 : K 3 = 1 := by have := first h 2; rw [s2] at this; simpa using this
  have a4 : K 4 = 1 := by have := second h 2 a2; rw [s2] at this; simpa using this
  have s3 : runStart K 3 = 5 := by rw [rs_succ, s2, a2]
  have a5 : K 5 = 2 := by have := first h 3; rw [s3] at this; simpa using this
  have s4 : runStart K 4 = 6 := by rw [rs_succ, s3, a3]
  have a6 : K 6 = 1 := by have := first h 4; rw [s4] at this; simpa using this
  have s5 : runStart K 5 = 7 := by rw [rs_succ, s4, a4]
  have a7 : K 7 = 2 := by have := first h 5; rw [s5] at this; simpa using this
  have a8 : K 8 = 2 := by have := second h 5 a5; rw [s5] at this; simpa using this
  have s6 : runStart K 6 = 9 := by rw [rs_succ, s5, a5]
  have a9 : K 9 = 1 := by have := first h 6; rw [s6] at this; simpa using this
  have s7 : runStart K 7 = 10 := by rw [rs_succ, s6, a6]
  have a10 : K 10 = 2 := by have := first h 7; rw [s7] at this; simpa using this
  have a11 : K 11 = 2 := by have := second h 7 a7; rw [s7] at this; simpa using this
  have s8 : runStart K 8 = 12 := by rw [rs_succ, s7, a7]
  have a12 : K 12 = 1 := by have := first h 8; rw [s8] at this; simpa using this
  have a13 : K 13 = 1 := by have := second h 8 a8; rw [s8] at this; simpa using this
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩

lemma clause4 (m : ℕ) (hm : m < 15) : OMA.S_oeis_a022292_c2.Balanced K m ↔ m ∈ ({0, 2, 4, 6, 8, 10, 14} : Finset ℕ) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := vals h
  have b := bal h m
  unfold OMA.S_oeis_a022292_c2.Balanced
  have : runStart K m = ∑ t ∈ Finset.range m, K t := rfl
  interval_cases m <;> simp [Finset.sum_range_succ, *] at this <;> simp <;> omega
end

lemma uniq {K K' : ℕ → ℕ} (h : IsKolakoski K) (h' : IsKolakoski K') (j : ℕ) : K j = K' j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨r, a, b, c⟩ := run h j
    have rs : ∀ i, i ≤ j → runStart K i = runStart K' i := fun i hi =>
      Finset.sum_congr rfl fun t ht => ih t (by have := Finset.mem_range.1 ht; omega)
    rcases a.lt_or_eq with a | rfl
    · rw [h.2 r j b c, h'.2 r j (by rw [← rs r a.le]; exact b) (by rw [← rs (r+1) a]; exact c)]
    · rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr
      · rw [k0 h, k0 h']
      · rw [k1 h, k1 h']
      · exfalso
        have : ∀ n, n + 3 ≤ runStart K (n + 2) := by
          intro n
          induction n with
          | zero => rw [rs_succ, rs_succ, k0 h, k1 h]; omega
          | succ n ih => rw [rs_succ]; rcases h.1 (n+2) with e | e <;> omega
        have := this (r - 2)
        rw [show r - 2 + 2 = r by omega] at this
        omega

def F : ℕ → List ℕ
  | 0 => []
  | i+1 => F i ++ List.replicate ((F i).getD i (i%2+1)) (i%2+1)

def G (j : ℕ) : ℕ := (F (j+1)).getD j 0

lemma F_mem (i : ℕ) : ∀ x ∈ F i, x = 1 ∨ x = 2 := by
  induction i with
  | zero => simp [F]
  | succ i ih =>
    intro x hx
    rw [F, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · have := List.eq_of_mem_replicate hx; omega

lemma v_mem (i : ℕ) : (F i).getD i (i%2+1) = 1 ∨ (F i).getD i (i%2+1) = 2 := by
  by_cases hh : i < (F i).length
  · rw [List.getD_eq_getElem _ _ hh]; exact F_mem i _ (List.getElem_mem hh)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma F_len (i : ℕ) : i ≤ (F i).length := by
  induction i with
  | zero => simp
  | succ i ih => rw [F, List.length_append, List.length_replicate]; rcases v_mem i with e | e <;> omega

lemma F_stab (i d j : ℕ) (hj : j < (F i).length) : (F (i+d)).getD j 0 = (F i).getD j 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have : j < (F (i+d)).length := by
      have : ∀ d, (F i).length ≤ (F (i+d)).length := by
        intro d
        induction d with
        | zero => exact le_rfl
        | succ d ih => rw [← add_assoc, F, List.length_append]; omega
      have := this d; omega
    rw [← ih, ← add_assoc, F, List.getD_append _ _ _ _ this]

lemma G_eq (i j : ℕ) (hj : j < (F i).length) : G j = (F i).getD j 0 := by
  have h1 := F_stab i (j+1) j hj
  have h2 := F_stab (j+1) i j (by have := F_len (j+1); omega)
  rw [G, ← h1, ← h2, add_comm]

lemma G_v (i : ℕ) : G i = (F i).getD i (i%2+1) := by
  by_cases hh : i < (F i).length
  · rw [G_eq i i hh, List.getD_eq_getElem _ _ hh, List.getD_eq_getElem _ _ hh]
  · have hl := F_len i
    have hv := v_mem i
    rw [List.getD_eq_default _ _ (by omega)] at *
    rw [G, F, List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default _ (i%2+1) (by omega),
      List.getD_replicate]
    omega

lemma G_rs (i : ℕ) : runStart G i = (F i).length := by
  induction i with
  | zero => simp [runStart, F]
  | succ i ih => rw [rs_succ, ih, F, List.length_append, List.length_replicate, G_v]

lemma G_kol : IsKolakoski G := by
  refine ⟨fun i => by rw [G_v]; exact v_mem i, fun i j h1 h2 => ?_⟩
  rw [G_rs] at h1 h2
  rw [G_eq (i+1) j h2, F, List.getD_append_right _ _ _ _ h1, List.getD_replicate]
  · split_ifs <;> omega
  · rw [F, List.length_append, List.length_replicate] at h2; omega

end WG22292

theorem OMA.solution : type_of% @OMA.S_oeis_a022292_c2.main :=
  ⟨⟨WG22292.G, WG22292.G_kol, fun _ h => funext fun j => WG22292.uniq h WG22292.G_kol j⟩, fun _ h =>
    ⟨fun m => by have := WG22292.bal h m; unfold OMA.S_oeis_a022292_c2.Balanced; omega,
      WG22292.clause3 h, WG22292.clause4 h⟩⟩
