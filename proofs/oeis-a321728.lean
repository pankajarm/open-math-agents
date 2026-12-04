import OMAStatements.S_oeis_a321728
import Mathlib

namespace OMA.W270

def comps : ℕ → ℕ → List (List ℕ)
  | 0, k => if k = 0 then [[]] else []
  | f + 1, k => if k = 0 then [[]] else
      (List.range k).flatMap (fun i => (comps f (k - i - 1)).map (fun t => (i + 1) :: t))

theorem mem_comps : ∀ (l : List ℕ) (f k : ℕ), (∀ x ∈ l, 0 < x) → l.length ≤ f →
    l.sum = k → l ∈ comps f k := by
  intro l
  induction l with
  | nil => intro f k _ _ hk; subst hk; cases f <;> simp [comps]
  | cons a l ih =>
    intro f k hpos hlen hk
    cases f with
    | zero => simp at hlen
    | succ f =>
      have ha : 0 < a := hpos a (by simp)
      simp only [List.sum_cons] at hk
      have h2 := ih f (k - a) (fun x hx => hpos x (by simp [hx])) (by simpa using hlen) (by omega)
      rw [comps, if_neg (by omega)]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a - 1, by omega, l, ?_, by congr 1; omega⟩
      have : k - (a - 1) - 1 = k - a := by omega
      rw [this]; exact h2

def S : List (Multiset ℕ) :=
  [↑[6], ↑[5,1], ↑[4,2], ↑[4,1,1], ↑[3,3], ↑[3,2,1], ↑[3,1,1,1], ↑[2,2,2], ↑[2,2,1,1],
   ↑[2,1,1,1,1], ↑[1,1,1,1,1,1]]

theorem comps_S : ∀ t ∈ comps 6 6, (t : Multiset ℕ) ∈ S := by decide +kernel

theorem len_le (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem enum (m : Multiset ℕ) (hpos : ∀ {i}, i ∈ m → 0 < i) (hs : m.sum = 6) : m ∈ S := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hpos' : ∀ x ∈ l, 0 < x := fun x hx => hpos (by simpa using hx)
  have hs' : l.sum = 6 := by simpa using hs
  have := mem_comps l 6 6 hpos' (by have := len_le l hpos'; omega) hs'
  exact comps_S l this

open OMA.S_oeis_a321728 in
theorem cs_iff {n : ℕ} (m : Multiset ℕ) (h1 : ∀ {i}, i ∈ m → 0 < i) (h2 : m.sum = n)
    (L : List ℕ) (hL : m.sort (· ≥ ·) = L) :
    CanSection (⟨m, h1, h2⟩ : Nat.Partition n) ↔ ∃ f : Fin L.length → Fin n, ∀ j : Fin n,
      ((Finset.univ.filter (fun i => f i = j)).sum (fun i => L.get i)) =
        (m.filter (fun x => j.val < x)).card := by
  subst hL; rfl

theorem sort_coe (L : List ℕ) (h : L.Pairwise (· ≥ ·)) :
    (L : Multiset ℕ).sort (· ≥ ·) = L := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using h)

open OMA.S_oeis_a321728 in
theorem hlg_mk {n : ℕ} (m : Multiset ℕ) (h1 : ∀ {i}, i ∈ m → 0 < i) (h2 : m.sum = n)
    (k : ℕ) (hk : Multiset.card m = k)
    (A : Fin k → Fin k → Bool) (h : Fin k → Bool)
    (c1 : ∀ i j, A i j = A j i) (c2 : ∀ i, A i i = false)
    (c3 : ((Finset.univ : Finset (Fin k)).val.map
      (fun v => (Finset.univ.filter (fun w => A v w = true)).card
                  + (if h v = true then 1 else 0))) = m) :
    IsHalfLoopGraphical (⟨m, h1, h2⟩ : Nat.Partition n) := by
  subst hk; exact ⟨A, h, c1, c2, c3⟩

def mkA (n : ℕ) (E : List (ℕ × ℕ)) : Fin n → Fin n → Bool :=
  fun i j => decide ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)

def mkH (n : ℕ) (H : List ℕ) : Fin n → Bool := fun i => decide (i.val ∈ H)

open OMA.S_oeis_a321728 in
theorem key (p : Nat.Partition 6) : ¬ IsHalfLoopGraphical p → ¬ CanSection p := by
  obtain ⟨parts, hpos, hsum⟩ := p
  have hm := enum parts hpos hsum
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; rw [cs_iff _ hpos hsum _ (sort_coe _ (by decide))]; decide +kernel
  · intro _; rw [cs_iff _ hpos hsum _ (sort_coe _ (by decide))]; decide +kernel
  · intro _; rw [cs_iff _ hpos hsum _ (sort_coe _ (by decide))]; decide +kernel
  · intro _; rw [cs_iff _ hpos hsum _ (sort_coe _ (by decide))]; decide +kernel
  · intro _; rw [cs_iff _ hpos hsum _ (sort_coe _ (by decide))]; decide +kernel
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 3 rfl (mkA 3 [(0,1),(0,2)]) (mkH 3 [0,1]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 4 rfl (mkA 4 [(0,1),(0,2),(0,3)]) (mkH 4 []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 3 rfl (mkA 3 [(0,1),(0,2),(1,2)]) (mkH 3 []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 4 rfl (mkA 4 [(0,1),(0,2),(1,3)]) (mkH 4 []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 5 rfl (mkA 5 [(0,1),(0,2)]) (mkH 5 [3,4]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro h; exfalso; apply h
    exact hlg_mk _ hpos hsum 6 rfl (mkA 6 []) (mkH 6 [0,1,2,3,4,5]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pos222 : ∀ {i : ℕ}, i ∈ (↑[2,2,2] : Multiset ℕ) → 0 < i := by
  intro i hi; simp at hi; omega

theorem sum222 : (↑[2,2,2] : Multiset ℕ).sum = 6 := by decide

open OMA.S_oeis_a321728 in
theorem p222_ncs : ¬ CanSection (⟨↑[2,2,2], pos222, sum222⟩ : Nat.Partition 6) := by
  rw [cs_iff _ pos222 sum222 _ (sort_coe [2,2,2] (by decide))]; decide +kernel

open OMA.S_oeis_a321728 in
theorem p222_hlg : IsHalfLoopGraphical (⟨↑[2,2,2], pos222, sum222⟩ : Nat.Partition 6) :=
  hlg_mk _ pos222 sum222 3 rfl (mkA 3 [(0,1),(0,2),(1,2)]) (mkH 3 []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end OMA.W270

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321728.main) := by
  intro h
  have h6 := h 6
  apply absurd h6
  apply Nat.ne_of_gt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨⟨↑[2,2,2], OMA.W270.pos222, OMA.W270.sum222⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact OMA.W270.p222_ncs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact OMA.W270.p222_hlg
  · intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact OMA.W270.key p
