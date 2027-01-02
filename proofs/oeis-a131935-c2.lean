import OMAStatements.S_oeis_a131935_c2
import Mathlib

/-
Parent part (namespace Lane2A131935P: the lemma r and the theorem parent_thm): copied from the
parent proof proofs/oeis-a131935.lean now on the upstream default branch (git blob
e984d7f4061e058034376caf086da75263ee5c90), filed by @adamwoodland-personal in PR 81739, which
shortened the proof of @takanashi898 (PR 40406, blob fe96937a). Changes: put in its own namespace with the _c2
statement namespace opened, and the final theorem renamed (its type is the parent's theorem). The
count part (namespace Lane2A131935) is new.
-/

namespace Lane2A131935P

open OMA.S_oeis_a131935_c2

-- Four advance steps from any state satisfy the recurrence (case on the parity flag); the
-- generating-function identity follows from it, with the first five coefficients by rfl.
lemma r (m) : a (m + 5) + a (m + 2) + a (m + 1) = a (m + 4) + 3 * a (m + 3) := by
  simp [a, state]; rcases state m with ⟨_|_, _⟩ <;> simp +arith [advance, oddToEven, evenToOdd, Endpoints.total]
theorem parent_thm : (∀ n : Nat, 1 ≤ n →
      a (n + 4) + a (n + 1) + a n = a (n + 3) + 3 * a (n + 2)) ∧
    (∀ n : Nat,
      productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] n = numeratorCoeff n) :=
  ⟨fun | n+1, _ => r n, fun | 0|1|2|3|4 => rfl | k+5 => by have := r k; simp +arith [productCoeff, numeratorCoeff]; omega⟩

end Lane2A131935P

/-! ### The count (new): Khalimsky-continuous functions -/

namespace Lane2A131935

open OMA.S_oeis_a131935_c2 Finset Topology

theorem mem_nbhd (x y : ℤ) :
    y ∈ khalNbhd x ↔ (if x % 2 = 0 then x - 1 ≤ y ∧ y ≤ x + 1 else y = x) := by
  unfold khalNbhd
  by_cases h : x % 2 = 0
  · rw [if_pos (Int.even_iff.mpr h), if_pos h]; simp
  · rw [if_neg (fun hh => h (Int.even_iff.mp hh)), if_neg h]; simp

theorem nbhd_self (x : ℤ) : x ∈ khalNbhd x := by
  rw [mem_nbhd]; split_ifs <;> omega

theorem nbhd_trans {x y z : ℤ} (h1 : y ∈ khalNbhd x) (h2 : z ∈ khalNbhd y) : z ∈ khalNbhd x := by
  rw [mem_nbhd] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem isOpen_iff (U : Set ℤ) : IsOpen[khalimsky] U ↔ ∀ x ∈ U, khalNbhd x ⊆ U := by
  constructor
  · intro h
    induction h with
    | basic s hs =>
      obtain ⟨y, rfl⟩ := hs
      intro x hx z hz
      exact nbhd_trans hx hz
    | univ => intro x _; exact Set.subset_univ _
    | inter s t _ _ ihs iht =>
      intro x hx
      exact Set.subset_inter (ihs x hx.1) (iht x hx.2)
    | sUnion S _ ih =>
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
      exact (ih t ht x hxt).trans (Set.subset_sUnion_of_mem ht)
  · intro h
    have e : U = ⋃ x ∈ U, khalNbhd x := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · intro hy; exact ⟨y, hy, nbhd_self y⟩
      · rintro ⟨x, hx, hy⟩; exact h x hx hy
    rw [e]
    let _ := khalimsky
    exact isOpen_biUnion fun x _ =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

theorem isOpen_fin (m : ℕ) (V : Set (Fin m)) :
    IsOpen[khalFin m] V ↔
      ∀ i ∈ V, ∀ j : Fin m, ((j : ℕ) : ℤ) ∈ khalNbhd ((i : ℕ) : ℤ) → j ∈ V := by
  unfold khalFin
  rw [@isOpen_induced_iff _ _ khalimsky]
  constructor
  · rintro ⟨U, hU, rfl⟩ i hi j hj
    exact (isOpen_iff U).mp hU _ hi hj
  · intro h
    refine ⟨⋃ i ∈ V, khalNbhd ((i : ℕ) : ℤ), ?_, ?_⟩
    · refine (isOpen_iff _).mpr ?_
      intro x hx z hz
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, hi, nbhd_trans hxi hz⟩
    · ext j
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi, hj⟩; exact h i hi j hj
      · intro hj; exact ⟨j, hj, nbhd_self _⟩

/-- The local form of continuity. -/
def G {n : ℕ} (f : Fin n → Fin 4) : Prop :=
  ∀ i j : Fin n, ((j : ℕ) : ℤ) ∈ khalNbhd ((i : ℕ) : ℤ) →
    (((f j : ℕ) : ℤ)) ∈ khalNbhd (((f i : ℕ) : ℤ))

theorem cont_iff (n : ℕ) (f : Fin n → Fin 4) :
    @Continuous _ _ (khalFin n) (khalFin 4) f ↔ G f := by
  rw [@continuous_def _ _ (khalFin n) (khalFin 4)]
  constructor
  · intro h i j hij
    have hV : IsOpen[khalFin 4] {k : Fin 4 | ((k : ℕ) : ℤ) ∈ khalNbhd (((f i : ℕ) : ℤ))} := by
      rw [isOpen_fin]
      intro k hk l hl
      exact nbhd_trans hk hl
    have := (isOpen_fin n _).mp (h _ hV) i (nbhd_self _) j hij
    exact this
  · intro hG s hs
    rw [isOpen_fin]
    intro i hi j hj
    exact (isOpen_fin 4 s).mp hs (f i) hi (f j) (hG i j hj)

/-- The constraint between the value u at index m and the value v at index m + 1. -/
def step (m : ℕ) (u v : Fin 4) : Prop :=
  if m % 2 = 0 then ((v : ℕ) : ℤ) ∈ khalNbhd ((u : ℕ) : ℤ) else ((u : ℕ) : ℤ) ∈ khalNbhd ((v : ℕ) : ℤ)

theorem G_snoc (m : ℕ) (g : Fin (m + 1) → Fin 4) (v : Fin 4) :
    G (Fin.snoc g v : Fin (m + 2) → Fin 4) ↔ G g ∧ step m (g (Fin.last m)) v := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := h i.castSucc j.castSucc (by simpa using hij)
      simpa using this
    · unfold step
      split_ifs with hm
      · have := h (Fin.last m).castSucc (Fin.last (m + 1)) (by
          simp only [Fin.val_castSucc, Fin.val_last]; rw [mem_nbhd]; push_cast
          rw [if_pos (by omega)]; omega)
        simpa using this
      · have := h (Fin.last (m + 1)) (Fin.last m).castSucc (by
          simp only [Fin.val_castSucc, Fin.val_last]; rw [mem_nbhd]; push_cast
          rw [if_pos (by omega)]; omega)
        simpa using this
  · rintro ⟨hg, hs⟩ i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact nbhd_self _
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last] at hij
        rw [mem_nbhd] at hij
        push_cast at hij
        have hjm : (j : ℕ) = m := by split_ifs at hij <;> omega
        have hmo : ¬ m % 2 = 0 := by split_ifs at hij with hh <;> omega
        have : j = Fin.last m := Fin.ext (by simpa using hjm)
        subst this
        unfold step at hs
        rw [if_neg hmo] at hs
        exact hs
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last] at hij
        rw [mem_nbhd] at hij
        push_cast at hij
        have him : (i : ℕ) = m := by have := i.2; split_ifs at hij <;> omega
        have hme : m % 2 = 0 := by have := i.2; split_ifs at hij with hh <;> omega
        have : i = Fin.last m := Fin.ext (by simpa using him)
        subst this
        unfold step at hs
        rw [if_pos hme] at hs
        exact hs
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hg i j (by simpa using hij)

open Classical in
/-- Continuous (local form) functions on [0, m] ending at v. -/
noncomputable def cnt (m : ℕ) (v : Fin 4) : ℕ :=
  (univ.filter (fun f : Fin (m + 1) → Fin 4 => G f ∧ f (Fin.last m) = v)).card

open Classical in
theorem cnt_succ (m : ℕ) (v : Fin 4) :
    cnt (m + 1) v = ∑ u : Fin 4, if step m u v then cnt m u else 0 := by
  have h1 : cnt (m + 1) v
      = (univ.filter (fun g : Fin (m + 1) → Fin 4 => G g ∧ step m (g (Fin.last m)) v)).card := by
    unfold cnt
    refine Finset.card_nbij' Fin.init (fun g => Fin.snoc g v) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      have e : (Fin.snoc (Fin.init f) v : Fin (m + 2) → Fin 4) = f := by
        rw [← hf.2]; exact Fin.snoc_init_self f
      have := hf.1
      rw [← e, G_snoc] at this
      simpa using this
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      exact ⟨(G_snoc m g v).mpr hg, by simp⟩
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
      rw [← hf.2]; exact Fin.snoc_init_self f
    · intro g _
      simp
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (m + 1) → Fin 4 => g (Fin.last m))
    (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hs
  · unfold cnt
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hs⟩, h3⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨⟨_, h2⟩, h3⟩
    rw [h3] at h2
    exact hs h2

theorem nb_table (u v : Fin 4) : ((v : ℕ) : ℤ) ∈ khalNbhd ((u : ℕ) : ℤ) ↔
    (if (u : ℕ) % 2 = 0 then (u : ℕ) ≤ (v : ℕ) + 1 ∧ (v : ℕ) ≤ (u : ℕ) + 1 else v = u) := by
  rw [mem_nbhd]
  by_cases h : (u : ℕ) % 2 = 0
  · rw [if_pos (by omega), if_pos h]; omega
  · rw [if_neg (by omega), if_neg h, Fin.ext_iff]; omega

open Classical in
theorem cnt_zero (v : Fin 4) : cnt 0 v = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨fun _ => v, ?_⟩
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨_, h2⟩
    funext i
    rw [show i = Fin.last 0 from Fin.ext (by have := i.2; simp only [Fin.val_last]; omega), h2]
  · rintro rfl
    refine ⟨fun i j _ => ?_, rfl⟩
    exact nbhd_self _

theorem state_eq (k : ℕ) :
    state k = (decide (k % 2 = 0), ⟨cnt k 0, cnt k 1, cnt k 2, cnt k 3⟩) := by
  induction k with
  | zero => simp [state, cnt_zero]
  | succ k ih =>
    rw [state, ih]
    simp only [cnt_succ, Fin.sum_univ_four, step]
    by_cases hk : k % 2 = 0
    · have hk' : ¬ (k + 1) % 2 = 0 := by omega
      simp only [hk, hk', decide_true, decide_false, if_true, advance, oddToEven, nb_table]
      simp
    · have hk' : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk', decide_true, decide_false, if_false, advance, evenToOdd, nb_table]
      simp

open Classical in
theorem count_eq (n : ℕ) (hn : 1 ≤ n) : count n = a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, state_eq, count]
  simp only [Endpoints.total]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun f => cont_iff (k + 1) f)),
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k + 1) → Fin 4 => g (Fin.last k))
      (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_four]
  simp only [cnt, Finset.filter_filter]

end Lane2A131935

theorem OMA.solution : type_of% @OMA.S_oeis_a131935_c2.main :=
  ⟨Lane2A131935.count_eq, Lane2A131935P.parent_thm⟩
