import OMAStatements.S_oeis_a336992_c2
import Mathlib

namespace A336992Proof
open OMA.S_oeis_a336992_c2

theorem orbit_sub {m x : ℕ} (hx : x ∈ orbit m) : orbit x ⊆ orbit m := by
  obtain ⟨k, rfl⟩ := hx
  rintro y ⟨j, rfl⟩
  exact ⟨j + k, by simp only [Function.iterate_add_apply]⟩

theorem self_mem (m : ℕ) : m ∈ orbit m := ⟨0, rfl⟩

theorem closed (n : ℕ) : ∀ x ∈ A n, orbit x ⊆ A n := by
  induction n with
  | zero => intro x hx; simp [A] at hx
  | succ n ih =>
    intro x hx
    simp only [A, Set.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact (ih x hx).trans Set.subset_union_left
    · exact (orbit_sub hx).trans Set.subset_union_right

theorem iio (n : ℕ) : Set.Iio n ⊆ A n := by
  induction n with
  | zero => intro x hx; simp at hx
  | succ n ih =>
    intro y hy
    simp only [Set.mem_Iio] at hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
    · exact Set.subset_union_left (ih h)
    · by_cases hin : y ∈ A y
      · exact Set.subset_union_left hin
      · have hs : sInf (A y)ᶜ = y := by
          apply le_antisymm (Nat.sInf_le hin)
          apply le_csInf ⟨y, hin⟩
          intro k hk
          by_contra hlt
          exact hk (ih (Set.mem_Iio.mpr (not_le.mp hlt)))
        show y ∈ A y ∪ orbit (sInf (A y)ᶜ)
        rw [hs]; exact Set.subset_union_right (self_mem y)

theorem step_mem {m x : ℕ} (hx : x ∈ orbit m) : T x ∈ orbit m := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + 1, by simp only [Function.iterate_succ_apply']⟩

theorem iter_closed {S : Set ℕ} (hS : ∀ x ∈ S, T x ∈ S) {x : ℕ} (hx : x ∈ S) (k : ℕ) : T^[k] x ∈ S := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih

theorem orbit_sub_closed {S : Set ℕ} (hS : ∀ x ∈ S, T x ∈ S) {x : ℕ} (hx : x ∈ S) : orbit x ⊆ S := by
  rintro _ ⟨k, rfl⟩; exact iter_closed hS hx k

/-- A repeated iterate makes the orbit finite. -/
theorem fin_of_repeat {m i j : ℕ} (hij : i < j) (h : T^[i] m = T^[j] m) : (orbit m).Finite := by
  refine ((Finset.range j).image (fun k => T^[k] m)).finite_toSet.subset ?_
  refine orbit_sub_closed ?_ ?_
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    by_cases hk' : k + 1 < j
    · exact ⟨k + 1, hk', by rw [Function.iterate_succ_apply']⟩
    · have : j = k + 1 := by omega
      subst this
      exact ⟨i, hij, by rw [h, Function.iterate_succ_apply']⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    exact ⟨0, by omega, rfl⟩

/-- The points of `S` with two distinct preimages in `S`. -/
def merge (S : Set ℕ) : Set ℕ := {x | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ T u = x ∧ T v = x}

theorem merge_orbit (m : ℕ) : (merge (orbit m)).Finite := by
  by_cases hf : (orbit m).Finite
  · refine (hf.image T).subset ?_
    rintro x ⟨u, hu, -, -, -, h, -⟩
    exact ⟨u, hu, h⟩
  · convert Set.finite_empty (α := ℕ)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, h1, h2⟩
    have h : T^[i + 1] m = T^[j + 1] m := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h1.trans h2.symm
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact hf (fin_of_repeat (Nat.succ_lt_succ hl) h)
    · exact hne rfl
    · exact hf (fin_of_repeat (Nat.succ_lt_succ hl) h.symm)

/-- The places where an orbit enters a forward closed set from outside: at most one. -/
theorem enter {S : Set ℕ} (hS : ∀ x ∈ S, T x ∈ S) (m : ℕ) :
    {x | ∃ v ∈ orbit m, v ∉ S ∧ T v = x ∧ x ∈ S}.Finite := by
  apply Set.Subsingleton.finite
  have key : ∀ i j : ℕ, i < j → T (T^[i] m) ∈ S → T^[j] m ∈ S := by
    intro i j hij h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have := iter_closed hS h d
    rwa [← Function.iterate_succ_apply' T i m, ← Function.iterate_add_apply,
      show d + i.succ = i + d + 1 by omega] at this
  rintro _ ⟨_, ⟨i, rfl⟩, hi, rfl, hi'⟩ _ ⟨_, ⟨j, rfl⟩, hj, rfl, hj'⟩
  rcases lt_trichotomy i j with hl | rfl | hl
  · exact absurd (key i j hl hi') hj
  · rfl
  · exact absurd (key j i hl hj') hi

theorem step_closed (n : ℕ) : ∀ x ∈ A n, T x ∈ A n := fun x hx =>
  closed n x hx (step_mem (self_mem x))

theorem merge_A (n : ℕ) : (merge (A n)).Finite := by
  induction n with
  | zero =>
    convert Set.finite_empty (α := ℕ)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨u, hu, -⟩
    simp [A] at hu
  | succ n ih =>
    refine ((ih.union (merge_orbit (sInf (A n)ᶜ))).union
      (enter (step_closed n) (sInf (A n)ᶜ))).subset ?_
    rintro x ⟨u, hu, v, hv, hne, h1, h2⟩
    simp only [A, Set.mem_union] at hu hv
    by_cases hu' : u ∈ A n
    · by_cases hv' : v ∈ A n
      · exact Or.inl (Or.inl ⟨u, hu', v, hv', hne, h1, h2⟩)
      · exact Or.inr ⟨v, hv.resolve_left hv', hv', h2, h1 ▸ step_closed n u hu'⟩
    · by_cases hv' : v ∈ A n
      · exact Or.inr ⟨u, hu.resolve_left hu', hu', h1, h2 ▸ step_closed n v hv'⟩
      · exact Or.inl (Or.inr ⟨u, hu.resolve_left hu', v, hv.resolve_left hv', hne, h1, h2⟩)

/-- No `A n` contains all large numbers. -/
theorem not_cofinite (n N : ℕ) (h : ∀ x, N ≤ x → x ∈ A n) : False := by
  have hinf : (Set.range (fun k : ℕ => 6 * (N + k) + 4)).Infinite :=
    Set.infinite_range_of_injective (fun i j hij => by
      have h' : 6 * (N + i) + 4 = 6 * (N + j) + 4 := hij
      omega)
  refine hinf ((merge_A n).subset ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨2 * (N + k) + 1, h _ (by omega), 2 * (6 * (N + k) + 4), h _ (by omega), by omega, ?_, ?_⟩
  · simp only [T]; rw [if_neg (by omega)]; omega
  · simp only [T]; rw [if_pos (by omega)]; omega

theorem gaps_inf (n : ℕ) (hA : (A n).Infinite) : (gaps n).Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := hf.bddAbove
  obtain ⟨x0, hx0, hlt⟩ := hA.exists_gt B
  refine not_cofinite n x0 ?_
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => exact hx0
  | succ x hx ih =>
    by_contra hc
    obtain ⟨y, hy, hxy⟩ := hA.exists_gt x
    have := hB (show x ∈ gaps n from ⟨ih, hc, y, hy, hxy⟩)
    omega

theorem orbit_eq {S : Set ℕ} (hS : ∀ x ∈ S, T x ∈ S) {m : ℕ} (hm : m ∈ S)
    (h : ∀ x ∈ S, x ∈ orbit m) : orbit m = S :=
  (orbit_sub_closed hS hm).antisymm h

theorem A1 : A 1 = {0} := by
  have h0 : sInf (∅ : Set ℕ)ᶜ = 0 := by simp
  show (∅ : Set ℕ) ∪ orbit (sInf (∅ : Set ℕ)ᶜ) = {0}
  rw [h0, Set.empty_union]
  refine orbit_eq ?_ rfl ?_
  · rintro x rfl; rfl
  · rintro x rfl; exact self_mem 0

theorem A2 : A 2 = {0, 1, 2, 4} := by
  have h0 : sInf ({0} : Set ℕ)ᶜ = 1 := by
    refine IsLeast.csInf_eq ⟨by simp, ?_⟩
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx; omega
  show A 1 ∪ orbit (sInf (A 1)ᶜ) = _
  rw [A1, h0, orbit_eq (S := {1, 2, 4}) ?_ (by simp) ?_]
  · ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega
  · rintro x (rfl | rfl | rfl) <;> simp [T]
  · rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

theorem A3 : A 3 = {0, 1, 2, 3, 4, 5, 8, 10, 16} := by
  have h0 : sInf ({0, 1, 2, 4} : Set ℕ)ᶜ = 3 := by
    refine IsLeast.csInf_eq ⟨by simp, ?_⟩
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx; omega
  show A 2 ∪ orbit (sInf (A 2)ᶜ) = _
  rw [A2, h0, orbit_eq (S := {1, 2, 3, 4, 5, 8, 10, 16}) ?_ (by simp) ?_]
  · ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [T]
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

theorem a3 : a 3 = 3 := by
  have h : gaps 3 = (({5, 8, 10} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [gaps, A3, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, y, h3, h4⟩; omega
    · intro h
      exact ⟨by omega, by omega, 16, by simp, by omega⟩
  rw [a, h, Set.ncard_coe_finset]; rfl

end A336992Proof

open OMA.S_oeis_a336992_c2 A336992Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a336992_c2.main := by
  refine ⟨iio, ⟨?_, ?_⟩, a3⟩
  · intro h m
    by_contra hm
    exact gaps_inf (m + 1) (fun hf => hm (hf.subset
      (closed (m + 1) m (iio (m + 1) (Set.mem_Iio.mpr (Nat.lt_succ_self m)))))) (h (m + 1))
  · intro h n
    have hA : (A n).Finite := by
      induction n with
      | zero => simp [A]
      | succ n ih => exact ih.union (h _)
    exact hA.subset fun x hx => hx.1
