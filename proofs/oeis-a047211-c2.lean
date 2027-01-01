import OMAStatements.S_oeis_a047211_c2
import Mathlib

namespace PfA047211
open OMA.S_oeis_a047211_c2

lemma row (v : ℕ → ℚ) (n i : ℕ) (hi : i < n) :
    ∑ j ∈ Finset.range n, (if n ≤ i + j + 1 ∨ i + j + 3 = n then (1:ℚ) else 0) * v j
      = (∑ j ∈ Finset.range n, v j) - (∑ j ∈ Finset.range (n-1-i), v j)
        + if i + 3 ≤ n then v (n-3-i) else 0 := by
  have h1 : ∀ j ∈ Finset.range n, (if n ≤ i + j + 1 ∨ i + j + 3 = n then (1:ℚ) else 0) * v j
      = (v j - if j < n-1-i then v j else 0) + if j = n-3-i ∧ i + 3 ≤ n then v j else 0 := by
    intro j _
    by_cases a : n ≤ i + j + 1
    · rw [if_pos (Or.inl a), if_neg (by omega), if_neg (by omega)]; ring
    · by_cases b : i + j + 3 = n
      · rw [if_pos (Or.inr b), if_pos (by omega), if_pos (by omega)]; ring
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
  have h2 : (Finset.range n).filter (fun j => j < n-1-i) = Finset.range (n-1-i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h2]
  congr 1
  by_cases c : i + 3 ≤ n
  · simp only [c, and_true, if_true]
    rw [Finset.sum_ite_eq' (Finset.range n) (n-3-i) v, if_pos (Finset.mem_range.2 (by omega))]
  · simp [c]

lemma key (W T : ℕ → ℤ) (e c : ℤ) (r : ℕ) (hT0 : T 0 = 0)
    (hT : ∀ b < 10, T ((b+1)%10) = T b + W b)
    (h1 : ∀ b < 10, T r + c - T ((r+19-b)%10) + W ((r+17-b)%10) = e * W b)
    (h2 : T r + c = e * (W ((r+9)%10) + c))
    (h3 : T r + c - T 1 = e * W ((r+8)%10)) (hr : r < 10) (hW : W 0 ≠ 0) (hWc : r = 1 → W 0 + c ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (hnr : n % 10 = r) : (M n).charpoly.IsRoot (e : ℚ) := by
  let v : ℕ → ℚ := fun i => (W (i%10) : ℚ) + if i = n - 1 then (c:ℚ) else 0
  have hS : ∀ k, ∑ j ∈ Finset.range k, (W (j%10) : ℚ) = T (k%10) := by
    intro k
    induction k with
    | zero => simp [hT0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have := hT (k%10) (Nat.mod_lt _ (by norm_num))
      rw [show (k+1)%10 = (k%10+1)%10 by omega, this]; push_cast; ring
  have hv1 : ∀ k, k < n → ∑ j ∈ Finset.range k, v j = T (k%10) := by
    intro k hk
    rw [← hS k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp only [v]; rw [if_neg (by omega), add_zero]
  have hv2 : ∑ j ∈ Finset.range n, v j = T r + c := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [Finset.sum_range_succ, hv1 m (by omega), ← hnr, ← hS (m+1), Finset.sum_range_succ, hS m]
    simp only [v, Nat.add_sub_cancel, if_true]; ring
  have hmain : ∀ i, i < n → ∑ j ∈ Finset.range n,
      (if n ≤ i + j + 1 ∨ i + j + 3 = n then (1:ℚ) else 0) * v j = e * v i := by
    intro i hi
    rw [row v n i hi, hv2, hv1 (n-1-i) (by omega)]
    by_cases c1 : i + 3 ≤ n
    · rw [if_pos c1]
      have hv3 : v (n-3-i) = W ((n-3-i)%10) := by simp only [v]; rw [if_neg (by omega), add_zero]
      have hv4 : v i = W (i%10) := by simp only [v]; rw [if_neg (by omega), add_zero]
      have := h1 (i%10) (Nat.mod_lt _ (by norm_num))
      rw [hv3, hv4, show (n-1-i)%10 = (r+19-i%10)%10 by omega, show (n-3-i)%10 = (r+17-i%10)%10 by omega]
      exact_mod_cast this
    · rw [if_neg c1, add_zero]
      by_cases c2 : i = n - 1
      · have hv4 : v i = W ((r+9)%10) + c := by
          simp only [v]; rw [if_pos c2, show i%10 = (r+9)%10 by omega]
        rw [hv4, show (n-1-i)%10 = 0 by omega, hT0]
        push_cast; rw [sub_zero]; exact_mod_cast h2
      · have hv4 : v i = W ((r+8)%10) := by
          simp only [v]; rw [if_neg c2, show i%10 = (r+8)%10 by omega, add_zero]
        rw [hv4, show (n-1-i)%10 = 1 by omega]; exact_mod_cast h3
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨fun i => v i, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [v, Pi.zero_apply, Nat.zero_mod] at h0
    split_ifs at h0
    · exact hWc (by omega) (by exact_mod_cast h0)
    · rw [add_zero] at h0; exact hW (by exact_mod_cast h0)
  · rw [Matrix.sub_mulVec]
    funext i
    have := hmain i i.2
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if n ≤ (i:ℕ) + j + 1 ∨ (i:ℕ) + j + 3 = n then (1:ℚ) else 0) * v j) n] at this
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [sub_eq_zero, ← this]; rfl

def tab (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

def W1 := tab [1,1,0,0,0,-1,-1,0,0,0]
def T1 := tab [0,1,2,2,2,2,1,0,0,0]
def W3 := tab [1,-1,-1,1,0,-1,1,1,-1,0]
def T3 := tab [0,1,0,-1,0,0,-1,0,1,0]
def W0 := tab [2,0,-1,1,0,-2,0,1,-1,0]
def T0 := tab [0,2,2,1,2,2,0,0,1,0]

lemma roots (n : ℕ) (hn : 1 ≤ n) :
      ((n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3) → (M n).charpoly.IsRoot 1) ∧
      ((n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 8) → (M n).charpoly.IsRoot (-1)) := by
  constructor
  · rintro (h | h | h)
    · simpa using key W0 T0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h
    · simpa using key W1 T1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h
    · simpa using key W3 T3 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h
  · rintro (h | h | h)
    · simpa using key W0 T0 (-1) (-1) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h
    · simpa using key W1 T1 (-1) 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h
    · simpa using key W3 T3 (-1) (-1) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn h

lemma noroot (n : ℕ) (hn : 2 ≤ n) (hirr : Irreducible (M n).charpoly) (q : ℚ) : ¬ (M n).charpoly.IsRoot q := by
  intro h
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr h
  rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at h1
  have : n = 1 := by exact_mod_cast h1
  omega

lemma two : Irreducible (M 2).charpoly := by
  have hd : (M 2).charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [(Matrix.charpoly_monic (M 2)).irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  have h := (Polynomial.mem_roots'.1 hq).2
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two] at h
  simp [M] at h
  have h5 : IsSquare (5:ℚ) := ⟨2*q-1, by linarith⟩
  revert h5
  norm_num

end PfA047211

theorem OMA.solution : type_of% @OMA.S_oeis_a047211_c2.main := by
  refine ⟨fun n hn hirr => ?_, PfA047211.roots, Or.inl rfl, PfA047211.two⟩
  have h := PfA047211.roots n (by omega)
  have h1 := PfA047211.noroot n hn hirr 1
  have h2 := PfA047211.noroot n hn hirr (-1)
  show n % 5 = 2 ∨ n % 5 = 4
  by_contra hc
  by_cases c : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3
  · exact h1 (h.1 c)
  · exact h2 (h.2 (by omega))
