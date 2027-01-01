import OMAStatements.S_arxiv_1805_02126_c2
import Mathlib


namespace SumOdd

open OMA.S_arxiv_1805_02126_c2

lemma mem {N m : ℕ} {n : Fin (m + 1) → ℕ} : n ∈ T N m ↔ ∑ i, n i = N ∧ ∀ i, Odd (n i) := by
  simp [T]

lemma two {N m : ℕ} {n : Fin (m + 1) → ℕ} (h : n ∈ T N m) (i j : Fin (m + 1)) (hij : i ≠ j) :
    n i + n j + m ≤ N + 1 := by
  obtain ⟨h1, h2⟩ := mem.1 h
  have h3 : ∑ l, (n l - 1) + (m + 1) = N := by
    have h5 : ∑ l, n l = ∑ l, ((n l - 1) + 1) :=
      Finset.sum_congr rfl fun l _ => (Nat.sub_add_cancel (h2 l).pos).symm
    rw [← h1, h5, Finset.sum_add_distrib]; simp
  have h4 : ∑ l ∈ ({i, j} : Finset (Fin (m + 1))), (n l - 1) ≤ ∑ l, (n l - 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hij] at h4
  have := (h2 i).pos
  have := (h2 j).pos
  omega

/-- the cyclic shift `(1, n_2, ..., n_r) ↦ (n_2, ..., n_r, 1)` -/
def sh {m : ℕ} (n : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun j : Fin m => n j.succ) 1

lemma sh_mem {N m : ℕ} {n : Fin (m + 1) → ℕ} (h : n ∈ T N m) (h0 : n 0 = 1) : sh n ∈ T N m := by
  obtain ⟨h1, h2⟩ := mem.1 h
  refine mem.2 ⟨?_, fun i => ?_⟩
  · rw [Fin.sum_univ_castSucc]; rw [Fin.sum_univ_succ, h0] at h1
    simp only [sh, Fin.snoc_castSucc, Fin.snoc_last]; omega
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [sh]
    · simp only [sh, Fin.snoc_castSucc]; exact h2 _

lemma sh_iff {m : ℕ} (k n : Fin (m + 1) → ℕ) :
    ((∀ j : Fin m, k j.castSucc = n j.succ) ∧ k (Fin.last m) = 1) ↔ k = sh n := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [sh, h2]
    · simp [sh, h1]
  · rintro rfl; simp [sh]

/-- `y` is a left kernel vector, extended by any values outside `T`. -/
def Ker (N m : ℕ) (y : (Fin (m + 1) → ℕ) → ℚ) : Prop := ∀ n ∈ T N m, ∑ k ∈ T N m, y k * e k n = 0

lemma ker_shift {N m : ℕ} {y : (Fin (m + 1) → ℕ) → ℚ} (hy : Ker N m y) {n : Fin (m + 1) → ℕ} (h : n ∈ T N m)
    (h0 : n 0 = 1) : y n = 1 / 2 * y (sh n) := by
  have := hy n h
  have e1 : ∀ k ∈ T N m, y k * e k n = -(if k = n then y k else 0) + 1 / 2 * (if k = sh n then y k else 0) := by
    intro k _
    simp only [e, h0, if_true, sh_iff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' , Finset.sum_ite_eq', if_pos h, if_pos (sh_mem h h0)] at this
  linarith

/-- If all binomial terms vanish against `y`, then `y n = 0`. -/
lemma ker_big {N m : ℕ} {y : (Fin (m + 1) → ℕ) → ℚ} (hy : Ker N m y) {n : Fin (m + 1) → ℕ} (h : n ∈ T N m)
    (h0 : n 0 ≠ 1)
    (hz : ∀ k ∈ T N m, ∀ i : Fin m, (∀ j : Fin m, j < i → k j.castSucc = n j.succ) →
      (∀ j : Fin (m + 1), i.succ < j → k j = n j) →
      y k = 0 ∨ (n 0 - 1).choose (k i.succ - 1) = (n 0 - 1).choose (k i.castSucc - 1)) : y n = 0 := by
  have := hy n h
  have e1 : ∀ k ∈ T N m, y k * e k n = (2 ^ (n 0 - 1) - 1 / 2) * (if k = n then y k else 0) := by
    intro k hk
    have e2 : y k * ∑ i : Fin m, (((n 0 - 1).choose (k i.succ - 1) : ℚ) - ((n 0 - 1).choose (k i.castSucc - 1) : ℚ)) *
        (if (∀ j : Fin m, j < i → k j.castSucc = n j.succ) ∧ (∀ j : Fin (m + 1), i.succ < j → k j = n j) then 1 else 0)
          = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hc
      · rcases hz k hk i hc.1 hc.2 with h1 | h1
        · rw [h1, zero_mul]
        · rw [h1]; ring
      · ring
    simp only [e, h0, if_false]
    rw [mul_add, mul_left_comm (y k) (1 / 2), e2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos h] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · have : (1 : ℚ) ≤ 2 ^ (n 0 - 1) := one_le_pow₀ (by norm_num)
    linarith
  · exact h1

/-- sum rule: if `k` and `n` satisfy the delta condition at `i` then `k_i + k_{i+1} = n_1 + n_{i+1}`. -/
lemma pairsum {N m : ℕ} {k n : Fin (m + 1) → ℕ} (hk : k ∈ T N m) (hn : n ∈ T N m) (i : Fin m)
    (h1 : ∀ j : Fin m, j < i → k j.castSucc = n j.succ) (h2 : ∀ j : Fin (m + 1), i.succ < j → k j = n j) :
    k i.castSucc + k i.succ = n 0 + n i.succ := by
  have s1 := (mem.1 hk).1
  have s2 := (mem.1 hn).1
  rw [Fin.sum_univ_castSucc] at s1
  rw [Fin.sum_univ_succ] at s2
  have t1 : ∑ j : Fin (m + 1), k j = ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc), k j
      + (k i.castSucc + k i.succ) + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j), k j := by
    rw [← Finset.sum_pair (Fin.castSucc_lt_succ).ne, ← Finset.sum_union, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff]; omega
    · rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff] at hj ⊢; omega
    · rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff] at hj ⊢; omega
  have t2 : ∑ j : Fin (m + 1), n j = n 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), n j.succ
      + n i.succ + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j), n j := by
    have a1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), n j.succ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => 0 < j ∧ j < i.succ), n j := by
      refine Finset.sum_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro a _ b _ h; exact Fin.succ_injective _ h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hb.1.ne'
        exact ⟨c, by simpa using hb.2, rfl⟩
      · intros; rfl
    rw [a1, ← Finset.sum_singleton n 0, ← Finset.sum_union, ← Finset.sum_singleton n i.succ, ← Finset.sum_union,
      ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff]; omega
    · rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff] at hj ⊢; omega
    · rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff] at hj ⊢; omega
    · rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, iff_true, true_iff] at hj ⊢; omega
  have t3 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc), k j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), n j.succ := by
    symm
    refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro a _ b _ h; exact Fin.castSucc_injective _ h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb' : b.val < m := by have := i.isLt; have hb2 : b.val < i.val := hb; omega
      exact ⟨⟨b.val, hb'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩
    · intro j hj; exact (h1 j (by simpa using hj)).symm
  have t4 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j), k j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j), n j :=
    Finset.sum_congr rfl fun j hj => h2 j (by simpa using hj)
  have s1' := (mem.1 hk).1
  have s2' := (mem.1 hn).1
  omega

lemma walk {N m : ℕ} {y : (Fin (m + 1) → ℕ) → ℚ} (hy : Ker N m y) (v : ℕ)
    (h : ∀ n ∈ T N m, v ≤ n 0 → y n = 0) :
    ∀ p : ℕ, ∀ hp : p < m + 1, ∀ n ∈ T N m, v ≤ n ⟨p, hp⟩ → (∀ j : Fin (m + 1), j.val < p → n j = 1) → y n = 0 := by
  intro p
  induction p with
  | zero => intro hp n hn h1 _; exact h n hn h1
  | succ p ih =>
    intro hp n hn h1 h2
    have h0 : n 0 = 1 := h2 0 (by simp)
    rw [ker_shift hy hn h0, ih (by omega) (sh n) (sh_mem hn h0), mul_zero]
    · have : (⟨p, by omega⟩ : Fin (m + 1)) = (⟨p, by omega⟩ : Fin m).castSucc := rfl
      rw [this]; simp only [sh, Fin.snoc_castSucc]; exact h1
    · intro j hj
      have : j = (⟨j.val, by omega⟩ : Fin m).castSucc := rfl
      rw [this]; simp only [sh, Fin.snoc_castSucc]; exact h2 _ (by simpa using hj)

lemma sym {a b c : ℕ} (h : b + c = a) : a.choose b = a.choose c := by
  subst h; exact Nat.choose_symm_add

lemma odd3 {a : ℕ} (h : Odd a) (h1 : a ≠ 1) : 3 ≤ a := by obtain ⟨c, rfl⟩ := h; omega

lemma kernel {N m : ℕ} (hN : N = (m + 1) + 2 ∨ N = (m + 1) + 4) {y : (Fin (m + 1) → ℕ) → ℚ} (hy : Ker N m y) :
    ∀ n ∈ T N m, y n = 0 := by
  -- leading entry at least 5
  have five : ∀ n ∈ T N m, 5 ≤ n 0 → y n = 0 := by
    intro n hn h5
    refine ker_big hy hn (by omega) fun k hk i h1 h2 => Or.inr ?_
    have hp := pairsum hk hn i h1 h2
    have ht := two hn 0 i.succ (Fin.succ_ne_zero i).symm
    have o1 := ((mem.1 hn).2 i.succ).pos
    have o2 := ((mem.1 hk).2 i.succ).pos
    have o3 := ((mem.1 hk).2 i.castSucc).pos
    exact sym (by omega)
  have five' : ∀ n ∈ T N m, ∀ p, 5 ≤ n p → y n = 0 := by
    intro n hn p hp
    refine walk hy 5 five p.val p.isLt n hn hp fun j hj => ?_
    have := two hn p j (by rintro rfl; exact lt_irrefl _ hj)
    have := ((mem.1 hn).2 j).pos
    omega
  have three : ∀ n ∈ T N m, 3 ≤ n 0 → y n = 0 := by
    intro n hn h3
    refine ker_big hy hn (by omega) fun k hk i h1 h2 => ?_
    have hp := pairsum hk hn i h1 h2
    have ht := two hn 0 i.succ (Fin.succ_ne_zero i).symm
    have o1 := ((mem.1 hn).2 i.succ).pos
    have o2 := (mem.1 hk).2 i.succ
    have o3 := (mem.1 hk).2 i.castSucc
    by_cases c1 : 5 ≤ k i.succ
    · exact Or.inl (five' k hk _ c1)
    by_cases c2 : 5 ≤ k i.castSucc
    · exact Or.inl (five' k hk _ c2)
    right
    obtain ⟨a, ha⟩ := o2
    obtain ⟨b, hb⟩ := o3
    obtain ⟨c, hc⟩ := (mem.1 hn).2 i.succ
    obtain ⟨d, hd⟩ := (mem.1 hn).2 0
    by_cases c3 : n i.succ = 1
    · exact sym (by omega)
    · have : k i.succ = k i.castSucc := by omega
      rw [this]
  intro n hn
  have hex : ∃ p : ℕ, ∃ hp : p < m + 1, n ⟨p, hp⟩ ≠ 1 := by
    by_contra hc
    push Not at hc
    have h1 := (mem.1 hn).1
    rw [Finset.sum_congr rfl (fun i _ => hc i.val i.isLt)] at h1
    simp at h1; omega
  classical
  obtain ⟨hp, hp1⟩ := Nat.find_spec hex
  refine walk hy 3 three (Nat.find hex) hp n hn (odd3 ((mem.1 hn).2 _) hp1) fun j hj => ?_
  have := Nat.find_min hex hj
  push Not at this
  exact this j.isLt

end SumOdd

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126_c2.main := by
  intro N m hN
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hv0
  let y : (Fin (m + 1) → ℕ) → ℚ := fun k => if h : k ∈ OMA.S_arxiv_1805_02126_c2.T N m then v ⟨k, h⟩ else 0
  have hy : SumOdd.Ker N m y := by
    intro n hn
    have := congrFun hv ⟨n, hn⟩
    simp only [Matrix.vecMul, dotProduct, OMA.S_arxiv_1805_02126_c2.E, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun k _ => by simp [y]
  funext n
  have := SumOdd.kernel hN hy n.1 n.2
  simpa [y] using this
