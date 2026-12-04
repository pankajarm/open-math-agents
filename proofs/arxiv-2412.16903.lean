import OMAStatements.S_arxiv_2412_16903
import Mathlib

namespace OMA.W274

open OMA.S_arxiv_2412_16903

abbrev R := ℕ+ →₀ ℤ

theorem mul_zero_l (S : Set ℕ) (v : R) : mul S 0 v = 0 := by simp [mul]

theorem mul_zero_r (S : Set ℕ) (u : R) : mul S u 0 = 0 := by simp [mul]

theorem mul_add_l (S : Set ℕ) (u u' v : R) : mul S (u + u') v = mul S u v + mul S u' v := by
  unfold mul
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a a'
    rw [← Finsupp.sum_add]
    congr 1
    funext t b
    rw [add_mul, add_smul]

theorem mul_add_r (S : Set ℕ) (u v v' : R) : mul S u (v + v') = mul S u v + mul S u v' := by
  unfold mul
  rw [← Finsupp.sum_add]
  congr 1
  funext s a
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t b b'
    rw [mul_add, add_smul]

theorem mul_single (S : Set ℕ) (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  simp [mul, Finsupp.sum_single_index]

noncomputable def mulL (S : Set ℕ) (v : R) : R →+ R where
  toFun u := mul S u v
  map_zero' := mul_zero_l S v
  map_add' u u' := mul_add_l S u u' v

noncomputable def mulR (S : Set ℕ) (u : R) : R →+ R where
  toFun v := mul S u v
  map_zero' := mul_zero_r S u
  map_add' v v' := mul_add_r S u v v'

theorem mul_smul_l (S : Set ℕ) (a : ℤ) (u v : R) : mul S (a • u) v = a • mul S u v :=
  (mulL S v).map_zsmul a u

theorem mul_smul_r (S : Set ℕ) (a : ℤ) (u v : R) : mul S u (a • v) = a • mul S u v :=
  (mulR S u).map_zsmul a v

theorem mul_nsmul_l (S : Set ℕ) (a : ℕ) (u v : R) : mul S (a • u) v = a • mul S u v :=
  (mulL S v).map_nsmul a u

theorem mul_nsmul_r (S : Set ℕ) (a : ℕ) (u v : R) : mul S u (a • v) = a • mul S u v :=
  (mulR S u).map_nsmul a v

theorem bp_comm (S : Set ℕ) (s t : ℕ+) : bp S s t = bp S t s := by
  unfold bp
  by_cases h : (s : ℕ) = t
  · have : s = t := PNat.coe_injective h
    subst this; rfl
  · rw [if_neg h, if_neg (Ne.symm h), min_comm]

theorem mul_comm' (S : Set ℕ) (u v : R) : mul S u v = mul S v u := by
  unfold mul
  rw [Finsupp.sum_comm]
  congr 1; funext t b; congr 1; funext s a
  rw [mul_comm, bp_comm]

theorem e_eq (s : ℕ+) : Finsupp.single s (1 : ℤ) = x (s : ℕ) := by
  simp [x]

theorem mul_e (S : Set ℕ) (s t : ℕ+) :
    mul S (Finsupp.single s 1) (Finsupp.single t 1) = bp S s t := by
  rw [mul_single]; simp

/-- the square of a basis element, indexed by a natural number -/
noncomputable def sq (S : Set ℕ) (n : ℕ) : R := by
  classical
  exact if n ∈ S then x (n - 1) + x (n + 1) else 2 • x n

open Classical in
theorem bp_eq (S : Set ℕ) (s t : ℕ+) :
    bp S s t = if (s : ℕ) = t then sq S s else 2 • x (min (s : ℕ) t) := by
  unfold bp sq
  rfl

theorem x_zero : x 0 = 0 := by simp [x]

theorem x_pos (n : ℕ) (hn : 0 < n) : x n = Finsupp.single n.toPNat' 1 := by simp [x, hn]

theorem mul_x_e (S : Set ℕ) (n : ℕ) (c : ℕ+) (hn : 0 < n) :
    mul S (x n) (Finsupp.single c 1) =
      if n = (c : ℕ) then sq S n else 2 • x (min n (c : ℕ)) := by
  classical
  rw [x_pos n hn, mul_e, bp_eq, Nat.toPNat'_coe n, if_pos hn]

theorem x_apply (n : ℕ) (r : ℕ+) : x n r = if n = (r : ℕ) ∧ 0 < n then 1 else 0 := by
  unfold x
  by_cases hn : 0 < n
  · rw [if_pos hn, Finsupp.single_apply]
    by_cases h : n = (r : ℕ)
    · have : n.toPNat' = r := by
        apply PNat.coe_injective; rw [Nat.toPNat'_coe n, if_pos hn]; exact h
      simp [this, h, hn]
    · have : n.toPNat' ≠ r := by
        intro h'; apply h; rw [← h', Nat.toPNat'_coe n, if_pos hn]
      simp [this, h]
  · simp [hn]

theorem mul_x_e' (S : Set ℕ) (n : ℕ) (c : ℕ+) :
    mul S (x n) (Finsupp.single c 1) =
      if n = 0 then 0 else if n = (c : ℕ) then sq S n else 2 • x (min n (c : ℕ)) := by
  by_cases hn : n = 0
  · subst hn; rw [x_zero, mul_zero_l]; simp
  · rw [if_neg hn, mul_x_e S n c (Nat.pos_of_ne_zero hn)]

theorem sq_in (S : Set ℕ) (n : ℕ) (h : n ∈ S) : sq S n = x (n - 1) + x (n + 1) := by
  unfold sq; simp [h]

theorem sq_out (S : Set ℕ) (n : ℕ) (h : n ∉ S) : sq S n = 2 • x n := by
  unfold sq; simp [h]

theorem lemC (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (a c : ℕ+) (hac : (a : ℕ) ≠ c) :
    mul S (sq S a) (Finsupp.single c 1) = mul S (Finsupp.single a 1) (bp S a c) := by
  classical
  have hA : 0 < (a : ℕ) := a.pos
  have hC : 0 < (c : ℕ) := c.pos
  rw [bp_eq, if_neg hac, mul_nsmul_r, mul_comm' S (Finsupp.single a 1), mul_x_e', if_neg (by omega)]
  by_cases hAS : (a : ℕ) ∈ S
  · have s0 := sq_in S _ hAS
    have s1 : sq S ((a : ℕ) - 1) = 2 • x ((a : ℕ) - 1) := by
      apply sq_out
      intro h
      have := hS _ h
      rw [Nat.sub_add_cancel hA] at this
      exact this hAS
    have s2 : sq S ((a : ℕ) + 1) = 2 • x ((a : ℕ) + 1) := sq_out S _ (hS _ hAS)
    rw [s0, mul_add_l, mul_x_e', mul_x_e', s1, s2]
    rcases lt_or_gt_of_ne hac with h | h
    · rw [min_eq_left h.le, if_pos rfl, s0]
      ext r
      simp only [min_def]
      split_ifs <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, Finsupp.coe_zero,
        Pi.zero_apply, nsmul_eq_mul] <;> split_ifs <;> first | contradiction | omega
    · rw [min_eq_right h.le, if_neg (by omega)]
      ext r
      simp only [min_def]
      split_ifs <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, Finsupp.coe_zero,
        Pi.zero_apply, nsmul_eq_mul] <;> split_ifs <;> first | contradiction | omega
  · have s0 := sq_out S _ hAS
    rw [s0, mul_nsmul_l, mul_x_e', if_neg (by omega), if_neg hac]
    rcases lt_or_gt_of_ne hac with h | h
    · rw [min_eq_left h.le, if_pos rfl, s0]
    · rw [min_eq_right h.le, if_neg (by omega), min_eq_left h.le]

theorem assoc_e (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t r : ℕ+) :
    mul S (mul S (Finsupp.single s 1) (Finsupp.single t 1)) (Finsupp.single r 1) =
      mul S (Finsupp.single s 1) (mul S (Finsupp.single t 1) (Finsupp.single r 1)) := by
  classical
  by_cases hst : s = t <;> by_cases htr : t = r <;> by_cases hsr : s = r
  · subst hst; subst htr
    exact mul_comm' _ _ _
  · subst hst; subst htr; exact absurd rfl hsr
  · subst hst; subst hsr; exact absurd rfl htr
  · subst hst
    rw [mul_e, mul_e, bp_eq, if_pos rfl]
    exact lemC S hS s r (fun h => htr (PNat.coe_injective h))
  · subst htr; subst hsr; exact absurd rfl hst
  · subst htr
    rw [mul_e, mul_e, mul_comm' S (bp S s t), bp_comm S s t]
    rw [mul_comm' S (Finsupp.single s 1), ← mul_e S t t, ← mul_e S t s]
    rw [mul_e S t t, bp_eq, if_pos rfl, mul_e]
    exact (lemC S hS t s (fun h => hst (PNat.coe_injective h).symm)).symm
  · subst hsr
    rw [mul_e, mul_e, mul_comm' S (bp S s t), bp_comm S s t]
  · have h1 : (s : ℕ) ≠ t := fun h => hst (PNat.coe_injective h)
    have h2 : (t : ℕ) ≠ r := fun h => htr (PNat.coe_injective h)
    have h3 : (s : ℕ) ≠ r := fun h => hsr (PNat.coe_injective h)
    rw [mul_e, mul_e, bp_eq, if_neg h1, bp_eq, if_neg h2, mul_nsmul_l, mul_nsmul_r,
      mul_x_e', mul_comm' S (Finsupp.single s 1), mul_x_e']
    have := s.pos; have := t.pos; have := r.pos
    have hm1 : min (s : ℕ) t ≠ r := by omega
    have hm2 : min (t : ℕ) r ≠ s := by omega
    rw [if_neg (by omega), if_neg hm1, if_neg (by omega), if_neg hm2]
    congr 2
    congr 1
    omega

theorem assoc (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : R) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [mul_zero_l]
  | add u u' hu hu' => rw [mul_add_l, mul_add_l, mul_add_l, hu, hu']
  | single s a =>
    rw [← Finsupp.smul_single_one s a]
    simp only [mul_smul_l]
    congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp only [mul_zero_l, mul_zero_r]
    | add v v' hv hv' => rw [mul_add_r, mul_add_l, mul_add_l, mul_add_r, hv, hv']
    | single t b =>
      rw [← Finsupp.smul_single_one t b]
      simp only [mul_smul_l, mul_smul_r]
      congr 1
      induction w using Finsupp.induction_linear with
      | zero => simp only [mul_zero_r]
      | add w w' hw hw' => rw [mul_add_r, mul_add_r, mul_add_r, hw, hw']
      | single r c =>
        rw [← Finsupp.smul_single_one r c]
        simp only [mul_smul_r]
        rw [assoc_e S hS]

theorem f_add (u v : R) : f (u + v) = f u + f v := by
  unfold f
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a b; ring

theorem f_x (n : ℕ) : f (x n) = n := by
  by_cases hn : 0 < n
  · rw [x_pos n hn]
    unfold f
    rw [Finsupp.sum_single_index (by simp)]
    have := Nat.toPNat'_coe n
    rw [if_pos hn] at this
    simp [this]
  · have : n = 0 := by omega
    subst this
    simp [x_zero, f]

theorem f_two (u : R) : f (2 • u) = 2 * f u := by
  rw [two_nsmul, f_add]; ring

end OMA.W274

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  classical
  intro S hS
  refine ⟨OMA.W274.assoc S hS, OMA.W274.mul_comm' S, ?_, ?_, ?_⟩
  · intro s t r
    rw [OMA.W274.mul_e, OMA.W274.bp_eq]
    unfold OMA.W274.sq
    split_ifs <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, OMA.W274.x_apply,
      nsmul_eq_mul] <;> split_ifs <;> omega
  · rw [OMA.W274.mul_e, OMA.W274.bp_eq, if_neg (by decide)]
    simp [OMA.S_arxiv_2412_16903.x]
    rfl
  · intro s t
    rw [OMA.W274.mul_e, OMA.W274.bp_eq]
    have hs := s.pos
    split_ifs with h
    · unfold OMA.W274.sq
      split_ifs
      · rw [OMA.W274.f_add, OMA.W274.f_x, OMA.W274.f_x]
        have : (s : ℤ) = (t : ℤ) := by exact_mod_cast h
        rw [← this]
        push_cast [Nat.cast_sub (show 1 ≤ (s : ℕ) from hs)]
        simp
        ring
      · rw [OMA.W274.f_two, OMA.W274.f_x]
        have : (s : ℤ) = (t : ℤ) := by exact_mod_cast h
        rw [← this]
        simp
    · rw [OMA.W274.f_two, OMA.W274.f_x]
      push_cast
      rfl
