import OMAStatements.S_oeis_a308066_c2
import Mathlib

-- Problem: OEIS A308066, the number of triangles with perimeter n whose side lengths are even:
-- the entry's formula counts them, Barker's recurrence and g.f., and Howroyd's
-- a(n) = A005044(n/2) for even n, a(n) = 0 for odd n.
-- Statement: statements/oeis-a308066-c2.lean (declaration OMA.S_oeis_a308066_c2.main)
-- Credit: conjunct (i) is the merged parent proof by @ivillar (PR #24462), copied with its
-- lemmas placed in this namespace. Conjuncts (ii)-(iv) are new in this edition.
--
-- Proof of (ii)-(iv). The formula a(n) counts pairs (k, i), i.e. sorted triangles (k, i, n-i-k)
-- with even sides (ii). A sorted even-sided triangle (x, y, z) of perimeter n corresponds to
-- (p, q, r) = ((z-y)/2, (y-x)/2, (x+y-z)/2 - 1) with 8p + 4q + 6r + 6 = n. Writing c(n) for the
-- number of solutions of αp + βq + γr + δ = n, splitting off the solutions with p = 0 gives
-- c(n) = c'(n) + c(n - α), i.e. C(x)(1 - x^α) = C'(x); three such steps give
-- C(x)(1-x^α)(1-x^β)(1-x^γ) = x^δ. With (8,4,6,6) this is Barker's g.f. (iii); since
-- 8p + 4q + 6r + 6 is even, a(n) = 0 for odd n, and halving gives Alcuin's series (iv).

namespace A308066c2Proof

open OMA.S_oeis_a308066_c2 Finset PowerSeries

section parent

-- Group the triangles by their smallest side k. Shifting all sides up
-- by one flips parity and admits one new triangle for each formerly
-- degenerate triple of the right parity.
def triRow (p r k : ℕ) := ∑ u ∈ range ((r-k)/2+1-k),
  if k%2 = p ∧ (k+u)%2 = p ∧ (r-(k+u)-k)%2 = p ∧ r-(k+u)-k < k+u+k then 1 else 0

def T (p r : ℕ) := ∑ j ∈ range (r/3), triRow p r (1+j)

lemma shift (p q r k : ℕ) (hp : p+q = 1) (hk : 0 < k) :
    triRow p (r+3) (k+1) = triRow q r k +
      (if p = 1 ∧ k%2 = 0 ∧ r%4 = 0 ∧ 4*k ≤ r then 1 else 0) := by
  have e : (if p = 1 ∧ k%2 = 0 ∧ r%4 = 0 ∧ 4*k ≤ r then 1 else 0) =
      ∑ u ∈ range ((r-k)/2+1-k), if p = 1 ∧ k%2 = 0 ∧ r%4 = 0 ∧ r = 4*k+2*u then 1 else 0 := by
    rw [sum_eq_single (r/2-2*k)]
    · split_ifs <;> omega
    · intro b _ h; split_ifs <;> omega
    · rw [mem_range]; intro h; split_ifs <;> omega
  unfold triRow
  rw [show (r+3-(k+1))/2+1-(k+1) = (r-k)/2+1-k by omega, e, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> omega

lemma step3 (p q r : ℕ) (hp : p+q = 1) :
    T p (r+3) = T q r + (if p = 1 ∧ r%4 = 0 then r/8+1 else 0) := by
  have one : triRow p (r+3) 1 = if p = 1 ∧ r%4 = 0 then 1 else 0 := by
    unfold triRow
    rw [sum_eq_single (r/2)]
    · split_ifs <;> omega
    · intro b hb h; rw [mem_range] at hb; split_ifs <;> omega
    · rw [mem_range]; omega
  have h (m : ℕ) : (∑ j ∈ range m, triRow p (r+3) (1+(j+1))) =
      (∑ j ∈ range m, triRow q r (1+j)) + if p = 1 ∧ r%4 = 0 then min (m/2) (r/8) else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih, ← add_assoc 1 m, shift p q r _ hp (by omega)]
      split_ifs <;> omega
  unfold T
  rw [show (r+3)/3 = r/3+1 by omega, sum_range_succ', h, Nat.add_zero, one]
  split_ifs <;> omega

lemma a_eq (n : ℕ) : a n = T 0 n := by
  have conv (k x : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Icc k x, f i = ∑ j ∈ range (x+1-k), f (k+j) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  unfold a T
  rw [conv, Nat.add_sub_cancel]
  refine sum_congr rfl fun s _ => ?_
  unfold triRow
  rw [conv]

lemma step6 (r : ℕ) :
    a (r+6) = a r + if r%4 = 0 then r/8+1 else 0 := by
  rw [a_eq, a_eq, step3 0 1 (r+3) rfl, step3 1 0 r rfl]
  simp

theorem parent_main : ∀ n : ℕ, 18 < n →
    (a n : ℤ) = a (n - 4) + a (n - 6) + a (n - 8) - a (n - 10) - a (n - 12) - a (n - 14) +
      a (n - 18) := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+18 := ⟨n-18,by omega⟩
  have h := step6 m
  have h1 := step6 (m+4)
  have h2 := step6 (m+8)
  have h3 := step6 (m+12)
  norm_num [Nat.add_assoc, Nat.add_sub_assoc] at *
  split_ifs at * <;> omega

end parent

/-! ### (ii): the formula counts the even-sided triangles -/

theorem a_card (n : ℕ) : a n = (evenTriangles n).card := by
  rw [card_eq_sum_card_fiberwise (f := fun t => t.1) (t := Icc 1 (n / 3))]
  · unfold a
    refine sum_congr rfl fun k hk => ?_
    rw [sum_boole]
    simp only [Nat.cast_id]
    refine card_nbij' (fun i => (k, i, n - i - k)) (fun t => t.2.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Icc, coe_filter, Set.mem_ofPred_eq] at hi hk ⊢
      simp only [evenTriangles, mem_filter, mem_product, mem_range, Nat.even_iff, and_true]
      omega
    · intro t ht
      simp only [evenTriangles, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
        Set.mem_ofPred_eq] at ht ⊢
      simp only [mem_Icc]
      omega
    · intro i hi; rfl
    · intro t ht
      simp only [evenTriangles, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
        Set.mem_ofPred_eq] at ht
      obtain ⟨x, y, z⟩ := t
      simp only at ht ⊢
      ext <;> simp <;> omega
  · intro t ht
    simp only [evenTriangles, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
        Set.mem_ofPred_eq] at ht
    simp only [coe_Icc, Set.mem_Icc]
    omega

/-! ### counting solutions of a linear equation -/

def sol (α β γ δ n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter
    fun t => α * t.1 + β * t.2.1 + γ * t.2.2 + δ = n

def sol2 (β γ δ n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun t => β * t.1 + γ * t.2 + δ = n

def sol1 (γ δ n : ℕ) : Finset ℕ := (range (n + 1)).filter fun r => γ * r + δ = n

lemma sol_step (α β γ δ n : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (sol α β γ δ n).card =
      (sol2 β γ δ n).card + if α ≤ n then (sol α β γ δ (n - α)).card else 0 := by
  rw [← card_filter_add_card_filter_not (s := _) (fun t => t.1 = 0)]
  congr 1
  · refine card_nbij' (fun t => t.2) (fun s => (0, s)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q, r⟩ ht
      simp only [sol, sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at ht ⊢
      have := Nat.le_mul_of_pos_left q hβ
      have := Nat.le_mul_of_pos_left r hγ
      obtain ⟨h1, h2⟩ := ht
      subst h2; simp at h1; omega
    · rintro ⟨q, r⟩ hs
      simp only [sol, sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at hs ⊢
      have := Nat.le_mul_of_pos_left q hβ
      have := Nat.le_mul_of_pos_left r hγ
      (try simp) <;> omega
    · rintro ⟨p, q, r⟩ ht
      simp only [sol, mem_filter, coe_filter, Set.mem_ofPred_eq] at ht
      simp [ht.2]
    · intro s _; rfl
  · split_ifs with hn
    · refine card_nbij' (fun t => (t.1 - 1, t.2)) (fun s => (s.1 + 1, s.2)) ?_ ?_ ?_ ?_
      · rintro ⟨p, q, r⟩ ht
        simp only [sol, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at ht ⊢
        rcases p with _ | p
        · simp at ht
        have := Nat.le_mul_of_pos_left p hα
        have := Nat.le_mul_of_pos_left q hβ
        have := Nat.le_mul_of_pos_left r hγ
        simp only [Nat.add_sub_cancel]
        rw [mul_add_one] at ht
        omega
      · rintro ⟨p, q, r⟩ hs
        simp only [sol, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at hs ⊢
        have := Nat.le_mul_of_pos_left (p + 1) hα
        have := Nat.le_mul_of_pos_left q hβ
        have := Nat.le_mul_of_pos_left r hγ
        simp only [mul_add_one] at *
        omega
      · rintro ⟨p, q, r⟩ ht
        simp only [sol, mem_filter, coe_filter, Set.mem_ofPred_eq] at ht
        simp; omega
      · intro s _; simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨p, q, r⟩ ht h
      simp only [sol, mem_filter] at ht
      have : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr h
      have := Nat.mul_le_mul_left α this
      omega

lemma sol2_step (β γ δ n : ℕ) (hβ : 0 < β) (hγ : 0 < γ) :
    (sol2 β γ δ n).card =
      (sol1 γ δ n).card + if β ≤ n then (sol2 β γ δ (n - β)).card else 0 := by
  rw [← card_filter_add_card_filter_not (s := _) (fun t => t.1 = 0)]
  congr 1
  · refine card_nbij' (fun t => t.2) (fun s => (0, s)) ?_ ?_ ?_ ?_
    · rintro ⟨q, r⟩ ht
      simp only [sol1, sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at ht ⊢
      have := Nat.le_mul_of_pos_left r hγ
      obtain ⟨h1, h2⟩ := ht
      subst h2; simp at h1; omega
    · intro r hs
      simp only [sol1, sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at hs ⊢
      have := Nat.le_mul_of_pos_left r hγ
      (try simp) <;> omega
    · rintro ⟨q, r⟩ ht
      simp only [sol2, mem_filter, coe_filter, Set.mem_ofPred_eq] at ht
      simp [ht.2]
    · intro s _; rfl
  · split_ifs with hn
    · refine card_nbij' (fun t => (t.1 - 1, t.2)) (fun s => (s.1 + 1, s.2)) ?_ ?_ ?_ ?_
      · rintro ⟨q, r⟩ ht
        simp only [sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at ht ⊢
        rcases q with _ | q
        · simp at ht
        have := Nat.le_mul_of_pos_left q hβ
        have := Nat.le_mul_of_pos_left r hγ
        simp only [Nat.add_sub_cancel]
        rw [mul_add_one] at ht
        omega
      · rintro ⟨q, r⟩ hs
        simp only [sol2, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq] at hs ⊢
        have := Nat.le_mul_of_pos_left (q + 1) hβ
        have := Nat.le_mul_of_pos_left r hγ
        simp only [mul_add_one] at *
        omega
      · rintro ⟨q, r⟩ ht
        simp only [sol2, mem_filter, coe_filter, Set.mem_ofPred_eq] at ht
        simp; omega
      · intro s _; simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨q, r⟩ ht h
      simp only [sol2, mem_filter] at ht
      have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
      have := Nat.mul_le_mul_left β this
      omega

lemma sol1_step (γ δ n : ℕ) (hγ : 0 < γ) :
    (sol1 γ δ n).card =
      (if n = δ then 1 else 0) + if γ ≤ n then (sol1 γ δ (n - γ)).card else 0 := by
  rw [← card_filter_add_card_filter_not (s := _) (fun r => r = 0)]
  congr 1
  · split_ifs with h
    · rw [card_eq_one]; refine ⟨0, ?_⟩
      ext r; simp [sol1, h]; omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro r hr h'
      simp only [sol1, mem_filter] at hr
      rw [h'] at hr; simp at hr; omega
  · split_ifs with hn
    · refine card_nbij' (fun r => r - 1) (fun s => s + 1) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [sol1, mem_filter, mem_range, coe_filter, Set.mem_ofPred_eq] at hr ⊢
        rcases r with _ | r
        · simp at hr
        have := Nat.le_mul_of_pos_left r hγ
        simp only [Nat.add_sub_cancel]
        rw [mul_add_one] at hr
        omega
      · intro r hs
        simp only [sol1, mem_filter, mem_range, coe_filter, Set.mem_ofPred_eq] at hs ⊢
        have := Nat.le_mul_of_pos_left (r + 1) hγ
        simp only [mul_add_one] at *
        omega
      · intro r hr
        simp only [sol1, mem_filter, coe_filter, Set.mem_ofPred_eq] at hr
        show r - 1 + 1 = r
        omega
      · intro s _; simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro r hr h
      simp only [sol1, mem_filter] at hr
      have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr h
      have := Nat.mul_le_mul_left γ this
      omega

/-- The power-series form of `u n = v n + u (n - k)`. -/
lemma mk_mul_one_sub (u v : ℕ → ℕ) (k : ℕ)
    (h : ∀ n, u n = v n + if k ≤ n then u (n - k) else 0) :
    PowerSeries.mk (fun n => (u n : ℚ)) * (1 - X ^ k) = PowerSeries.mk (fun n => (v n : ℚ)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, h n]
  push_cast
  split_ifs <;> simp

lemma sol_gf (α β γ δ : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    PowerSeries.mk (fun n => ((sol α β γ δ n).card : ℚ)) *
      ((1 - X ^ α) * (1 - X ^ β) * (1 - X ^ γ)) = X ^ δ := by
  rw [← mul_assoc, ← mul_assoc,
    mk_mul_one_sub _ _ α fun n => sol_step α β γ δ n hα hβ hγ,
    mk_mul_one_sub _ _ β fun n => sol2_step β γ δ n hβ hγ,
    mk_mul_one_sub _ _ γ fun n => sol1_step γ δ n hγ]
  ext n
  simp [coeff_X_pow]

/-! ### the even-sided triangles and the triples -/

lemma card_tri (n : ℕ) : (evenTriangles n).card = (sol 8 4 6 6 n).card := by
  refine card_nbij' (fun t => ((t.2.2 - t.2.1) / 2, (t.2.1 - t.1) / 2, (t.1 + t.2.1 - t.2.2) / 2 - 1))
    (fun s => (2 * (s.1 + s.2.2 + 1), 2 * (s.1 + s.2.2 + 1) + 2 * s.2.1,
      2 * (s.1 + s.2.2 + 1) + 2 * s.2.1 + 2 * s.1)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [evenTriangles, sol, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
      Set.mem_ofPred_eq] at ht ⊢
    omega
  · intro s hs
    simp only [evenTriangles, sol, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
      Set.mem_ofPred_eq] at hs ⊢
    omega
  · intro t ht
    simp only [evenTriangles, mem_filter, mem_product, mem_range, Nat.even_iff, coe_filter,
      Set.mem_ofPred_eq] at ht
    obtain ⟨x, y, z⟩ := t
    simp only at ht ⊢
    ext <;> simp <;> omega
  · intro s hs
    obtain ⟨p, q, r⟩ := s
    ext <;> simp <;> omega

lemma card_half (m : ℕ) : (sol 8 4 6 6 (2 * m)).card = (sol 4 2 3 3 m).card := by
  refine card_nbij' id id ?_ ?_ ?_ ?_
  · intro t ht
    simp only [sol, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq,
      mem_coe, id] at ht ⊢
    omega
  · intro t ht
    simp only [sol, mem_filter, mem_product, mem_range, coe_filter, Set.mem_ofPred_eq,
      mem_coe, id] at ht ⊢
    omega
  · intro _ _; rfl
  · intro _ _; rfl

lemma inv_form (F D G : ℚ⟦X⟧) (hD : constantCoeff D ≠ 0) (h : F * D = G) : F = G * D⁻¹ := by
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]

theorem all :
    (∀ n : ℕ, a n = (evenTriangles n).card) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 6 * ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) *
        (1 + X ^ 4))⁻¹) ∧
    (∀ n : ℕ, n % 2 = 1 → a n = 0) ∧
    (∀ m : ℕ, (a (2 * m) : ℚ) =
      coeff m (X ^ 3 * ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) : ℚ⟦X⟧)⁻¹)) := by
  have hsol (n : ℕ) : a n = (sol 8 4 6 6 n).card := by rw [a_card, card_tri]
  refine ⟨a_card, ?_, ?_, ?_⟩
  · apply inv_form
    · simp
    · have e : ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) *
          (1 + X ^ 4) : ℚ⟦X⟧) = (1 - X ^ 8) * (1 - X ^ 4) * (1 - X ^ 6) := by ring
      rw [e]
      simp only [hsol]
      exact sol_gf 8 4 6 6 (by norm_num) (by norm_num) (by norm_num)
  · intro n hn
    rw [hsol, card_eq_zero, sol, filter_eq_empty_iff]
    intro t _ h
    omega
  · intro m
    have h := inv_form _ _ _ (by simp) (sol_gf 4 2 3 3 (by norm_num) (by norm_num) (by norm_num))
    have e : ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) : ℚ⟦X⟧) =
        (1 - X ^ 4) * (1 - X ^ 2) * (1 - X ^ 3) := by ring
    rw [e, ← h, coeff_mk, hsol, card_half]

end A308066c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a308066_c2.main :=
  ⟨A308066c2Proof.parent_main, A308066c2Proof.all⟩
