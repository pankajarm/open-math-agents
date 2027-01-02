import OMAStatements.S_oeis_a005994_c2
import Mathlib

/-! Proof of oeis-a005994-c2. Part (i) is the proof on upstream main (the shorter-proof PRs, last
merged PR #232491 by @Pierren393), copied with renamed namespaces. Part (ii) shows that twice the
former edition's sum is C(n+4,4) + C(floor(n/2)+2,2), which is twice the entry's l(7,n), by a
two-step recursion with closed forms for even and odd n. Part (iii) combines (i) and (ii).
-/

namespace A005994C2

open Finset OMA.S_oeis_a005994_c2

/-- Parameters `((r, d), (δ, ⟨x, y⟩))` with `r < 2`, `|δ| ≤ d` and `x + y + 2 d + r ≤ N`. -/
noncomputable def S (N : ℕ) : Finset (Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ)) :=
  (range 2 ×ˢ range (N + 1)).sigma (fun rd =>
    Icc (-(rd.2 : ℤ)) (rd.2 : ℤ) ×ˢ
      (range (N + 1 - (2 * rd.2 + rd.1))).sigma
        (fun x => range (N + 1 - (2 * rd.2 + rd.1) - x)))

lemma mem_S (N : ℕ) (q : Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ)) :
    q ∈ S N ↔ (q.1.1 < 2 ∧ q.1.2 < N + 1) ∧ (-(q.1.2 : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ q.1.2) ∧
      (q.2.2.1 < N + 1 - (2 * q.1.2 + q.1.1) ∧
        q.2.2.2 < N + 1 - (2 * q.1.2 + q.1.1) - q.2.2.1) := by
  simp only [S, mem_sigma, mem_product, mem_range, mem_Icc]

/-- The pair of multiplicity triples attached to a parameter tuple. -/
def phi (N : ℕ) (q : Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ)) : Counts × Counts :=
  (⟨q.2.2.1 + q.2.1.toNat, q.2.2.2 + 2 * (-q.2.1).toNat,
      N - (2 * q.1.2 + q.1.1) - q.2.2.1 - q.2.2.2 + q.2.1.toNat⟩,
    ⟨q.2.2.1 + (-q.2.1).toNat, q.2.2.2 + 2 * q.2.1.toNat,
      N - (2 * q.1.2 + q.1.1) - q.2.2.1 - q.2.2.2 + (-q.2.1).toNat⟩)

lemma phi_mem (N : ℕ) (q : Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ)) (hq : q ∈ S N) :
    total (phi N q).1 = total (phi N q).2 ∧ weight (phi N q).1 = weight (phi N q).2 ∧
      total (phi N q).1 ≤ N := by
  rw [mem_S] at hq
  obtain ⟨⟨r, d⟩, δ, ⟨x, y⟩⟩ := q
  dsimp only at hq
  simp only [phi, total, weight]
  refine ⟨by omega, by omega, by omega⟩

lemma phi_injOn (N : ℕ) : Set.InjOn (phi N) (↑(S N) : Set (Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ))) := by
  intro q hq q' hq' h
  rw [Finset.mem_coe, mem_S] at hq hq'
  obtain ⟨⟨r, d⟩, δ, ⟨x, y⟩⟩ := q
  obtain ⟨⟨r', d'⟩, δ', ⟨x', y'⟩⟩ := q'
  simp only [phi, Prod.mk.injEq, Counts.mk.injEq] at h
  dsimp only at hq hq'
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := h
  have hδ : δ = δ' := by omega
  subst hδ
  have hx : x = x' := by omega
  subst hx
  have hy : y = y' := by omega
  subst hy
  have hd : d = d' := by omega
  subst hd
  have hr : r = r' := by omega
  subst hr
  rfl

lemma exists_par (N : ℕ) (p : Counts × Counts)
    (h1 : total p.1 = total p.2) (h2 : weight p.1 = weight p.2) (h3 : total p.1 ≤ N) :
    ∃ q ∈ S N, phi N q = p := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := p
  simp only [total, weight] at h1 h2 h3
  refine ⟨⟨((N - (a1 + a2 + a3)) % 2, ((a3 : ℤ) - b3).natAbs + (N - (a1 + a2 + a3)) / 2),
    ((a3 : ℤ) - b3, ⟨a1 - ((a3 : ℤ) - b3).toNat, a2 - 2 * (-((a3 : ℤ) - b3)).toNat⟩)⟩, ?_, ?_⟩
  · rw [mem_S]
    dsimp only
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  · simp only [phi, Prod.mk.injEq, Counts.mk.injEq]
    refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

lemma arrayCount_eq (N : ℕ) : arrayCount N = (S N).card := by
  have h1 : arrayCount N = Set.ncard {p : Counts × Counts |
      total p.1 = total p.2 ∧ weight p.1 = weight p.2 ∧ total p.1 ≤ N} :=
    Nat.card_coe_set_eq {p : Counts × Counts |
      total p.1 = total p.2 ∧ weight p.1 = weight p.2 ∧ total p.1 ≤ N}
  have h2 : {p : Counts × Counts |
      total p.1 = total p.2 ∧ weight p.1 = weight p.2 ∧ total p.1 ≤ N}
      = phi N '' (↑(S N) : Set (Σ _ : ℕ × ℕ, ℤ × (Σ _ : ℕ, ℕ))) := by
    ext p
    constructor
    · rintro ⟨g1, g2, g3⟩
      obtain ⟨q, hq, hqp⟩ := exists_par N p g1 g2 g3
      exact ⟨q, hq, hqp⟩
    · rintro ⟨q, hq, rfl⟩
      exact phi_mem N q hq
  rw [h1, h2, (phi_injOn N).ncard_image, Set.ncard_coe_finset]

lemma sum_desc (M : ℕ) : ∑ x ∈ range M, (M - x) = (M + 1).choose 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ']
    have h : ∀ x, M + 1 - (x + 1) = M - x := fun x => by omega
    have e : (M + 1 + 1).choose 2 = (M + 1).choose 1 + (M + 1).choose 2 :=
      Nat.choose_succ_succ' (M + 1) 1
    simp only [h, ih]
    rw [e, Nat.choose_one_right]
    omega

lemma card_S (N : ℕ) : (S N).card =
    ∑ rd ∈ range 2 ×ˢ range (N + 1),
      (2 * rd.2 + 1) * (N + 1 - (2 * rd.2 + rd.1) + 1).choose 2 := by
  unfold S
  rw [card_sigma]
  refine sum_congr rfl (fun rd _ => ?_)
  rw [card_product, card_sigma, Int.card_Icc]
  simp only [card_range]
  rw [sum_desc]
  congr 1
  omega

lemma choose_trunc (u v : ℕ) (h : u = v ∨ (u ≤ 1 ∧ v ≤ 1)) : u.choose 2 = v.choose 2 := by
  rcases h with h | ⟨hu, hv⟩
  · rw [h]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

lemma sum_eq (n : ℕ) :
    ∑ rd ∈ range 2 ×ˢ range (n + 1 + 1),
      (2 * rd.2 + 1) * (n + 1 + 1 - (2 * rd.2 + rd.1) + 1).choose 2
      = alkaneCount n + alkaneCount (n + 1) := by
  have hA : ∑ d ∈ range (n + 1 + 1), (2 * d + 1) * (n + 1 + 1 - (2 * d + 0) + 1).choose 2
      = alkaneCount (n + 1) := by
    unfold alkaneCount triangle
    exact sum_congr rfl (fun d _ => by
      rw [choose_trunc (n + 1 + 1 - (2 * d + 0) + 1) (n + 1 + 2 - 2 * d) (by omega)])
  have hB : ∑ d ∈ range (n + 1 + 1), (2 * d + 1) * (n + 1 + 1 - (2 * d + 1) + 1).choose 2
      = alkaneCount n := by
    unfold alkaneCount triangle
    rw [sum_range_succ]
    have h0 : (n + 1 + 1 - (2 * (n + 1) + 1) + 1).choose 2 = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [h0, mul_zero, add_zero]
    exact sum_congr rfl (fun d _ => by
      rw [choose_trunc (n + 1 + 1 - (2 * d + 1) + 1) (n + 2 - 2 * d) (by omega)])
  have h2 : range 2 = {0, 1} := by
    ext x
    simp only [mem_range, mem_insert, mem_singleton]
    omega
  rw [sum_product, h2, sum_pair (by norm_num)]
  dsimp only
  rw [hA, hB, add_comm]

end A005994C2

namespace A005994C2Alkane

open Finset OMA.S_oeis_a005994_c2

/-- The auxiliary sum of the triangle numbers C(n+2-2d, 2). -/
def T (n : ℕ) : ℕ := ∑ d ∈ range (n + 1), triangle n d

lemma T_step (n : ℕ) : T (n + 2) = T n + (n + 4).choose 2 := by
  unfold T triangle
  rw [sum_range_succ', sum_range_succ]
  have h0 : (n + 2 + 2 - 2 * (n + 1 + 1)).choose 2 = 0 := by
    apply Nat.choose_eq_zero_of_lt; omega
  have h1 : ∀ d ∈ range (n + 1),
      (n + 2 + 2 - 2 * (d + 1)).choose 2 = (n + 2 - 2 * d).choose 2 := by
    intro d _
    rw [show n + 2 + 2 - 2 * (d + 1) = n + 2 - 2 * d by omega]
  rw [h0, sum_congr rfl h1, show n + 2 + 2 - 2 * 0 = n + 4 by omega]
  ring

lemma S_step (n : ℕ) : alkaneCount (n + 2) = alkaneCount n + 2 * T n + (n + 4).choose 2 := by
  unfold alkaneCount T triangle
  rw [sum_range_succ', sum_range_succ]
  have h0 : (n + 2 + 2 - 2 * (n + 1 + 1)).choose 2 = 0 := by
    apply Nat.choose_eq_zero_of_lt; omega
  have h1 : ∀ d ∈ range (n + 1),
      (2 * (d + 1) + 1) * (n + 2 + 2 - 2 * (d + 1)).choose 2 =
        (2 * d + 1) * (n + 2 - 2 * d).choose 2 + 2 * (n + 2 - 2 * d).choose 2 := by
    intro d _
    rw [show n + 2 + 2 - 2 * (d + 1) = n + 2 - 2 * d by omega]
    ring
  rw [h0, sum_congr rfl h1, sum_add_distrib, ← mul_sum,
    show n + 2 + 2 - 2 * 0 = n + 4 by omega]
  ring

lemma choose2_cast (k : ℕ) : ((k.choose 2 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  rcases k with _ | k
  · simp
  · rw [Nat.choose_two_right, Nat.cast_div (Nat.two_dvd_mul_sub_one _) (by norm_num)]
    push_cast
    ring

lemma choose4_cast (n : ℕ) :
    (((n + 4).choose 4 : ℕ) : ℚ) =
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) / 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  have h' : (((n + 4 - 3) * ((n + 4 - 2) * ((n + 4 - 1) * ((n + 4 - 0) * 1))) : ℕ) : ℚ) =
      ((Nat.factorial 4 * (n + 4).choose 4 : ℕ) : ℚ) := by rw [h]
  rw [show n + 4 - 3 = n + 1 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 1 = n + 3 by omega, show n + 4 - 0 = n + 4 by omega] at h'
  push_cast at h'
  norm_num [Nat.factorial] at h'
  linarith

lemma closed_even (m : ℕ) :
    6 * (T (2 * m) : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) * (4 * (m : ℚ) + 3) ∧
    6 * (alkaneCount (2 * m) : ℚ) =
      ((m : ℚ) + 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) ^ 2 + 4 * (m : ℚ) + 3) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [T, alkaneCount, triangle] <;> norm_num
  | succ m ih =>
    obtain ⟨hT, hS⟩ := ih
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e, T_step, S_step]
    have c := choose2_cast (2 * m + 4)
    push_cast at c ⊢
    rw [c]
    constructor <;> nlinarith [hT, hS]

lemma closed_odd (m : ℕ) :
    6 * (T (2 * m + 1) : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) * (4 * (m : ℚ) + 9) ∧
    6 * (alkaneCount (2 * m + 1) : ℚ) =
      ((m : ℚ) + 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) ^ 2 + 8 * (m : ℚ) + 9) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [T, alkaneCount, triangle, sum_range_succ] <;> norm_num
  | succ m ih =>
    obtain ⟨hT, hS⟩ := ih
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
    rw [e, T_step, S_step]
    have c := choose2_cast (2 * m + 1 + 4)
    push_cast at c ⊢
    rw [c]
    constructor <;> nlinarith [hT, hS]

lemma alkaneD_seven (n : ℕ) : alkaneD 7 n = (n / 2 + 2).choose 2 := by
  unfold alkaneD
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : (7 + 2 * m - 3) / 2 = m + 2 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [if_pos (by omega), h1, h2, Nat.choose_symm_of_eq_add (show m + 2 = m + 2 from rfl)]
  · have h1 : (7 + (2 * m + 1) - 4) / 2 = m + 2 := by omega
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h1, h2, h3,
      Nat.choose_symm_of_eq_add (show m + 2 = m + 2 from rfl)]

theorem alkane_seven (n : ℕ) : alkane 7 n = (alkaneCount n : ℚ) := by
  unfold alkane
  rw [alkaneD_seven, show 7 + n - 3 = n + 4 by omega,
    Nat.choose_symm_of_eq_add (show n + 4 = n + 4 from rfl), choose4_cast, choose2_cast]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h2 : 2 * m / 2 = m := by omega
    rw [h2]
    have := (closed_even m).2
    push_cast
    linarith
  · have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h2]
    have := (closed_odd m).2
    push_cast
    linarith

end A005994C2Alkane

theorem OMA.solution : type_of% @OMA.S_oeis_a005994_c2.main := by
  have hi : ∀ n : ℕ, OMA.S_oeis_a005994_c2.alkaneCount n +
      OMA.S_oeis_a005994_c2.alkaneCount (n + 1) = OMA.S_oeis_a005994_c2.arrayCount (n + 1) := by
    intro n
    rw [A005994C2.arrayCount_eq (n + 1), A005994C2.card_S (n + 1), A005994C2.sum_eq n]
  refine ⟨hi, A005994C2Alkane.alkane_seven, fun n => ?_⟩
  rw [A005994C2Alkane.alkane_seven, A005994C2Alkane.alkane_seven, ← hi n]
  push_cast
  ring
