import OMAStatements.S_mo_462981_c2
import Mathlib

namespace W0_462981

open Finset

/-- `r` distinct naturals sum to at least `0 + 1 + ⋯ + (r-1)`. -/
lemma sum_range_card_le (s : Finset ℕ) : (∑ x ∈ range s.card, x) ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsub : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    have hcard : s.card ≤ a := by simpa using card_le_card hsub
    rw [card_insert_of_notMem han, sum_range_succ, sum_insert han]
    omega

lemma sum_Icc_two (n : ℕ) : (∑ x ∈ Icc 1 n, x) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih]
    ring

/-- Tangent-line bound `1/m ≥ 2/r - m/r²`. -/
lemma tangent {m r : ℚ} (hm : 0 < m) (hr : 0 < r) : 2 / r - m / r ^ 2 ≤ 1 / m := by
  rw [div_sub_div _ _ hr.ne' (by positivity), div_le_div_iff₀ (by positivity) hm]
  nlinarith [sq_nonneg (m - r)]

end W0_462981

open Finset W0_462981 in
theorem OMA.solution : type_of% @OMA.S_mo_462981_c2.main := by
  intro n r a m hn hinj hpos huniq htwo
  classical
  set H : Fin r → Finset ℕ := fun i => (Icc 1 n).filter (fun x => x % m i = a i % m i) with hHdef
  have hmemH : ∀ i x, x ∈ H i ↔ (1 ≤ x ∧ x ≤ n) ∧ x % m i = a i % m i := by
    intro i x; simp [hHdef]
  have htwo' : ∀ i, (H i).card = 2 := fun i => htwo i
  have hdisj : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint H := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [hmemH] at hxi hxj
    exact hij ((huniq x hxi.1.1 hxi.1.2).unique hxi.2 hxj.2)
  have hunion : univ.biUnion H = Icc 1 n := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨i, hi⟩; exact ((hmemH i x).mp hi).1
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, -⟩ := huniq x h1 h2
      exact ⟨i, (hmemH i x).mpr ⟨⟨h1, h2⟩, hi⟩⟩
  -- n = 2 r
  have hn2 : n = 2 * r := by
    have := card_biUnion hdisj
    rw [hunion, Nat.card_Icc] at this
    simp only [htwo', sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hr : 0 < r := by omega
  -- each class is a pair lo < hi
  have hpair : ∀ i, ∃ u v, u < v ∧ H i = {u, v} := by
    intro i
    obtain ⟨u, v, huv, hH⟩ := card_eq_two.mp (htwo' i)
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, hH⟩
    · exact ⟨v, u, h, by rw [hH, pair_comm]⟩
  choose lo hi hlt hH using hpair
  have hlo_mem : ∀ i, lo i ∈ H i := fun i => by rw [hH i]; simp
  have hhi_mem : ∀ i, hi i ∈ H i := fun i => by rw [hH i]; simp
  have hm_le : ∀ i, m i ≤ hi i - lo i := by
    intro i
    have h1 := ((hmemH i _).mp (hlo_mem i)).2
    have h2 := ((hmemH i _).mp (hhi_mem i)).2
    have hd : m i ∣ hi i - lo i := Nat.sub_mod_eq_zero_of_mod_eq (h2.trans h1.symm) |>
      Nat.dvd_of_mod_eq_zero
    exact Nat.le_of_dvd (by have := hlt i; omega) hd
  have hlo_pos : ∀ i, 1 ≤ lo i := fun i => ((hmemH i _).mp (hlo_mem i)).1.1
  have hlo_inj : Function.Injective lo := by
    intro i j hij
    by_contra hne
    have := hdisj (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) hne
    rw [Function.onFun, Finset.disjoint_left] at this
    exact this (hlo_mem i) (hij ▸ hlo_mem j)
  -- sum of lo + hi
  have hsumpair : ∀ i, ∑ x ∈ H i, x = lo i + hi i := by
    intro i; rw [hH i, sum_pair (hlt i).ne]
  have htotal : ∑ i, (lo i + hi i) = ∑ x ∈ Icc 1 n, x := by
    rw [← hunion, sum_biUnion hdisj]
    exact sum_congr rfl (fun i _ => (hsumpair i).symm)
  have hgauss := sum_Icc_two n
  -- sum of lo is at least r(r+1)/2
  have hlo_sum : r * (r - 1) + 2 * r ≤ 2 * ∑ i, lo i := by
    have hinj' : Function.Injective (fun i => lo i - 1) := by
      intro i j h; apply hlo_inj; have := hlo_pos i; have := hlo_pos j; simp only at h; omega
    have h1 := sum_range_card_le (univ.image (fun i => lo i - 1))
    rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin,
      sum_image (fun i _ j _ h => hinj' h)] at h1
    have h2 := sum_range_id_mul_two r
    have h3 : ∑ i, lo i = ∑ i, (lo i - 1) + r := by
      calc ∑ i, lo i = ∑ i, ((lo i - 1) + 1) :=
            sum_congr rfl (fun i _ => by have := hlo_pos i; omega)
        _ = ∑ i, (lo i - 1) + r := by rw [sum_add_distrib]; simp
    omega
  -- sum of moduli at most r^2
  have hmsum : ∑ i, m i ≤ r * r := by
    have h1 : ∑ i, m i ≤ ∑ i, (hi i - lo i) := sum_le_sum (fun i _ => hm_le i)
    have h2 : ∑ i, (hi i - lo i) + 2 * ∑ i, lo i = ∑ i, (lo i + hi i) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      have := hlt i; omega
    have h3 : r * (r - 1) + 2 * r = r * r + r := by
      cases r with
      | zero => omega
      | succ k => simp; ring
    rw [htotal, hn2] at h2
    rw [hn2] at hgauss
    nlinarith
  -- tangent bound
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hmq : ((∑ i, m i : ℕ) : ℚ) ≤ (r : ℚ) ^ 2 := by
    rw [sq]; exact_mod_cast hmsum
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) =>
    tangent (m := (m i : ℚ)) (by exact_mod_cast hpos i) hrq)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div] at hsum
  have e2 : (r : ℚ) * (2 / r) = 2 := by field_simp
  have e3 : (∑ i, (m i : ℚ)) / (r : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast at hmq
    exact hmq
  linarith
