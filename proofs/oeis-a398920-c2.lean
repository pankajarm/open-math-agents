import OMAStatements.S_oeis_a398920_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a398920_c2.main`.
Conjunct (i) is proved by the proof of oeis-a398920 now on upstream main (header credit
@CubeJerry, merged proof PR #27622), copied below with its namespace renamed; its final theorem
becomes `A398920c2Proof.parent_main`. Conjunct (ii) (`A398920c2Count.card_eq`) counts the
solutions by summing over the box [1, N]^4 and reindexing j = b + d; it uses no lemma of the
copied proof. Conjunct (iii) is (i) rewritten by (ii). -/

open OMA.S_oeis_a398920_c2

namespace A398920c2Proof
open Finset Filter Asymptotics

lemma sum_successors (q : ℕ) :
    (∑ m ∈ range q, ((m:ℝ)+1)) = (q:ℝ)*(q+1)/2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih]; push_cast; ring

lemma triangle_estimate (N i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    0 ≤ (N:ℝ)^2 / (2*i*j) - triangle N i j ∧
    (N:ℝ)^2 / (2*i*j) - triangle N i j ≤ (N:ℝ)/i + (N:ℝ)/j := by
  let q := N/i
  let r := N%i
  let f := fun u : ℕ => (N-i*(u+1))/j
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : (r:ℝ) ≤ i := by exact_mod_cast (Nat.mod_lt N hi).le
  have he : (r:ℝ) + i*q = N := by exact_mod_cast Nat.mod_add_div N i
  have point (u : ℕ) (hu : u ∈ range q) :
      (f u:ℝ)*j ≤ (N:ℝ)-i*((u:ℝ)+1) ∧
      (N:ℝ)-i*((u:ℝ)+1) ≤ ((f u:ℝ)+1)*j := by
    have hu' : u+1 ≤ N/i := mem_range.mp hu
    have hu'' : i*(u+1) ≤ N := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hi).mp hu'
    have h1 := Nat.div_mul_le_self (N-i*(u+1)) j
    have h2 := Nat.lt_mul_div_succ (N-i*(u+1)) hj
    have h1' : (f u:ℝ)*j ≤ ((N-i*(u+1):ℕ):ℝ) := by exact_mod_cast h1
    have h2' : ((N-i*(u+1):ℕ):ℝ) ≤ ((f u:ℝ)+1)*j := by
      exact_mod_cast (show N-i*(u+1) ≤ (f u+1)*j by simpa [f,mul_comm] using h2.le)
    rw [Nat.cast_sub hu''] at h1' h2'
    push_cast at h1' h2'
    exact ⟨h1',h2'⟩
  have h1 := sum_le_sum (fun u hu => (point u hu).1)
  have h2 := sum_le_sum (fun u hu => (point u hu).2)
  have hW : (∑ u ∈ range q, (f u:ℝ)) = triangle N i j := by simp [triangle,q,f]
  have hS : (∑ u ∈ range q, ((N:ℝ)-i*((u:ℝ)+1))) =
      q*N - i*((q:ℝ)*(q+1)/2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_successors]
    simp
  rw [← sum_mul, hW, hS] at h1
  rw [hS, ← sum_mul, sum_add_distrib, hW] at h2
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h2
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hq0 : (0:ℝ) ≤ q := by positivity
  have harea : (N:ℝ)^2 - 2*i*((q:ℝ)*N-i*(q*(q+1)/2)) = r^2 + i*(i*q) := by
    rw [← he]; ring
  have harea1 : (0:ℝ) ≤ r^2 + i*(i*q) := by positivity
  have harea2 : (r:ℝ)^2 + i*(i*q) ≤ i*N := by
    rw [← he]
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have hqi : (i:ℝ)*q ≤ N := by linarith
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity)).2
    linarith only [harea,harea1,mul_le_mul_of_nonneg_left h1 hi'.le]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (by positivity)).2
    rw [show ((N:ℝ)/i + (N:ℝ)/j + triangle N i j)*(2*i*j) =
        2*N*j + 2*N*i + 2*i*((triangle N i j:ℝ)*j) by field_simp]
    linarith only [harea,harea2,mul_le_mul_of_nonneg_left h2 hi'.le,
      mul_le_mul_of_nonneg_right hqi hj'.le, mul_nonneg (by positivity : (0:ℝ) ≤ N) hi'.le]

noncomputable section

def weight (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹

def H (N : ℕ) : ℝ := ∑ i ∈ range N, weight i


def P (N m : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ i ∈ range j, (triangle N (i+1) (j+1) : ℝ)

-- Add a row at a time. The diagonal term in the square of the
-- harmonic sum is absorbed into the same error as the floor functions.
lemma rows (N m : ℕ) :
    0 ≤ (N:ℝ)^2 * (H m)^2 - 4 * P N m ∧
    (N:ℝ)^2 * (H m)^2 - 4 * P N m ≤ ((N:ℝ)^2 + 4*m*N) * H m := by
  induction m with
  | zero => simp [P,H]
  | succ m ih =>
    let f := fun i : ℕ => (triangle N (i+1) (m+1) : ℝ)
    let e := fun i : ℕ => (N:ℝ)^2/2*(weight i*weight m)-f i
    have h (i : ℕ) : 0 ≤ e i ∧ e i ≤ (N:ℝ)*(weight i+weight m) := by
      have ht := triangle_estimate N (i+1) (m+1) (by omega) (by omega)
      simp only [Nat.cast_add_one] at ht
      simpa only [f,e,weight,div_eq_mul_inv,mul_inv_rev,mul_add,mul_assoc,mul_left_comm,mul_comm]
        using ht
    have hl := sum_nonneg (s := range m) fun i _ => (h i).1
    have hu := sum_le_sum (s := range m) fun i _ => (h i).2
    have he : ∑ i ∈ range m, e i = (N:ℝ)^2/2*(H m*weight m) - ∑ i ∈ range m, f i := by
      unfold e H
      rw [sum_sub_distrib,← mul_sum,← sum_mul]
    rw [he] at hl hu
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
    have hw : 0 ≤ weight m := by unfold weight;positivity
    have hw' : weight m ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by simp [Nat.cast_nonneg])
    have hsq : weight m^2 ≤ weight m := by nlinarith
    have hp : P N (m+1) = P N m + ∑ i ∈ range m, f i := sum_range_succ _ _
    have hh : H (m+1) = H m + weight m := sum_range_succ _ _
    change _ ≤ (N:ℝ) * (H m + m * weight m) at hu
    rw [hp,hh,Nat.cast_succ]
    constructor
    · linarith only [ih.1,hl,mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (weight m))]
    · linarith only [ih.2,hu,mul_le_mul_of_nonneg_left hsq (sq_nonneg (N:ℝ)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw]

end
end A398920c2Proof

open OMA.S_oeis_a398920_c2 A398920c2Proof Filter Asymptotics in
theorem A398920c2Proof.parent_main :
    (fun N : ℕ => (count N : ℝ) - (N:ℝ)^2 * (Real.log N)^2 / 4)
      =O[atTop] (fun N : ℕ => (N:ℝ)^2 * Real.log N) := by
  apply IsBigO.of_bound 3
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hL
  change 1 ≤ Real.log N at hL
  have he : H N = (harmonic N:ℝ) := by simp [H,weight,harmonic]
  have hl : Real.log N ≤ H N := by
    rw [he]
    simpa using log_le_harmonic_floor (N:ℝ) (by positivity)
  have hu : H N ≤ 1 + Real.log N := by rw [he];exact harmonic_le_one_add_log N
  have ht := rows N N
  rw [show P N N = (count N : ℝ) by simp [P,count]] at ht
  have hs := sq_nonneg (N:ℝ)
  have hp := zero_le_one.trans hL
  have e₁ := pow_le_pow_left₀ hp hl 2
  have e₂ := pow_le_pow_left₀ (hp.trans hl) hu 2
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hs hp),abs_le]
  constructor <;> linarith only [ht.1,ht.2,mul_le_mul_of_nonneg_left e₁ hs,
    mul_le_mul_of_nonneg_left e₂ hs,mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hL hs,hs]

namespace A398920c2Count

open Finset OMA.S_oeis_a398920_c2

lemma card_c (N m j : ℕ) (hj : 1 ≤ j) :
    ((Icc 1 N).filter (fun c => m + j * c ≤ N)).card = (N - m) / j := by
  have : (Icc 1 N).filter (fun c => m + j * c ≤ N) = Icc 1 ((N - m) / j) := by
    ext c
    simp only [mem_filter, mem_Icc]
    have h1 : c ≤ (N - m) / j ↔ c * j ≤ N - m := Nat.le_div_iff_mul_le (by omega)
    have h2 : c ≤ c * j := Nat.le_mul_of_pos_right c hj
    constructor
    · rintro ⟨⟨h3, -⟩, h4⟩; refine ⟨h3, h1.2 ?_⟩; rw [mul_comm]; omega
    · rintro ⟨h3, h4⟩
      have := h1.1 h4
      refine ⟨⟨h3, by omega⟩, ?_⟩; rw [mul_comm]; omega
  rw [this]; simp

lemma sum_a (N i j : ℕ) (hi : 1 ≤ i) :
    ∑ a ∈ Icc 1 N, (N - i * a) / j = triangle N i j := by
  have hsub : Icc 1 (N / i) ⊆ Icc 1 N := Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  rw [← sum_subset hsub]
  · rw [triangle, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun u _ => by rw [add_comm 1 u]
  · intro a _ ha
    simp only [mem_Icc, not_and, not_le] at ha
    have : N / i < a := ha (by simp_all)
    have : N < i * a := by
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this; linarith [mul_comm a i]
    rw [Nat.sub_eq_zero_of_le this.le]; simp

lemma triangle_big (N i j : ℕ) (h : N < j) : triangle N i j = 0 := by
  apply sum_eq_zero; intro u _
  exact Nat.div_eq_of_lt (by omega)

lemma inner_bd (N i : ℕ) (hi : i < N) :
    ∑ d ∈ Icc 1 N, triangle N (i + 1) (i + 1 + d) = ∑ j ∈ Ico (i+1) N, triangle N (i+1) (j+1) := by
  have hsub : Icc 1 (N - 1 - i) ⊆ Icc 1 N := Icc_subset_Icc le_rfl (by omega)
  rw [← sum_subset hsub]
  · rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    refine sum_congr (by congr 1; omega) fun k _ => ?_
    congr 1; omega
  · intro d hd hd'
    simp only [mem_Icc, not_and, not_le] at hd hd'
    exact triangle_big _ _ _ (by have := hd' hd.1; omega)

lemma sum_bd (N : ℕ) :
    ∑ b ∈ Icc 1 N, ∑ d ∈ Icc 1 N, triangle N b (b + d) = count N := by
  have hc : count N = ∑ i ∈ range N, ∑ j ∈ Ico (i+1) N, triangle N (i+1) (j+1) := by
    rw [count]
    exact sum_comm' (fun j i => by simp only [mem_range, mem_Ico]; omega)
  rw [hc, ← Finset.Ico_add_one_right_eq_Icc 1 N, sum_Ico_eq_sum_range]
  simp only [Finset.Ico_add_one_right_eq_Icc, add_tsub_cancel_right]
  refine sum_congr rfl fun i hi => ?_
  rw [add_comm 1 i]
  exact inner_bd N i (mem_range.1 hi)

private def F (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N).filter
    (fun s => s.1 * s.2.1 + s.2.1 * s.2.2.1 + s.2.2.1 * s.2.2.2 ≤ N)

lemma set_eq (N : ℕ) : {s | IsSolution N s} = ↑(F N) := by
  ext ⟨a, b, c, d⟩
  simp only [IsSolution, Set.mem_ofPred_eq, F, coe_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨ha, hb, hc, hd, h⟩
    have : a ≤ a * b := Nat.le_mul_of_pos_right a hb
    have : b ≤ b * c := Nat.le_mul_of_pos_right b hc
    have : c ≤ c * d := Nat.le_mul_of_pos_right c hd
    have : d ≤ c * d := Nat.le_mul_of_pos_left d hc
    exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ⟨hc, by omega⟩, ⟨hd, by omega⟩⟩, h⟩
  · rintro ⟨⟨⟨ha, -⟩, ⟨hb, -⟩, ⟨hc, -⟩, ⟨hd, -⟩⟩, h⟩
    exact ⟨ha, hb, hc, hd, h⟩

lemma inner_c (N a b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    ∑ c ∈ Icc 1 N, (if a * b + b * c + c * d ≤ N then 1 else 0) = (N - b * a) / (b + d) := by
  rw [← card_c N (b * a) (b + d) (by omega), card_filter]
  refine sum_congr rfl fun c _ => ?_
  have : a * b + b * c + c * d = b * a + (b + d) * c := by ring
  rw [this]

theorem card_eq (N : ℕ) : Set.ncard {s | IsSolution N s} = count N := by
  rw [set_eq, Set.ncard_coe_finset, F, card_filter, ← sum_bd]
  simp_rw [sum_product]
  have h1 : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N,
      (∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if a * b + b * c + c * d ≤ N then 1 else 0)
        = ∑ d ∈ Icc 1 N, (N - b * a) / (b + d) := by
    intro a _ b hb
    rw [sum_comm]
    exact sum_congr rfl fun d hd => inner_c N a b d (mem_Icc.1 hb).1 (mem_Icc.1 hd).1
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => h1 a ha b hb, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_a N b (b + d) (mem_Icc.1 hb).1

end A398920c2Count

open OMA.S_oeis_a398920_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398920_c2.main := by
  refine ⟨A398920c2Proof.parent_main, A398920c2Count.card_eq, ?_⟩
  have h : (fun N : ℕ => (Set.ncard {s : ℕ × ℕ × ℕ × ℕ | IsSolution N s} : ℝ) -
      (N:ℝ)^2 * (Real.log N)^2 / 4) =
      (fun N : ℕ => (count N : ℝ) - (N:ℝ)^2 * (Real.log N)^2 / 4) := by
    funext N; rw [A398920c2Count.card_eq]
  rw [h]; exact A398920c2Proof.parent_main
