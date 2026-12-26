import OMAStatements.S_mo_312529
import Mathlib

namespace OMA_H_S
open OMA.S_mo_312529 Finset

lemma tri (m : ℕ) : 2 * ∑ s ∈ range (m+1), (s+1) = (m+1)*(m+2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add, ih]; ring

variable {P : Type} (T : Table P)

lemma alex_add (x y : Multiset P) : alex T (x+y) = alex T x * alex T y := by
  simp [alex]

lemma part1 (n : ℕ) : values T (n+11) + size T n ≤ size T (n+11) := by
  classical
  set R := (T.ball n).image (fun x => x + {T.a}) with hR
  have hRc : R.card = size T n :=
    card_image_of_injective _ (fun x y h => add_right_cancel h)
  have mem11 : ∀ x ∈ T.ball n, ∀ p : P, T.cost {p} ≤ 11 → x + {p} ∈ T.ball (n+11) := by
    intro x hx p hp
    rw [T.mem] at hx ⊢
    exact (T.subadd _ _).trans (add_le_add hx hp)
  have hsub : R ⊆ T.ball (n+11) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem11 x hx _ T.cheapA
  have key : ∀ k, ∀ y ∈ T.ball (n+11), y.count T.a = k →
      ∃ z ∈ T.ball (n+11) \ R, alex T z = alex T y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hy hk
      by_cases h : y ∈ R
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
        have hz := mem11 x hx _ T.cheapB
        have hlt : (x + {T.b}).count T.a < k := by
          rw [← hk]
          simp [Multiset.count_singleton, T.distinct]
        obtain ⟨w, hw, e⟩ := ih _ hlt _ hz rfl
        refine ⟨w, hw, e.trans ?_⟩
        rw [alex_add, alex_add]
        simp [alex, T.unitA, T.unitB]
      · exact ⟨y, mem_sdiff.2 ⟨hy, h⟩, rfl⟩
  have himg : (T.ball (n+11)).image (alex T) ⊆ (T.ball (n+11) \ R).image (alex T) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    obtain ⟨z, hz, e⟩ := key _ y hy rfl
    exact mem_image.2 ⟨z, hz, e⟩
  have h1 := (card_le_card himg).trans card_image_le
  rw [card_sdiff_of_subset hsub] at h1
  have h2 := card_le_card hsub
  unfold values
  unfold size at *
  omega

lemma part2 (m n : ℕ) : size T n ≤ crowded T m (n+11*m) := by
  classical
  apply card_le_card
  intro x hx
  rw [T.mem] at hx
  rw [mem_filter, T.mem]
  refine ⟨by omega, ?_⟩
  have rep : ∀ p : P, T.cost {p} ≤ 11 → ∀ i, T.cost (Multiset.replicate i p) ≤ 11 * i := by
    intro p hp i
    induction i with
    | zero => simp [T.zero_cost]
    | succ i ih =>
      rw [Multiset.replicate_succ, ← Multiset.singleton_add]
      have := T.subadd {p} (Multiset.replicate i p)
      omega
  set S := (range (m+1)).sigma (fun s => range (s+1)) with hS
  let f : (Σ _ : ℕ, ℕ) → Multiset P := fun q =>
    x + Multiset.replicate q.2 T.a + Multiset.replicate (q.1 - q.2) T.b
  have hSc : 2 * S.card = (m+1)*(m+2) := by
    rw [hS, card_sigma]
    simp only [card_range]
    exact tri m
  have hle : S.card ≤ copies T (n+11*m) x := by
    unfold copies
    apply card_le_card_of_injOn f
    · intro q hq
      rw [mem_coe, hS, mem_sigma, mem_range, mem_range] at hq
      rw [mem_coe, mem_filter, T.mem]
      constructor
      · have h1 := T.subadd (x + Multiset.replicate q.2 T.a) (Multiset.replicate (q.1 - q.2) T.b)
        have h2 := T.subadd x (Multiset.replicate q.2 T.a)
        have h3 := rep _ T.cheapA q.2
        have h4 := rep _ T.cheapB (q.1 - q.2)
        show T.cost (x + Multiset.replicate q.2 T.a + Multiset.replicate (q.1 - q.2) T.b) ≤ _
        omega
      · simp [f, alex, T.unitA, T.unitB]
    · intro q hq r hr h
      rw [mem_coe, hS, mem_sigma, mem_range, mem_range] at hq hr
      have ha := congrArg (Multiset.count T.a) h
      have hb := congrArg (Multiset.count T.b) h
      simp [f, Multiset.count_replicate, T.distinct, T.distinct.symm] at ha hb
      obtain ⟨q1, q2⟩ := q
      obtain ⟨r1, r2⟩ := r
      simp only at ha hb hq hr
      have e2 : q2 = r2 := ha
      have e1 : q1 = r1 := by omega
      subst e1 e2; rfl
  omega

lemma shift (f : ℕ → ℝ) (k N : ℕ) :
    ∑ i ∈ range N, (f (i+k) - f i) = ∑ j ∈ range k, f (N+j) - ∑ j ∈ range k, f j := by
  have h1 := sum_range_add f k N
  have h2 := sum_range_add f N k
  rw [Nat.add_comm k N] at h1
  rw [sum_sub_distrib]
  have h3 : ∑ i ∈ range N, f (i+k) = ∑ i ∈ range N, f (k+i) :=
    sum_congr rfl (fun i _ => by rw [Nat.add_comm])
  linarith

end OMA_H_S

open OMA.S_mo_312529 Finset OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_312529.main := by
  intro P T
  refine ⟨part1 T, part2 T, fun m N => ?_⟩
  have pos : ∀ n, 0 < size T n := by
    intro n
    exact card_pos.2 ⟨0, (T.mem _ _).2 (by rw [T.zero_cost]; omega)⟩
  have mono : ∀ a b, a ≤ b → size T a ≤ size T b := by
    intro a b h
    apply card_le_card
    intro x hx
    rw [T.mem] at hx ⊢
    omega
  have rpos : ∀ i, 0 < ratio T m (i+11*m) ∧ ratio T m (i+11*m) ≤ 1 := by
    intro i
    have h1 := part2 T m i
    have h2 := pos i
    have h3 : crowded T m (i+11*m) ≤ size T (i+11*m) := card_filter_le _ _
    have h4 : (0:ℝ) < size T (i+11*m) := by exact_mod_cast pos _
    have h5 : (0:ℝ) < crowded T m (i+11*m) := by exact_mod_cast (lt_of_lt_of_le h2 h1)
    refine ⟨div_pos h5 h4, ?_⟩
    unfold ratio
    rw [div_le_one h4]
    exact_mod_cast h3
  set f : ℕ → ℝ := fun n => Real.log (size T n) with hf
  have f0 : ∀ n, 0 ≤ f n := fun n => Real.log_nonneg (by exact_mod_cast pos n)
  have term : ∀ i, -Real.log (ratio T m (i+11*m)) ≤ f (i+11*m) - f i := by
    intro i
    have h4 : (0:ℝ) < size T (i+11*m) := by exact_mod_cast pos _
    have h6 : (0:ℝ) < size T i := by exact_mod_cast pos _
    have h7 : (size T i : ℝ) / size T (i+11*m) ≤ ratio T m (i+11*m) := by
      unfold ratio
      gcongr
      exact_mod_cast part2 T m i
    have h8 := Real.log_le_log (div_pos h6 h4) h7
    rw [Real.log_div h6.ne' h4.ne'] at h8
    simp only [hf]
    linarith
  have main : (∑ i ∈ range N, -Real.log (ratio T m (i+11*m))) ≤
      (11*m : ℕ) * Real.log (size T (N+11*m)) := by
    refine (sum_le_sum (fun i _ => term i)).trans ?_
    rw [shift f (11*m) N]
    have h1 : ∑ j ∈ range (11*m), f (N+j) ≤ ∑ j ∈ range (11*m), f (N+11*m) := by
      apply sum_le_sum
      intro j hj
      rw [mem_range] at hj
      apply Real.log_le_log
      · exact_mod_cast pos _
      · exact_mod_cast mono _ _ (by omega)
    have h2 : 0 ≤ ∑ j ∈ range (11*m), f j := sum_nonneg (fun j _ => f0 j)
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    change _ ≤ ((11*m : ℕ) : ℝ) * f (N+11*m)
    linarith
  refine ⟨main, fun b hb => le_trans ?_ main⟩
  unfold rare
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro i hi
    rw [mem_filter] at hi
    have h := Real.log_le_log (rpos i).1 hi.2
    rw [Real.log_exp] at h
    linarith
  · intro i _ _
    have := Real.log_nonpos (rpos i).1.le (rpos i).2
    linarith
