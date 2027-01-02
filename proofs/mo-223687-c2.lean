import OMAStatements.S_mo_223687_c2
import Mathlib

namespace P223687
open OMA.S_mo_223687_c2 Finset

abbrev P := MvPolynomial ℕ ℤ

noncomputable def x (i : ℕ) : P := MvPolynomial.X i
noncomputable def g (i : ℕ) : PowerSeries P := PowerSeries.mk fun n => x i ^ n
noncomputable def u (i : ℕ) : PowerSeries P := 1 - PowerSeries.C (x i) * PowerSeries.X
noncomputable def H (j : ℕ) : PowerSeries P := ∏ i ∈ range j, g i

theorem gu (i : ℕ) : g i * u i = 1 := by
  ext n
  unfold g u
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
    simp [PowerSeries.coeff_one, pow_succ]

theorem coeffH (j k : ℕ) : PowerSeries.coeff k (H j) = h j k := by
  unfold H h
  rw [PowerSeries.coeff_prod]
  simp [g, x]

theorem coeffE (N m : ℕ) : PowerSeries.coeff m (∏ i ∈ range N, u i) = (-1) ^ m * e N m := by
  have h1 : ∏ i ∈ range N, u i = ∑ T ∈ (range N).powerset, ∏ i ∈ T, (-(PowerSeries.C (x i) * PowerSeries.X)) := by
    rw [← prod_one_add]; simp [u, sub_eq_add_neg]
  have h2 : ∀ T : Finset ℕ, ∏ i ∈ T, (-(PowerSeries.C (x i) * PowerSeries.X) : PowerSeries P)
      = PowerSeries.C ((-1) ^ T.card * ∏ i ∈ T, x i) * PowerSeries.X ^ T.card := by
    intro T
    rw [prod_neg, prod_mul_distrib, prod_const, map_mul, map_pow, map_neg, map_one, map_prod]; ring
  rw [h1, map_sum]
  simp only [h2, PowerSeries.coeff_C_mul_X_pow]
  unfold e
  rw [← sum_filter, mul_sum, powersetCard_eq_filter]
  refine sum_congr (by ext T; simp [eq_comm]) fun T hT => ?_
  rw [(mem_filter.1 hT).2]; rfl

theorem HE (j d : ℕ) : H j * ∏ i ∈ range (j + d), u i = ∏ i ∈ range d, u (j + i) := by
  rw [prod_range_add, ← mul_assoc, H, ← prod_mul_distrib]
  simp [gu]

theorem deg (j d k : ℕ) (hk : d < k) : PowerSeries.coeff k (∏ i ∈ range d, u (j + i)) = 0 := by
  have : ∏ i ∈ range d, u (j + i)
      = ((∏ i ∈ range d, (1 - Polynomial.C (x (j + i)) * Polynomial.X) : Polynomial P) : PowerSeries P) := by
    refine Eq.trans ?_ (map_prod Polynomial.coeToPowerSeries.ringHom
      (fun i => 1 - Polynomial.C (x (j + i)) * Polynomial.X) (range d)).symm
    simp [u]
  rw [this, Polynomial.coeff_coe]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)
  refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  compute_degree

theorem rec (j k : ℕ) :
    h j (k + 1) = ∑ m ∈ range (k + 1), (-1) ^ m * e (j + k) (m + 1) * h j (k - m) := by
  have h1 := congrArg (PowerSeries.coeff (k + 1)) (HE j k)
  rw [deg j k (k + 1) (by omega), mul_comm, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h1
  simp only [coeffE, coeffH] at h1
  have e0 : e (j + k) 0 = 1 := by simp [e]
  simp only [pow_zero, e0, one_mul, Nat.sub_zero, Nat.succ_eq_add_one] at h1
  rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← h1, neg_sub, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [show k + 1 - (m + 1) = k - m by omega, pow_succ]; ring

theorem comps (f : List ℕ → P) (k : ℕ) :
    ∑ c : Composition (k + 1), f c.blocks = ∑ m ∈ range (k + 1), ∑ c : Composition (k - m), f ((m + 1) :: c.blocks) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p hp => (⟨(p.1 + 1) :: p.2.blocks, ?_, ?_⟩ : Composition (k + 1))) ?_ ?_ ?_ ?_
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · omega
    · exact p.2.blocks_pos hi
  · have := mem_range.1 (mem_sigma.1 hp).1
    rw [List.sum_cons, p.2.blocks_sum]; omega
  · intro _ _; exact mem_univ _
  · rintro ⟨m, c⟩ hm ⟨m', c'⟩ hm' heq
    have h1 := congrArg Composition.blocks heq
    simp only [List.cons.injEq, Nat.add_right_cancel_iff] at h1
    obtain ⟨rfl, h2⟩ := h1
    have : c = c' := Composition.ext h2
    rw [this]
  · intro c _
    obtain ⟨b, hb, hs⟩ := c
    cases b with
    | nil => simp at hs
    | cons m l =>
      have hm : 0 < m := hb List.mem_cons_self
      rw [List.sum_cons] at hs
      refine ⟨⟨m - 1, ⟨l, fun hi => hb (List.mem_cons_of_mem _ hi), by omega⟩⟩, ?_, ?_⟩
      · simp; omega
      · apply Composition.ext
        simp; omega
  · intro _ _; rfl

theorem expand (j k : ℕ) : h j k = ∑ c : Composition k, term j c.blocks := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      have : ∀ c : Composition 0, term j c.blocks = 1 := by
        rintro ⟨b, hb, hs⟩
        cases b with
        | nil => rfl
        | cons m l =>
          have hm : 0 < m := hb List.mem_cons_self
          rw [List.sum_cons] at hs; omega
      rw [sum_congr rfl fun c _ => this c]
      simp [h, composition_card]
    | succ k =>
      rw [comps (term j), rec]
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.1 hm
      rw [ih (k - m) (by omega), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [term, c.blocks_sum, Nat.add_sub_cancel, show j + (m + 1) + (k - m) - 1 = j + k by omega]

theorem dd (j k : ℕ) : (x j - x (j + 1)) * h (j + 2) k
    = h (j + 1) (k + 1) - MvPolynomial.rename (Equiv.swap j (j + 1)) (h (j + 1) (k + 1)) := by
  let r : P →+* P := (MvPolynomial.rename (Equiv.swap j (j + 1))).toRingHom
  have hg : ∀ i, PowerSeries.map r (g i) = g (Equiv.swap j (j + 1) i) := by
    intro i; ext n; simp [g, x, r]
  have hH : PowerSeries.map r (H (j + 1)) = H j * g (j + 1) := by
    unfold H
    rw [map_prod, prod_range_succ, hg j, Equiv.swap_apply_left]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [hg, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have hr : MvPolynomial.rename (Equiv.swap j (j + 1)) (h (j + 1) (k + 1))
      = PowerSeries.coeff (k + 1) (H j * g (j + 1)) := by
    rw [← hH, PowerSeries.coeff_map, coeffH]; rfl
  have key : H j * g j - H j * g (j + 1) = PowerSeries.C (x j - x (j + 1)) * H (j + 2) * PowerSeries.X := by
    have a := gu j
    have b := gu (j + 1)
    have hH2 : H (j + 2) = H j * g j * g (j + 1) := by unfold H; rw [prod_range_succ, prod_range_succ]
    rw [hH2, map_sub]
    unfold u at a b
    linear_combination (H j * g (j + 1)) * a - (H j * g j) * b
  rw [hr, ← coeffH, ← coeffH, ← PowerSeries.coeff_C_mul, ← PowerSeries.coeff_succ_mul_X, ← key, map_sub]
  unfold H
  rw [prod_range_succ]

end P223687

theorem OMA.solution : type_of% @OMA.S_mo_223687_c2.main :=
  ⟨P223687.expand, composition_card, by
    intro k
    rw [← P223687.coeffH]; simp [P223687.H, P223687.g, P223687.x], P223687.dd⟩
