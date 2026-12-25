import OMAStatements.S_mo_99352
import Mathlib

namespace OMA_H_S
open OMA.S_mo_99352 MvPolynomial

variable {K : Type*} [Field K] (v : AdditiveValuation K)

lemma v_one : v.val 1 = 0 := by
  have h := v.val_mul 1 1
  rw [one_mul] at h
  have h1 : v.val 1 ≠ ⊤ := fun e => one_ne_zero ((v.val_eq_top_iff 1).1 e)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h1
  rw [← hn] at h ⊢
  norm_cast at h ⊢
  omega

lemma v_neg (x : K) : v.val (-x) = v.val x := by
  have h := v.val_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, v_one] at h
  have h1 : v.val (-1) ≠ ⊤ := fun e => (neg_ne_zero.2 (one_ne_zero (α := K))) ((v.val_eq_top_iff _).1 e)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h1
  have h2 : v.val (-1) = 0 := by
    rw [← hn] at h ⊢
    norm_cast at h ⊢
    omega
  rw [← neg_one_mul, v.val_mul, h2, zero_add]

lemma v_pow (x : K) (m : ℤ) (h : v.val x = (m : WithTop ℤ)) (k : ℕ) :
    v.val (x ^ k) = (((k : ℤ) * m : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp [v_one]
  | succ k ih =>
    rw [pow_succ, v.val_mul, ih, h, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

lemma v_prod {n : ℕ} (x : Fin n → K) (m : Fin n → ℤ) (h : ∀ i, v.val (x i) = (m i : WithTop ℤ))
    (s : Finset (Fin n)) : v.val (∏ i ∈ s, x i) = ((∑ i ∈ s, m i : ℤ) : WithTop ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [v_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, v.val_mul, ih, h, WithTop.coe_add]

lemma v_sum {ι : Type*} (s : Finset ι) (t : ι → K) (b : WithTop ℤ) (hb : b ≠ ⊤)
    (h : ∀ i ∈ s, b < v.val (t i)) : b < v.val (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [v.val_zero] using lt_top_iff_ne_top.2 hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_lt_of_le (lt_min (h a (Finset.mem_insert_self _ _)) (ih ?_)) (v.val_add _ _)
    exact fun i hi => h i (Finset.mem_insert_of_mem hi)

lemma hyp {n : ℕ} (f : MvPolynomial (Fin n) K) :
    tropicalize v (torusZeroSet f) ⊆ tropHyp v f := by
  classical
  rintro w ⟨x, ⟨hx, hf⟩, hw⟩
  by_cases h0 : f = 0
  · exact Or.inl h0
  right
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact h0
  obtain ⟨α, hα, hmin⟩ := f.support.exists_min_image (tropTerm v f w) hne
  have hterm : ∀ γ : Fin n →₀ ℕ, v.val (f.coeff γ * ∏ i, x i ^ γ i) = tropTerm v f w γ := by
    intro γ
    rw [v.val_mul, tropTerm, v_prod v (fun i => x i ^ γ i) (fun i => (γ i : ℤ) * w i)
      (fun i => v_pow v _ _ (hw i) _)]
  by_contra hcon
  have hlt : ∀ γ ∈ f.support.erase α, tropTerm v f w α < v.val (f.coeff γ * ∏ i, x i ^ γ i) := by
    intro γ hγ
    obtain ⟨hγα, hγ⟩ := Finset.mem_erase.1 hγ
    rw [hterm]
    refine lt_of_le_of_ne (hmin γ hγ) fun e => hcon ?_
    exact ⟨α, hα, γ, hγ, Ne.symm hγα, e, hmin⟩
  have htop : tropTerm v f w α ≠ ⊤ := by
    rw [← hterm]
    intro e
    rw [v.val_eq_top_iff] at e
    exact mul_ne_zero (mem_support_iff.1 hα) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)) e
  have hs := v_sum v _ _ _ htop hlt
  rw [eval_eq', ← Finset.add_sum_erase _ _ hα] at hf
  rw [eq_neg_of_add_eq_zero_right hf, v_neg, hterm] at hs
  exact lt_irrefl _ hs

lemma lin (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (w : Fin 2 → ℤ)
    (p q r : ℤ) (hp : v.val a = p) (hq : v.val b = q) (hr : v.val c = r)
    (h : w ∈ tropHyp v (linearPoly2 a b c)) :
    (p + w 0 = q + w 1 ∧ p + w 0 ≤ r) ∨ (p + w 0 = r ∧ r ≤ q + w 1) ∨
      (q + w 1 = r ∧ r ≤ p + w 0) := by
  classical
  have e01 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
  have e0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
  have e1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (by simp)
  have hco : ∀ γ, (linearPoly2 a b c).coeff γ =
      a * (if Finsupp.single 0 1 = γ then 1 else 0) + b * (if Finsupp.single 1 1 = γ then 1 else 0)
        - (if 0 = γ then c else 0) := by
    intro γ
    simp only [linearPoly2, coeff_sub, coeff_add, coeff_C_mul, coeff_X', coeff_C]
  have c0 : (linearPoly2 a b c).coeff (Finsupp.single 0 1) = a := by
    rw [hco, if_pos rfl, if_neg e01.symm, if_neg e0]; ring
  have c1 : (linearPoly2 a b c).coeff (Finsupp.single 1 1) = b := by
    rw [hco, if_neg e01, if_pos rfl, if_neg e1]; ring
  have c2 : (linearPoly2 a b c).coeff 0 = -c := by
    rw [hco, if_neg e0.symm, if_neg e1.symm, if_pos rfl]; ring
  have hsup : ∀ γ ∈ (linearPoly2 a b c).support,
      γ = Finsupp.single 0 1 ∨ γ = Finsupp.single 1 1 ∨ γ = 0 := by
    intro γ hγ
    by_contra hn
    push Not at hn
    apply mem_support_iff.1 hγ
    rw [hco, if_neg hn.1.symm, if_neg hn.2.1.symm, if_neg hn.2.2.symm]; ring
  have t0 : tropTerm v (linearPoly2 a b c) w (Finsupp.single 0 1) = ((p + w 0 : ℤ) : WithTop ℤ) := by
    rw [tropTerm, c0, hp, WithTop.coe_add]; simp [Fin.sum_univ_two]
  have t1 : tropTerm v (linearPoly2 a b c) w (Finsupp.single 1 1) = ((q + w 1 : ℤ) : WithTop ℤ) := by
    rw [tropTerm, c1, hq, WithTop.coe_add]; simp [Fin.sum_univ_two]
  have t2 : tropTerm v (linearPoly2 a b c) w 0 = (r : WithTop ℤ) := by
    rw [tropTerm, c2, v_neg, hr]; simp
  have m0 : Finsupp.single 0 1 ∈ (linearPoly2 a b c).support := by
    rw [mem_support_iff, c0]; exact ha
  have m1 : Finsupp.single 1 1 ∈ (linearPoly2 a b c).support := by
    rw [mem_support_iff, c1]; exact hb
  have m2 : 0 ∈ (linearPoly2 a b c).support := by
    rw [mem_support_iff, c2]; exact neg_ne_zero.2 hc
  rcases h with h | ⟨α, hα, β, hβ, hne, heq, hmin⟩
  · rw [h] at c0; simp at c0; exact absurd c0.symm ha
  have k0 := hmin _ m0
  have k1 := hmin _ m1
  have k2 := hmin _ m2
  rcases hsup α hα with rfl | rfl | rfl <;> rcases hsup β hβ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [t0, t1, t2, WithTop.coe_le_coe, WithTop.coe_inj] at heq k0 k1 k2; omega)

noncomputable def v2 : AdditiveValuation ℚ := by
  classical
  refine
    { val := fun q => if q = 0 then ⊤ else (padicValRat 2 q : WithTop ℤ)
      val_zero := if_pos rfl
      val_eq_top_iff := ?_
      val_mul := ?_
      val_add := ?_ }
  · intro x
    by_cases h : x = 0 <;> simp [h]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), padicValRat.mul hx hy, WithTop.coe_add]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy]
    simp only [if_neg hx, if_neg hy, if_neg hxy]
    exact_mod_cast padicValRat.min_le_padicValRat_add (p := 2) hxy

end OMA_H_S

open OMA.S_mo_99352 MvPolynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_99352.main := by
  have p1 : ∀ (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ) (V W : Set (Fin n → K)),
      tropicalize v (V ∩ W) ⊆ tropicalize v V ∩ tropicalize v W := by
    rintro K _ v n V W w ⟨x, ⟨h1, h2⟩, hw⟩
    exact ⟨⟨x, h1, hw⟩, ⟨x, h2, hw⟩⟩
  refine ⟨p1, fun K _ v n f => hyp v f, ?_, ?_⟩
  · refine ⟨v2, linearPoly2 1 1 1, linearPoly2 1 1 3, fun h => ?_⟩
    have two : v2.val 2 = ((1 : ℤ) : WithTop ℤ) := by
      have : padicValRat 2 (2 : ℚ) = 1 := by
        exact_mod_cast padicValRat.self (p := 2) one_lt_two
      simp [v2, this]
    have one : v2.val 1 = ((0 : ℤ) : WithTop ℤ) := v_one v2
    have hm : (![1, 0] : Fin 2 → ℤ) ∈ tropicalize v2 (torusZeroSet (linearPoly2 1 1 1)) ∩
        tropicalize v2 (torusZeroSet (linearPoly2 1 1 3)) := by
      constructor
      · refine ⟨![2, -1], ⟨?_, ?_⟩, ?_⟩
        · intro i; fin_cases i <;> norm_num
        · norm_num [linearPoly2]
        · intro i; fin_cases i
          · exact two
          · exact (v_neg v2 1).trans one
      · refine ⟨![2, 1], ⟨?_, ?_⟩, ?_⟩
        · intro i; fin_cases i <;> norm_num
        · norm_num [linearPoly2]
        · intro i; fin_cases i
          · exact two
          · exact one
    rw [← h] at hm
    obtain ⟨x, ⟨⟨_, e1⟩, ⟨_, e2⟩⟩, _⟩ := hm
    simp [linearPoly2] at e1 e2
    have : (1 : ℚ) = 3 := by linear_combination e2 - e1
    norm_num at this
  · intro K _ v a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 ha2 hb2 hc2 h1 h2 h3 f g
    have fin : ∀ a : K, a ≠ 0 → ∃ p : ℤ, v.val a = p := by
      intro a ha
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (fun e => ha ((v.val_eq_top_iff a).1 e))
      exact ⟨n, hn.symm⟩
    obtain ⟨p1', hp1⟩ := fin a1 ha1
    obtain ⟨q1, hq1⟩ := fin b1 hb1
    obtain ⟨r1, hr1⟩ := fin c1 hc1
    obtain ⟨p2, hp2⟩ := fin a2 ha2
    obtain ⟨q2, hq2⟩ := fin b2 hb2
    obtain ⟨r2, hr2⟩ := fin c2 hc2
    have D : a1 * b2 - a2 * b1 ≠ 0 := fun e => h1 (by rw [sub_eq_zero.1 e])
    have X : c1 * b2 - c2 * b1 ≠ 0 := fun e => h2 (by rw [sub_eq_zero.1 e])
    have Y : a1 * c2 - a2 * c1 ≠ 0 := fun e => h3 (by rw [sub_eq_zero.1 e])
    rw [v.val_mul, v.val_mul, hp1, hp2, hq1, hq2] at h1
    rw [v.val_mul, v.val_mul, hr1, hr2, hq1, hq2] at h2
    rw [v.val_mul, v.val_mul, hp1, hp2, hr1, hr2] at h3
    norm_cast at h1 h2 h3
    have uniq : ∀ w w' : Fin 2 → ℤ, w ∈ tropHyp v f ∩ tropHyp v g →
        w' ∈ tropHyp v f ∩ tropHyp v g → w = w' := by
      have key : ∀ w : Fin 2 → ℤ, w ∈ tropHyp v f ∩ tropHyp v g →
          w 0 = min (r1 + q2) (r2 + q1) - min (p1' + q2) (p2 + q1) ∧
          w 1 = min (p1' + r2) (p2 + r1) - min (p1' + q2) (p2 + q1) := by
        intro w hw
        have A := lin v a1 b1 c1 ha1 hb1 hc1 w _ _ _ hp1 hq1 hr1 hw.1
        have B := lin v a2 b2 c2 ha2 hb2 hc2 w _ _ _ hp2 hq2 hr2 hw.2
        rcases A with A | A | A <;> rcases B with B | B | B <;> omega
      intro w w' hw hw'
      have A := key w hw
      have B := key w' hw'
      funext i
      fin_cases i
      · exact A.1.trans B.1.symm
      · exact A.2.trans B.2.symm
    let x : Fin 2 → K := ![(c1 * b2 - c2 * b1) / (a1 * b2 - a2 * b1),
      (a1 * c2 - a2 * c1) / (a1 * b2 - a2 * b1)]
    have hx : ∀ i, x i ≠ 0 := by
      intro i; fin_cases i
      · exact div_ne_zero X D
      · exact div_ne_zero Y D
    have zf : x ∈ torusZeroSet f := by
      refine ⟨hx, ?_⟩
      simp only [f, linearPoly2, map_sub, map_add, map_mul, eval_C, eval_X, x,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, sub_eq_zero, div_eq_iff D]
      ring
    have zg : x ∈ torusZeroSet g := by
      refine ⟨hx, ?_⟩
      simp only [g, linearPoly2, map_sub, map_add, map_mul, eval_C, eval_X, x,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, sub_eq_zero, div_eq_iff D]
      ring
    choose w0 hw0 using fun i => fin (x i) (hx i)
    have m : w0 ∈ tropicalize v (torusZeroSet f ∩ torusZeroSet g) := ⟨x, ⟨zf, zg⟩, hw0⟩
    have s1 : tropicalize v (torusZeroSet f ∩ torusZeroSet g) ⊆
        tropicalize v (torusZeroSet f) ∩ tropicalize v (torusZeroSet g) := p1 K v 2 _ _
    have s2 : tropicalize v (torusZeroSet f) ∩ tropicalize v (torusZeroSet g) ⊆
        tropHyp v f ∩ tropHyp v g := Set.inter_subset_inter (hyp v f) (hyp v g)
    have m' := s2 (s1 m)
    have s3 : tropHyp v f ∩ tropHyp v g ⊆ tropicalize v (torusZeroSet f ∩ torusZeroSet g) := by
      intro w hw
      rw [uniq w w0 hw m']; exact m
    exact ⟨Set.Subset.antisymm s1 (s2.trans s3), Set.Subset.antisymm (s1.trans s2) s3,
      w0, m', fun w hw => uniq w w0 hw m'⟩
