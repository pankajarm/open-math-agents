import OMAStatements.S_mo_302342
import Mathlib

namespace W268b
open Finset

lemma sum_prob {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) :
    ∑ S : Finset (Fin n), OMA.S_mo_302342.probability select S = 1 := by
  classical
  unfold OMA.S_mo_302342.probability
  rw [← Finset.sum_div]
  have h : ∑ S : Finset (Fin n),
      ((Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card : ℝ) = (2:ℝ) ^ n := by
    have := (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Finset (Fin n)))) (f := select) (fun _ _ => Finset.mem_univ _))
    have h2 : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2:ℝ)^n := by
      simp
    rw [← h2, this]
    push_cast
    rfl
  rw [h]
  exact div_self (by positivity)

lemma prob_nonneg {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) (S : Finset (Fin n)) :
    0 ≤ OMA.S_mo_302342.probability select S := by
  unfold OMA.S_mo_302342.probability; positivity

lemma part2 : ∀ (n k : ℕ) (select : (Fin n → Bool) → Finset (Fin n)),
      (∀ w, (select w).card = k) →
      OMA.S_mo_302342.entropy select ≤ Real.logb 2 (n.choose k : ℝ) := by
  classical
  intro n k select hk
  set p := OMA.S_mo_302342.probability select with hp
  have hkn : k ≤ n := by
    have := Finset.card_le_univ (select (fun _ => false))
    simpa [hk] using this
  have hzero : ∀ S : Finset (Fin n), S ∉ powersetCard k univ → p S = 0 := by
    intro S hS
    rw [hp]; unfold OMA.S_mo_302342.probability
    have : (Finset.univ.filter (fun w : Fin n → Bool => select w = S)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w _ hw
      apply hS
      simp [mem_powersetCard, ← hw, hk]
    simp [this]
  have hsum1 : ∑ S ∈ powersetCard k univ, p S = 1 := by
    rw [← sum_prob select]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS; exact hzero S hS
  have hN : ((powersetCard k (univ : Finset (Fin n))).card : ℝ) = n.choose k := by
    simp
  have hNpos : (0:ℝ) < n.choose k := by
    exact_mod_cast Nat.choose_pos hkn
  have hent : OMA.S_mo_302342.entropy select =
      (∑ S ∈ powersetCard k univ, Real.negMulLog (p S)) / Real.log 2 := by
    have he : OMA.S_mo_302342.entropy select = ∑ S, -(p S) * Real.logb 2 (p S) := rfl
    have he2 : ∑ S, -(p S) * Real.logb 2 (p S) = ∑ S, Real.negMulLog (p S) / Real.log 2 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Real.negMulLog, Real.logb]
      ring
    rw [he, he2, Finset.sum_div]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS; simp [hzero S hS]
  have hJ := (Real.concaveOn_negMulLog).le_map_sum (t := powersetCard k univ)
    (w := fun _ => (1:ℝ) / n.choose k) (p := p)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, hN]; field_simp)
    (fun S _ => Set.mem_Ici.mpr (prob_nonneg select S))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum1, mul_one] at hJ
  have hJ2 : ∑ S ∈ powersetCard k univ, Real.negMulLog (p S) ≤ Real.log (n.choose k) := by
    have h3 : Real.negMulLog (1 / (n.choose k : ℝ)) = (1 / (n.choose k : ℝ)) * Real.log (n.choose k) := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rw [h3] at hJ
    have := mul_le_mul_of_nonneg_left hJ (le_of_lt hNpos)
    rwa [← mul_assoc, ← mul_assoc, mul_one_div_cancel (ne_of_gt hNpos), one_mul, one_mul] at this
  rw [hent, Real.logb]
  exact div_le_div_of_nonneg_right hJ2 (Real.log_nonneg (by norm_num))

end W268b

namespace W268b
open Finset

lemma ent_ge {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) (P : ℝ) (_hP : 0 < P)
    (h : ∀ S, OMA.S_mo_302342.probability select S ≤ P) :
    -Real.logb 2 P ≤ OMA.S_mo_302342.entropy select := by
  have he : OMA.S_mo_302342.entropy select = ∑ S, -(OMA.S_mo_302342.probability select S) *
      Real.logb 2 (OMA.S_mo_302342.probability select S) := rfl
  rw [he]
  calc -Real.logb 2 P = ∑ S, OMA.S_mo_302342.probability select S * (-Real.logb 2 P) := by
        rw [← Finset.sum_mul, sum_prob, one_mul]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro S _
        rcases (prob_nonneg select S).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have := Real.logb_le_logb_of_le one_lt_two hpos (h S)
          nlinarith

lemma balanced {A β : Type*} [Fintype A] [DecidableEq β] (T : Finset β) (hT : T.Nonempty) :
    ∃ f : A → β, (∀ a, f a ∈ T) ∧
      ∀ s, (univ.filter fun a => f a = s).card ≤ Fintype.card A / T.card + 1 := by
  classical
  have hN : 0 < T.card := card_pos.2 hT
  let e := Fintype.equivFin A
  let g := T.equivFin
  refine ⟨fun a => (g.symm ⟨(e a).val % T.card, Nat.mod_lt _ hN⟩).val, fun a => Subtype.prop _, ?_⟩
  intro s
  have := Finset.card_le_card_of_injOn (s := univ.filter fun a =>
      (g.symm ⟨(e a).val % T.card, Nat.mod_lt _ hN⟩).val = s)
    (t := range (Fintype.card A / T.card + 1)) (fun a => (e a).val / T.card) ?_ ?_
  · simpa using this
  · intro a _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (e a).isLt))
  · intro a ha a' ha' hdiv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
    have h1 := ha.trans ha'.symm
    have h2 := g.symm.injective (Subtype.ext h1)
    have h3 : (e a).val % T.card = (e a').val % T.card := congrArg Fin.val h2
    have h4 : (e a).val = (e a').val := by
      have := Nat.div_add_mod (e a).val T.card
      have := Nat.div_add_mod (e a').val T.card
      simp only at hdiv
      rw [hdiv, h3] at *
      omega
    exact e.injective (Fin.ext h4)

lemma key {n t : ℕ} (w : Fin n → Bool) {i i' : Fin n}
    (hi : i ∈ OMA.S_mo_302342.starts w t) (hi' : i' ∈ OMA.S_mo_302342.starts w t)
    {j j' : ℕ} (hj' : j' ≤ t) (hlt : j < j')
    (h : (i.val + (n - 1 + j)) % n = (i'.val + (n - 1 + j')) % n) : False := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold OMA.S_mo_302342.starts at hi hi'
  simp only [mem_filter, mem_univ, true_and] at hi hi'
  set d := j' - j with hd
  have h1 : (i.val + (n - 1 + j)) % n = ((i'.val + d) + (n - 1 + j)) % n := by
    rw [h]; congr 1; omega
  have h2 : i.val % n = (i'.val + d) % n := Nat.ModEq.add_right_cancel' (n - 1 + j) h1
  have h3 : OMA.S_mo_302342.cyclic i (n - 1) = OMA.S_mo_302342.cyclic i' (d - 1) := by
    apply Fin.ext
    show (i.val + (n - 1)) % n = (i'.val + (d - 1)) % n
    have h5 : (i.val + (n - 1)) % n = ((i'.val + d) + (n - 1)) % n := Nat.ModEq.add_right _ h2
    rw [h5]
    have : i'.val + d + (n - 1) = (i'.val + (d - 1)) + n := by omega
    rw [this, Nat.add_mod_right]
  have a1 := hi.1
  have a2 := hi'.2 (d - 1) (by omega)
  rw [h3, a2] at a1
  exact Bool.false_ne_true a1

lemma fiber_starts {n t : ℕ} (S : Finset (Fin n)) :
    (univ.filter fun w : Fin n → Bool => S ⊆ OMA.S_mo_302342.starts w t).card *
      2 ^ ((t + 1) * S.card) ≤ 2 ^ n := by
  classical
  set G := (univ.filter fun w : Fin n → Bool => S ⊆ OMA.S_mo_302342.starts w t) with hG
  rcases G.eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h]; simp
  have hw0' : S ⊆ OMA.S_mo_302342.starts w0 t := (mem_filter.1 hw0).2
  let φ : Fin n × ℕ → Fin n := fun p => OMA.S_mo_302342.cyclic p.1 (n - 1 + p.2)
  set D := (S ×ˢ range (t + 1)).image φ with hDdef
  have hval : ∀ w : Fin n → Bool, S ⊆ OMA.S_mo_302342.starts w t →
      ∀ p ∈ S ×ˢ range (t + 1), w (φ p) = decide (p.2 = 0) := by
    intro w hw p hp
    obtain ⟨i, j⟩ := p
    simp only [mem_product, mem_range] at hp
    have hi := hw hp.1
    unfold OMA.S_mo_302342.starts at hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    rcases j with _ | j
    · simpa [φ] using hi.1
    · have : φ (i, j + 1) = OMA.S_mo_302342.cyclic i j := by
        apply Fin.ext
        show (i.val + (n - 1 + (j + 1))) % n = (i.val + j) % n
        have : i.val + (n - 1 + (j + 1)) = (i.val + j) + n := by omega
        rw [this, Nat.add_mod_right]
      rw [this, hi.2 j (by omega)]
      simp
  have hinj : Set.InjOn φ (S ×ˢ range (t + 1) : Finset _) := by
    intro p hp p' hp' heq
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    simp only [coe_product, coe_range, Set.mem_prod, mem_coe, Set.mem_Iio] at hp hp'
    have hv : (i.val + (n - 1 + j)) % n = (i'.val + (n - 1 + j')) % n := congrArg Fin.val heq
    rcases lt_trichotomy j j' with hl | he | hg
    · exact (key w0 (hw0' hp.1) (hw0' hp'.1) (by omega) hl hv).elim
    · subst he
      have h2 : i.val % n = i'.val % n := Nat.ModEq.add_right_cancel' (n - 1 + j) hv
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at h2
      rw [Fin.ext h2]
    · exact (key w0 (hw0' hp'.1) (hw0' hp.1) (by omega) hg hv.symm).elim
  have hD : D.card = (t + 1) * S.card := by
    rw [hDdef, card_image_of_injOn hinj, card_product, card_range, mul_comm]
  have hDn : D.card ≤ n := by
    have := card_le_univ D
    simpa using this
  set H := univ.filter fun w : Fin n → Bool => ∀ d ∈ D, w d = w0 d with hH
  have hGH : G ⊆ H := by
    intro w hw
    have hw' : S ⊆ OMA.S_mo_302342.starts w t := (mem_filter.1 hw).2
    simp only [hH, mem_filter, mem_univ, true_and]
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    rw [hval w hw' p hp, hval w0 hw0' p hp]
  have hHc : H.card ≤ 2 ^ (n - D.card) := by
    have := Finset.card_le_card_of_injOn (s := H) (t := (univ : Finset ({x // x ∉ D} → Bool)))
      (fun w => fun x : {x // x ∉ D} => w x.val) (by intro a _; simp) ?_
    · rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype] at this
      have hc : (univ.filter fun x : Fin n => x ∉ D) = Dᶜ := by ext; simp
      rw [hc, card_compl, Fintype.card_fin] at this
      exact this
    · intro a ha b hb hab
      simp only [hH, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      funext x
      by_cases hx : x ∈ D
      · rw [ha x hx, hb x hx]
      · exact congrFun hab ⟨x, hx⟩
  calc G.card * 2 ^ ((t + 1) * S.card) ≤ 2 ^ (n - D.card) * 2 ^ D.card := by
        rw [← hD]; exact Nat.mul_le_mul_right _ ((card_le_card hGH).trans hHc)
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hDn]

end W268b

namespace W268b
open Finset

lemma pow_ge_32 : ∀ L : ℕ, 10 ≤ L → 32 * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

lemma loglog_le (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (Nat.log 2 (Nat.log 2 n) + 1 : ℕ) := by
  set Lg := Nat.log 2 n
  set t := Nat.log 2 Lg
  have hnL : n < 2 ^ (Lg + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hLt : Lg < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self one_lt_two Lg
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.logb 2 n ≤ (Lg + 1 : ℕ) := by
    have : Real.logb 2 (n:ℝ) ≤ Real.logb 2 ((2:ℝ) ^ (Lg + 1)) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by exact_mod_cast hnL.le)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    exact this
  have h2 : ((Lg + 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ (t + 1) := by exact_mod_cast hLt
  have h3 : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos one_lt_two (by linarith)
  have := Real.logb_le_logb_of_le one_lt_two h3 (h1.trans h2)
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  exact_mod_cast this

lemma part1 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      0 < OMA.S_mo_302342.count n ∧ ∃ select : (Fin n → Bool) → Finset (Fin n),
        (∀ w, (select w).card = OMA.S_mo_302342.count n) ∧
        (∀ w, OMA.S_mo_302342.count n ≤
            (OMA.S_mo_302342.starts w (OMA.S_mo_302342.threshold n)).card →
          select w ⊆ OMA.S_mo_302342.starts w (OMA.S_mo_302342.threshold n)) ∧
        c * (OMA.S_mo_302342.count n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
          OMA.S_mo_302342.entropy select := by
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 10)] with n hn
  set Lg := Nat.log 2 n with hLg
  set t := OMA.S_mo_302342.threshold n with ht
  have htdef : t = Nat.log 2 Lg := rfl
  set m := OMA.S_mo_302342.count n with hm
  have hLg10 : 10 ≤ Lg := Nat.le_log_of_pow_le one_lt_two hn
  have hmdef : m = n / (8 * Lg) := by
    rw [hm, OMA.S_mo_302342.count, max_eq_right (by omega)]
  have h2Lg : 2 ^ Lg ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h32 := pow_ge_32 Lg hLg10
  have hm4 : 4 ≤ m := by
    rw [hmdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hmn : m * (8 * Lg) ≤ n := by rw [hmdef]; exact Nat.div_mul_le_self _ _
  have ht2 : 2 ^ t ≤ Lg := by rw [htdef]; exact Nat.pow_log_le_self 2 (by omega)
  have ht1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  set K := (t + 1) * m with hK
  have hKn : K ≤ n := by
    have : (t + 1) * m ≤ Lg * m := Nat.mul_le_mul_right _ (ht1.trans ht2)
    nlinarith
  have hmle : m ≤ n := by nlinarith
  have hC : 2 ^ K ≤ n.choose m := by
    have a : 2 ^ (t + 1) * m + m ≤ n := by
      have : 2 ^ (t + 1) ≤ 2 * Lg := by rw [pow_succ]; omega
      nlinarith
    have a' : 2 ^ (t + 1) * m ≤ n + 1 - m := by omega
    have b1 : (2 ^ (t + 1) * m) ^ m ≤ (n + 1 - m) ^ m := Nat.pow_le_pow_left a' m
    have b2 : (n + 1 - m) ^ m ≤ n.descFactorial m := Nat.pow_sub_le_descFactorial n m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at b2
    have b3 : m.factorial * n.choose m ≤ m ^ m * n.choose m :=
      Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    have b4 : (2 ^ (t + 1)) ^ m * m ^ m ≤ m ^ m * n.choose m := by
      rw [← mul_pow]; omega
    have hpos : 0 < m ^ m := by positivity
    rw [hK, pow_mul]
    rw [mul_comm] at b4
    exact Nat.le_of_mul_le_mul_left b4 hpos
  set T := powersetCard m (univ : Finset (Fin n)) with hT
  have hTne : T.Nonempty := powersetCard_nonempty.2 (by simpa using hmle)
  have hTc : T.card = n.choose m := by simp [hT]
  obtain ⟨f, hfT, hff⟩ := balanced (A := Fin n → Bool) T hTne
  let select : (Fin n → Bool) → Finset (Fin n) := fun w =>
    if h : m ≤ (OMA.S_mo_302342.starts w t).card then
      Classical.choose (Finset.exists_subset_card_eq h) else f w
  have hsel_card : ∀ w, (select w).card = m := by
    intro w
    simp only [select]
    split_ifs with h
    · exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).2
    · exact (mem_powersetCard.1 (hfT w)).2
  have hsel_sub : ∀ w, m ≤ (OMA.S_mo_302342.starts w t).card →
      select w ⊆ OMA.S_mo_302342.starts w t := by
    intro w h
    simp only [select, dif_pos h]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  refine ⟨by omega, select, hsel_card, hsel_sub, ?_⟩
  have hprob : ∀ S, OMA.S_mo_302342.probability select S ≤ 3 / (2:ℝ) ^ K := by
    intro S
    unfold OMA.S_mo_302342.probability
    by_cases hS : S.card = m
    · have hsub : (univ.filter fun w : Fin n → Bool => select w = S) ⊆
          (univ.filter fun w : Fin n → Bool => S ⊆ OMA.S_mo_302342.starts w t) ∪
          (univ.filter fun w : Fin n → Bool => f w = S) := by
        intro w hw
        simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
        by_cases h : m ≤ (OMA.S_mo_302342.starts w t).card
        · left; rw [← hw]; exact hsel_sub w h
        · right; rw [← hw]; simp only [select, dif_neg h]
      have c1 := (card_le_card hsub).trans (card_union_le _ _)
      have c2 := fiber_starts (t := t) S
      rw [hS, ← hK] at c2
      have c3 := hff S
      rw [hTc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c3
      have r1 : ((univ.filter fun w : Fin n → Bool => select w = S).card : ℝ) ≤
          ((univ.filter fun w : Fin n → Bool => S ⊆ OMA.S_mo_302342.starts w t).card : ℝ) +
          ((univ.filter fun w : Fin n → Bool => f w = S).card : ℝ) := by exact_mod_cast c1
      have r2 : ((univ.filter fun w : Fin n → Bool => S ⊆ OMA.S_mo_302342.starts w t).card : ℝ)
          * (2:ℝ) ^ K ≤ (2:ℝ) ^ n := by exact_mod_cast c2
      have r3 : ((univ.filter fun w : Fin n → Bool => f w = S).card : ℝ) ≤
          (((2 ^ n / n.choose m : ℕ) : ℝ)) + 1 := by exact_mod_cast c3
      have r4 : (((2 ^ n / n.choose m : ℕ) : ℝ)) * (2:ℝ) ^ K ≤ (2:ℝ) ^ n := by
        have : (2 ^ n / n.choose m) * 2 ^ K ≤ 2 ^ n :=
          (Nat.mul_le_mul_left _ hC).trans (Nat.div_mul_le_self _ _)
        exact_mod_cast this
      have r5 : (2:ℝ) ^ K ≤ (2:ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hKn
      have hpK : (0:ℝ) < 2 ^ K := by positivity
      have hpn : (0:ℝ) < 2 ^ n := by positivity
      rw [div_le_div_iff₀ hpn hpK]
      nlinarith
    · have : (univ.filter fun w : Fin n → Bool => select w = S) = ∅ := by
        apply Finset.filter_false_of_mem
        intro w _ hw
        exact hS (hw ▸ hsel_card w)
      rw [this]; simp; positivity
  have hE := ent_ge select (3 / (2:ℝ) ^ K) (by positivity) hprob
  have hlog : Real.logb 2 (3 / (2:ℝ) ^ K) ≤ 2 - K := by
    rw [Real.logb_div (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
    have : Real.logb 2 3 ≤ Real.logb 2 4 :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
    have h4 : Real.logb 2 (4:ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    linarith
  have hLL := loglog_le n (by omega)
  rw [← htdef] at hLL
  have hKr : (K : ℝ) = ((t:ℝ) + 1) * m := by rw [hK]; push_cast; ring
  have hm4r : (4:ℝ) ≤ m := by exact_mod_cast hm4
  have hLLr : Real.logb 2 (Real.logb 2 (n:ℝ)) ≤ (t:ℝ) + 1 := by exact_mod_cast hLL
  have ht0 : (0:ℝ) ≤ t := by positivity
  nlinarith

end W268b

theorem OMA.solution : type_of% @OMA.S_mo_302342.main :=
  ⟨W268b.part1, W268b.part2⟩
