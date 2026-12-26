import OMAStatements.S_mo_115580
import Mathlib

namespace OMA_H_S
open Filter Topology OMA.S_mo_115580
open scoped Nat.Prime

lemma level (x n m : ℕ) (h2 : 2 ≤ n) (hnm : n ≤ m) (h : n.primeCounting = m.primeCounting) :
    F m = F n + ((m : ℤ) - n) * (-1) ^ n.primeCounting := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : n.primeCounting ≤ m.primeCounting := Nat.monotone_primeCounting hm
    have h3 : m.primeCounting ≤ (m+1).primeCounting := Nat.monotone_primeCounting (by omega)
    have e : m.primeCounting = n.primeCounting := by omega
    have e' : (m+1).primeCounting = n.primeCounting := by omega
    have hs : F (m+1) = F m + (-1) ^ (m+1).primeCounting := by
      unfold F
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, ih e.symm, e']
    push_cast
    ring

lemma c1 (x : ℕ) (s : Finset ℤ) : hits x s ≤ s.card * (x.primeCounting + 1) := by
  unfold hits
  rw [← Finset.card_range (x.primeCounting + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (F n, n.primeCounting))
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨hn.2, Nat.lt_succ_of_le (Nat.monotone_primeCounting hn.1.2)⟩
  · intro n hn m hm h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn hm
    simp only [Prod.mk.injEq] at h
    rcases le_total n m with hl | hl
    · have := level x n m hn.1.1 hl h.2
      rw [h.1] at this
      have h0 : ((m : ℤ) - n) * (-1) ^ n.primeCounting = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · omega
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
    · have := level x m n hm.1.1 hl h.2.symm
      rw [h.1] at this
      have h0 : ((n : ℤ) - m) * (-1) ^ m.primeCounting = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · omega
      · exact absurd h0 (pow_ne_zero _ (by norm_num))

lemma logT : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma key (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : Tendsto (fun x => g x / Real.log x) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => g x * ((x.primeCounting : ℝ) + 1) / x) atTop (𝓝 0) := by
  have hb : ∀ᶠ x : ℕ in atTop, ((x.primeCounting : ℝ) + 1) * Real.log x / x ≤ Real.log 4 + 2 := by
    have h1 := tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
    have h2 : Tendsto (fun x : ℕ => Real.log x / x) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1, h2.eventually_le_const (show (0:ℝ) < 1 by norm_num),
      eventually_ge_atTop 2] with x hx hx2 hx3
    rw [Nat.floor_natCast] at hx
    have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    rw [le_div_iff₀ hl] at hx
    rw [div_le_iff₀ hx0] at hx2 ⊢
    nlinarith
  refine squeeze_zero' (g := fun x => (g x / Real.log x) * (Real.log 4 + 2)) ?_ ?_ ?_
  · filter_upwards with x
    have := hg x
    positivity
  · filter_upwards [hb, eventually_ge_atTop 2] with x hx hx3
    have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have e : g x * ((x.primeCounting : ℝ) + 1) / x =
        (g x / Real.log x) * (((x.primeCounting : ℝ) + 1) * Real.log x / x) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hx (div_nonneg (hg x) hl.le)
  · simpa using h.mul_const (Real.log 4 + 2)

lemma c2 (s : ℕ → Finset ℤ)
    (h : Tendsto (fun x ↦ ((s x).card : ℝ) / Real.log x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (hits x (s x) : ℝ) / x) atTop (𝓝 0) := by
  refine squeeze_zero (fun x => by positivity) (fun x => ?_)
    (key (fun x => ((s x).card : ℝ)) (fun x => by positivity) h)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast c1 x (s x)

lemma cnt (L q c : ℕ) (hq : 0 < q) :
    |(q:ℤ) * ((Finset.range L).filter (fun j => j ≡ c [MOD q])).card - L| ≤ q := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card L hq]
  have h1 := Nat.div_add_mod L q
  have h2 := Nat.mod_lt L hq
  have h3 : (q:ℤ) * (L/q : ℕ) + (L % q : ℕ) = L := by exact_mod_cast h1
  generalize L / q = d at h3 ⊢
  generalize L % q = m at h2 h3 ⊢
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> nlinarith

lemma block (x q k : ℕ) (r : ℤ) (hq : 0 < q) :
    |(q:ℤ) * (((Finset.Icc 2 x).filter (fun n => n.primeCounting = k)).filter
        (fun n => (q:ℤ) ∣ F n - r)).card -
      ((Finset.Icc 2 x).filter (fun n => n.primeCounting = k)).card| ≤ q := by
  set S := (Finset.Icc 2 x).filter (fun n => n.primeCounting = k) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  set a := S.min' h with ha
  set b := S.max' h with hb
  have ham := S.min'_mem h
  have hbm := S.max'_mem h
  rw [← ha] at ham
  rw [← hb] at hbm
  have hab : a ≤ b := S.min'_le _ hbm
  simp only [hS, Finset.mem_filter, Finset.mem_Icc] at ham hbm
  have hSe : S = (Finset.range (b + 1 - a)).image (fun j => a + j) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      have h1 := S.min'_le _ hn
      have h2 := S.le_max' _ hn
      rw [← ha] at h1
      rw [← hb] at h2
      exact ⟨n - a, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [hS, Finset.mem_filter, Finset.mem_Icc]
      have h1 : a.primeCounting ≤ (a+j).primeCounting := Nat.monotone_primeCounting (by omega)
      have h2 : (a+j).primeCounting ≤ b.primeCounting := Nat.monotone_primeCounting (by omega)
      omega
  set e : ℤ := (-1) ^ k with he
  have hee : e * e = 1 := by
    rw [he, ← mul_pow]; norm_num
  set c : ℕ := (((r - F a) * e) % q).toNat with hc
  have hcz : (c:ℤ) = ((r - F a) * e) % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hiff : ∀ j ∈ Finset.range (b+1-a), ((q:ℤ) ∣ F (a+j) - r ↔ j ≡ c [MOD q]) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : a.primeCounting ≤ (a+j).primeCounting := Nat.monotone_primeCounting (by omega)
    have h2 : (a+j).primeCounting ≤ b.primeCounting := Nat.monotone_primeCounting (by omega)
    have hF := level x a (a+j) ham.1.1 (by omega) (by omega)
    rw [ham.2, ← he] at hF
    push_cast at hF
    have hF' : F (a+j) - r = e * ((j:ℤ) - (r - F a) * e) := by
      rw [hF]; linear_combination (r - F a) * hee
    rw [← Int.natCast_modEq_iff, hcz]
    have hu : IsUnit e := IsUnit.of_mul_eq_one e hee
    rw [hF', hu.dvd_mul_left]
    constructor
    · intro hd
      exact ((Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.2 (by
        have := hd
        exact this))).symm
    · intro hm
      exact Int.modEq_iff_dvd.1 (hm.trans (Int.mod_modEq _ _)).symm
  have hinj : Function.Injective (fun j => a + j) := fun _ _ h => Nat.add_left_cancel h
  rw [hSe, Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj, Finset.filter_congr hiff, Finset.card_range]
  exact cnt _ _ _ hq

lemma c4 (x q : ℕ) (r : ℤ) (hx : 1 ≤ x) (hq : 0 < q) :
    |(q : ℤ) * residues x q r - ((x : ℤ) - 1)| ≤ ((x.primeCounting : ℤ) + 1) * q := by
  have hm : ∀ n ∈ Finset.Icc 2 x, n.primeCounting ∈ Finset.range (x.primeCounting+1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.monotone_primeCounting hn.2))
  have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 2 x)
    (f := Nat.primeCounting) (t := Finset.range (x.primeCounting+1)) hm
  have h2 := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.Icc 2 x).filter (fun n => (q:ℤ) ∣ F n - r))
    (f := Nat.primeCounting) (t := Finset.range (x.primeCounting+1))
    (fun n hn => hm n (Finset.mem_filter.1 hn).1)
  have h3 : ((x:ℤ) - 1) = ((Finset.Icc 2 x).card : ℤ) := by
    rw [Nat.card_Icc]; omega
  rw [h3]
  unfold residues
  rw [h2, h1]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (q:ℤ)) (fun k _ => ?_)).trans (le_of_eq (by simp))
  rw [Finset.filter_comm]
  exact block x q k r hq

lemma c6 (n : ℕ) (hn : 1 ≤ n) :
    F n = (-1 : ℤ) ^ n.primeCounting * (n + 1) - 2 - 2 * A n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : Nat.primeCounting 1 = 0 := by decide
    simp [F, A, this]
  | succ n hn ih =>
    have hs : F (n+1) = F n + (-1) ^ (n+1).primeCounting := by
      unfold F
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hi : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) :=
      (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm
    have hpc : (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
    by_cases hp : (n+1).Prime
    · have ha : A (n+1) = A n + (-1) ^ (n+1).primeCounting * ((n:ℤ)+1) := by
        unfold A
        rw [hi, Finset.filter_insert, if_pos hp, Finset.sum_insert (by simp)]
        push_cast; ring
      rw [if_pos hp] at hpc
      rw [hs, ha, ih, hpc, pow_succ]
      push_cast; ring
    · have ha : A (n+1) = A n := by
        unfold A
        rw [hi, Finset.filter_insert, if_neg hp]
      rw [if_neg hp, add_zero] at hpc
      rw [hs, ha, ih, hpc]
      push_cast; ring

lemma bnd (x : ℕ) (hx : 1 ≤ x) : |F x| ≤ (x:ℤ) - 1 := by
  unfold F
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_pow]
  omega

lemma c7a (x : ℕ) (hx : 1 ≤ x) :
    abs (abs (F x) - abs ((x:ℤ) - 2 * abs (A x))) ≤ 3 := by
  have h := c6 x hx
  have hb := bnd x hx
  rcases neg_one_pow_eq_or ℤ x.primeCounting with e | e <;> rw [e] at h <;>
    rcases abs_cases (A x) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases abs_cases (F x) with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    rcases abs_cases ((x:ℤ) - 2 * |A x|) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    rw [abs_le] <;> constructor <;> omega

lemma c7 : Tendsto (fun x : ℕ ↦ (F x : ℝ) / x) atTop (𝓝 0) ↔
      Tendsto (fun x : ℕ ↦ 2 * |(A x : ℝ)| / x) atTop (𝓝 1) := by
  have h3 : Tendsto (fun x : ℕ => (3:ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 3
  have hr : ∀ x : ℕ, 1 ≤ x →
      abs (abs ((F x : ℝ) / x) - abs (2 * abs (A x : ℝ) / x - 1)) ≤ 3 / x := by
    intro x hx
    have hx0 : (0:ℝ) < x := by exact_mod_cast hx
    have h : abs (abs (F x:ℝ) - abs ((x:ℝ) - 2 * abs (A x:ℝ))) ≤ 3 := by exact_mod_cast c7a x hx
    have e : 2 * |(A x : ℝ)| / x - 1 = -(((x:ℝ) - 2 * |(A x:ℝ)|) / x) := by
      field_simp; ring
    rw [e, abs_neg, abs_div, abs_div, abs_of_pos hx0, ← sub_div, abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_right h hx0.le
  have hd : Tendsto (fun x : ℕ => abs ((F x : ℝ) / x) - abs (2 * abs (A x : ℝ) / x - 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact hr x hx
  rw [tendsto_zero_iff_abs_tendsto_zero, ← tendsto_sub_nhds_zero_iff (x := (1:ℝ)),
    tendsto_zero_iff_abs_tendsto_zero (fun x : ℕ => 2 * |(A x : ℝ)| / x - 1)]
  constructor
  · intro h
    have := h.sub hd
    rw [sub_zero] at this
    exact this.congr (fun x => by simp [Function.comp])
  · intro h
    have := h.add hd
    rw [add_zero] at this
    exact this.congr (fun x => by simp [Function.comp])

end OMA_H_S

open Filter Topology OMA.S_mo_115580 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_115580.main := by
  refine ⟨c1, c2, ?_, c4, ?_, c6, c7⟩
  · intro t ht
    apply c2
    have h1 : Tendsto (fun x : ℕ => 2 * ((t x : ℝ) / Real.log x) + 1 / Real.log x) atTop (𝓝 0) := by
      have := (ht.const_mul 2).add (logT.inv_tendsto_atTop)
      simpa [one_div] using this
    refine h1.congr (fun x => ?_)
    have : (Finset.Icc (-(t x : ℤ)) (t x)).card = 2 * t x + 1 := by
      rw [Int.card_Icc]; omega
    rw [this]; push_cast; ring
  · intro q r hq h
    have hk := key (fun x => (q x : ℝ)) (fun x => by positivity) h
    have h1 : Tendsto (fun x : ℕ => (1:ℝ) / x) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 := hk.add h1
    rw [add_zero] at h2
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : (0:ℝ) < x := by exact_mod_cast hx
    have h4 := c4 x (q x) (r x) hx (hq x)
    have h5 : |(q x : ℝ) * residues x (q x) (r x) - ((x : ℝ) - 1)| ≤
        ((x.primeCounting : ℝ) + 1) * q x := by exact_mod_cast h4
    rw [Real.norm_eq_abs, div_sub_one hx0.ne', abs_div, abs_of_pos hx0, ← add_div]
    apply div_le_div_of_nonneg_right _ hx0.le
    rw [abs_le] at h5 ⊢
    constructor <;> nlinarith [h5.1, h5.2]
