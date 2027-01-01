import OMAStatements.S_oeis_a390217_c2
import Mathlib

/-!
Route. Part (i) is this edition's: the map `phi` sends a multiplicity table m to the multiset
with m j c copies of (j + 1, c); it is injective (the count of (j + 1, c) in phi m is m j c),
every colored partition of n is phi of the table of its counts (each count is at most the number
of parts, hence at most n, and every part lies in 1..n), and phi turns the two weighted sums of
the table into the sum of parts and the color sum (`sum_map_phi`). So the colored partitions
counted by `count n` are the image of the tables counted by `a n` (`count_eq`).

Part (ii) is the earlier edition's proof on upstream (proofs/oeis-a390217.lean), copied
unchanged as `parent_part`, inside a namespace and referring to this statement's namespace.
Credit: that proof was landed by @Cameron-Lyons (site receipt 164805, 2026-12-29) after
@AShahver's first proof (upstream PR 22476), and names its own source (proofs/oeis-a389343.lean at
commit 4b85fd07).
-/

namespace OMA.P_oeis_a390217_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b85fd0737474990d43daa318e473060b764126b/proofs/oeis-a389343.lean (geometric factors and coefficient extraction)
open OMA.S_oeis_a390217_c2 Finset PowerSeries

abbrev PS := PowerSeries ℂ

/-- Truncation of a geometric factor. -/
lemma geom (n j : ℕ) (z : ℂ) : (X : PS) ^ (n + 1) ∣
    (∑ k : Fin (n + 1), (C z * X ^ (j + 1) : PS) ^ k.val) - (1 - C z * X ^ (j + 1))⁻¹ := by
  let y : PS := C z * X ^ (j + 1)
  change _ ∣ (∑ k : Fin (n + 1), y ^ k.val) - (1 - y)⁻¹
  rw [Fin.sum_univ_eq_sum_range]
  have hc : constantCoeff (1 - y) ≠ 0 := by simp [y, pow_succ]
  have e := (eq_mul_inv_iff_mul_eq hc).2 (geom_sum_mul_neg y (n + 1))
  rw [e, sub_mul, one_mul, sub_sub_cancel_left, dvd_neg]
  apply Dvd.dvd.mul_right
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [y, pow_succ])) _

/-- Transport the product through the quotient by the truncation ideal. -/
lemma prod_dvd {ι : Type*} [Fintype ι] (r : PS) (f g : ι → PS) (h : ∀ i, r ∣ f i - g i) :
    r ∣ (∏ i, f i) - ∏ i, g i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at *
  simpa only [map_prod] using prod_congr rfl (fun i _ => h i)

noncomputable def F (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 4, ∑ k : Fin (n + 1), (C (z ^ c.val) * X ^ (j.val + 1)) ^ k.val

noncomputable def G (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 4, (1 - C (z ^ c.val) * X ^ (j.val + 1))⁻¹

lemma coeff_eq (n : ℕ) (z : ℂ) : coeff n (F n z) = coeff n (G n z) := by
  have hd : (X : PS) ^ (n + 1) ∣ F n z - G n z :=
    prod_dvd _ _ _ fun j => prod_dvd _ _ _ fun c => geom n j.val _
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)

lemma expand (n : ℕ) (z : ℂ) : coeff n (F n z) =
    ∑ m : Fin n → Fin 4 → Fin (n + 1),
      if (∑ j : Fin n, ∑ c : Fin 4, (j.val + 1) * (m j c).val) = n then
        z ^ (∑ j : Fin n, ∑ c : Fin 4, c.val * (m j c).val) else 0 := by
  simp only [F, Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib, ← map_prod,
    prod_pow_eq_pow_sum, coeff_C_mul_X_pow, eq_comm]

lemma fourth (q : ℂ) (hq : q ^ 2 = -1) : q ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, hq]
  norm_num

lemma periodic (q : ℂ) (hq : q ^ 4 = 1) (c : ℕ) : q ^ c = q ^ (c % 4) := by
  conv_lhs => rw [← Nat.mod_add_div c 4]
  rw [pow_add, pow_mul, hq, one_pow, mul_one]

lemma fourth_filter (c : ℕ) :
    1 + Complex.I ^ c + (-1 : ℂ) ^ c + (-Complex.I) ^ c = if c % 4 = 0 then 4 else 0 := by
  have hi := fourth Complex.I Complex.I_sq
  have hni := fourth (-Complex.I) (by simp [Complex.I_sq])
  rw [periodic Complex.I hi, periodic (-1 : ℂ) (by norm_num), periodic (-Complex.I) hni]
  have hlt : c % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases c % 4 <;> norm_num [pow_succ, Complex.I_mul_I]

lemma sign (j : ℕ) :
    (∏ c : Fin 4, (1 - C ((-1 : ℂ) ^ c.val) * (X : PS) ^ (j + 1))⁻¹) =
      ((1 - (X : PS) ^ (2 * (j + 1)))⁻¹) ^ 2 := by
  rw [Fin.prod_univ_four,Nat.mul_comm 2,pow_mul]
  norm_num
  rw [←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev]
  rw [sq ((1-((X:PS)^(j+1))^2)⁻¹),←PowerSeries.mul_inv_rev]
  congr 1
  ring

lemma quad (q : ℂ) (hq : q^2 = -1) (j : ℕ) :
    (∏ c : Fin 4, (1 - C (q ^ c.val) * (X : PS) ^ (j + 1))⁻¹) =
      (1 - (X : PS) ^ (4 * (j + 1)))⁻¹ := by
  have h : (C q : PS)^2 = -1 := by rw [← map_pow,hq,map_neg,map_one]
  have h3 : q^3 = -q := by rw [pow_succ,hq,neg_one_mul]
  rw [Fin.prod_univ_four,Nat.mul_comm 4,pow_mul]
  norm_num [hq,h3]
  rw [←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev]
  congr 1
  let Y := (X : PS) ^ (j+1)
  change (1+C q*Y)*((1+Y)*((1-C q*Y)*(1-Y)))=1-Y^4
  linear_combination (Y^4-Y^2)*h

theorem parent_part : ∀ n : ℕ,
    (a n : ℂ) = (1 / 4 : ℂ) * PowerSeries.coeff n
      ((∏ j ∈ Finset.range n, ((1 - (PowerSeries.X : PowerSeries ℂ) ^ (j + 1))⁻¹) ^ 4) +
       (∏ j ∈ Finset.range n, ((1 - (PowerSeries.X : PowerSeries ℂ) ^ (2 * (j + 1)))⁻¹) ^ 2) +
       2 * (∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (4 * (j + 1)))⁻¹)) := by
  intro n
  have h : coeff n (F n 1) + coeff n (F n Complex.I) + coeff n (F n (-1)) +
      coeff n (F n (-Complex.I)) = 4*(a n:ℂ) := by
    simp only [expand,←sum_add_distrib,a,natCast_card_filter,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all [fourth_filter]
  rw [prod_range,prod_range,prod_range,map_add,map_add,two_mul,map_add]
  simp only [coeff_eq,G,sign,quad Complex.I Complex.I_sq,quad (-Complex.I) (by simp [Complex.I_sq])] at h
  simp only [one_pow,map_one,one_mul,prod_const,card_univ,Fintype.card_fin] at h
  linear_combination -h / 4

open Finset in
def phi {n : ℕ} (m : Fin n → Fin 4 → Fin (n + 1)) : Multiset (ℕ × Fin 4) :=
  ∑ j : Fin n, ∑ c : Fin 4, Multiset.replicate (m j c).val (j.val + 1, c)

theorem sum_map_phi {n : ℕ} (m : Fin n → Fin 4 → Fin (n + 1)) (f : ℕ × Fin 4 → ℕ) :
    ((phi m).map f).sum = ∑ j : Fin n, ∑ c : Fin 4, (m j c).val * f (j.val + 1, c) := by
  have h1 : ∀ x : Multiset (ℕ × Fin 4),
      (x.map f).sum = (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) x :=
    fun _ => rfl
  rw [h1, phi, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun c _ => ?_
  simp [Multiset.map_replicate, Multiset.sum_replicate]

theorem count_phi {n : ℕ} (m : Fin n → Fin 4 → Fin (n + 1)) (j : Fin n) (c : Fin 4) :
    (phi m).count (j.val + 1, c) = (m j c).val := by
  simp [phi, Multiset.count_sum', Multiset.count_replicate, Fin.val_inj, ite_and]

theorem phi_injective (n : ℕ) : Function.Injective (@phi n) := by
  intro m m' h
  funext j c
  apply Fin.ext
  rw [← count_phi m j c, ← count_phi m' j c, h]

theorem mem_phi {n : ℕ} (m : Fin n → Fin 4 → Fin (n + 1)) (x : ℕ × Fin 4) (hx : x ∈ phi m) :
    0 < x.1 ∧ x.1 ≤ n := by
  simp only [phi, Multiset.mem_sum, Finset.mem_univ, true_and] at hx
  obtain ⟨j, c, hc⟩ := hx
  rw [(Multiset.eq_of_mem_replicate hc)]
  exact ⟨Nat.succ_pos _, j.isLt⟩

theorem count_eq (n : ℕ) : count n = a n := by
  classical
  let S := Finset.univ.filter (fun m : Fin n → Fin 4 → Fin (n + 1) =>
    (∑ j : Fin n, ∑ c : Fin 4, (j.val + 1) * (m j c).val) = n ∧
    (∑ j : Fin n, ∑ c : Fin 4, c.val * (m j c).val) % 4 = 0)
  have hset : {s : Multiset (ℕ × Fin 4) | IsColoredPartition n s ∧ colorSum s % 4 = 0} =
      (S.image phi : Set (Multiset (ℕ × Fin 4))) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_image, coe_filter, mem_univ, true_and, Set.mem_image, S]
    constructor
    · rintro ⟨⟨hpos, hsum⟩, hcol⟩
      have hle : ∀ x ∈ s, x.1 ≤ n := by
        intro x hx
        rw [← hsum]
        exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hx)
      have hcard : ∀ x, s.count x ≤ n := by
        intro x
        calc s.count x ≤ Multiset.card s := Multiset.count_le_card x s
          _ = (s.map fun _ => 1).sum := by simp
          _ ≤ (s.map Prod.fst).sum := Multiset.sum_map_le_sum_map _ _ fun y hy => hpos y hy
          _ = n := hsum
      let m : Fin n → Fin 4 → Fin (n + 1) := fun j c =>
        ⟨s.count (j.val + 1, c), Nat.lt_succ_of_le (hcard _)⟩
      have hm : phi m = s := by
        ext ⟨k, c⟩
        by_cases hk : 1 ≤ k ∧ k ≤ n
        · obtain ⟨j, rfl⟩ : ∃ j : Fin n, k = j.val + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
          rw [count_phi]
        · have h0 : s.count (k, c) = 0 := by
            rw [Multiset.count_eq_zero]
            intro hx
            have h1 := hpos _ hx
            have h2 := hle _ hx
            simp only at h1 h2
            omega
          rw [h0, Multiset.count_eq_zero]
          intro hx
          have h1 := mem_phi m _ hx
          simp only at h1
          exact hk ⟨h1.1, h1.2⟩
      refine ⟨m, ⟨?_, ?_⟩, hm⟩
      · have h := sum_map_phi m Prod.fst
        rw [hm, hsum] at h
        exact (sum_congr rfl fun j _ => sum_congr rfl fun c _ => mul_comm _ _).trans h.symm
      · have h := sum_map_phi m fun x => (x.2 : ℕ)
        rw [hm] at h
        rw [colorSum, h] at hcol
        convert hcol using 2
        exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => mul_comm _ _
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨fun x hx => (mem_phi m x hx).1, ?_⟩, ?_⟩
      · rw [sum_map_phi]
        exact (sum_congr rfl fun j _ => sum_congr rfl fun c _ => mul_comm _ _).trans h1
      · rw [colorSum, sum_map_phi]
        convert h2 using 2
        exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => mul_comm _ _
  rw [count, hset, Set.ncard_coe_finset, card_image_of_injective _ (phi_injective n)]
  rfl


end OMA.P_oeis_a390217_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a390217_c2.main :=
  ⟨OMA.P_oeis_a390217_c2.count_eq, OMA.P_oeis_a390217_c2.parent_part⟩
