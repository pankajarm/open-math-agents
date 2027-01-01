import OMAStatements.S_mo_111747_c2
import Mathlib

namespace MO111747Aux

open scoped Pointwise

lemma smul_box {d : ℕ} (a b : Fin d → ℝ) (c : ℝ) (hc : 0 < c) :
    c • OMA.S_mo_111747_c2.box a b = Set.univ.pi fun i => Set.Icc (c * a i) (c * b i) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [OMA.S_mo_111747_c2.box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [le_inv_mul_iff₀ hc, inv_mul_le_iff₀ hc]

lemma cast_toNat (x : ℤ) (hx : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hx

lemma card_Icc_int (u v : ℝ) (huv : u ≤ v) :
    (Nat.card {k : ℤ // (k : ℝ) ∈ Set.Icc u v} : ℝ) = ((⌊v⌋ - ⌈u⌉ + 1 : ℤ) : ℝ) := by
  have e : {k : ℤ // (k : ℝ) ∈ Set.Icc u v} ≃ {k : ℤ // k ∈ Finset.Icc ⌈u⌉ ⌊v⌋} :=
    Equiv.subtypeEquivRight fun k => by
      simp only [Set.mem_Icc, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  have h : ⌈u⌉ ≤ ⌊v⌋ + 1 := by
    have h1 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    have h2 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
    have : (⌈u⌉ : ℝ) < (⌊v⌋ + 1 : ℤ) + 1 := by push_cast; linarith
    exact_mod_cast (Int.lt_add_one_iff.mp (by exact_mod_cast this))
  rw [cast_toNat _ (by omega)]
  push_cast; ring

lemma card_Ioo_int (u v : ℝ) (huv : u < v) :
    (Nat.card {k : ℤ // (k : ℝ) ∈ Set.Ioo u v} : ℝ) = ((⌈v⌉ - ⌊u⌋ - 1 : ℤ) : ℝ) := by
  have e : {k : ℤ // (k : ℝ) ∈ Set.Ioo u v} ≃ {k : ℤ // k ∈ Finset.Ioo ⌊u⌋ ⌈v⌉} :=
    Equiv.subtypeEquivRight fun k => by
      simp only [Set.mem_Ioo, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ioo]
  have h : ⌊u⌋ < ⌈v⌉ := by
    have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    have h2 : v ≤ (⌈v⌉ : ℝ) := Int.le_ceil v
    exact_mod_cast (show (⌊u⌋ : ℝ) < ⌈v⌉ by linarith)
  rw [cast_toNat _ (by omega)]

lemma count_pi {d : ℕ} (S : Fin d → Set ℝ) :
    Nat.card {z : Fin d → ℤ // (fun i => (z i : ℝ)) ∈ Set.univ.pi S} =
      ∏ i, Nat.card {k : ℤ // (k : ℝ) ∈ S i} := by
  have e : {z : Fin d → ℤ // (fun i => (z i : ℝ)) ∈ Set.univ.pi S} ≃
      {z : Fin d → ℤ // ∀ i, (z i : ℝ) ∈ S i} :=
    Equiv.subtypeEquivRight fun z => by simp [Set.mem_pi]
  rw [Nat.card_congr (e.trans (Equiv.subtypePiEquivPi (p := fun i (k : ℤ) => (k : ℝ) ∈ S i))), Nat.card_pi]

end MO111747Aux

open MO111747Aux in
theorem OMA.solution : type_of% @OMA.S_mo_111747_c2.main := by
  intro d a b hab n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ∀ i, (n : ℝ) * a i < n * b i := fun i => mul_lt_mul_of_pos_left (hab i) hn'
  rw [smul_box a b _ hn']
  constructor
  · unfold OMA.S_mo_111747_c2.latticeCount
    rw [count_pi, OMA.S_mo_111747_c2.L]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [card_Icc_int _ _ (hlt i).le]
    push_cast; ring
  · unfold OMA.S_mo_111747_c2.latticeCount
    rw [interior_pi_set Set.finite_univ]
    simp only [interior_Icc]
    rw [count_pi, OMA.S_mo_111747_c2.L]
    push_cast
    have : ((-1 : ℝ)) ^ d = ∏ _i : Fin d, (-1 : ℝ) := by simp
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [card_Ioo_int _ _ (hlt i)]
    have h1 : ⌊-(n : ℝ) * b i⌋ = -⌈(n : ℝ) * b i⌉ := by rw [neg_mul, Int.floor_neg]
    have h2 : ⌈-(n : ℝ) * a i⌉ = -⌊(n : ℝ) * a i⌋ := by rw [neg_mul, Int.ceil_neg]
    rw [h1, h2]
    push_cast; ring
