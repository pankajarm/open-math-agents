import OMAStatements.S_arxiv_2609_31330_c2
import Mathlib

namespace CubicLog

open OMA.S_arxiv_2609_31330_c2

variable {p : ℕ} [hp : Fact p.Prime]

lemma cast_ne {a : ℤ} (h : ¬ (p : ℤ) ∣ a) : (a : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma ne_iff {a : ℤ} : ¬ (p : ℤ) ∣ a ↔ (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

omit hp in
lemma three_mul (h3 : p % 3 = 1) : 3 * ((p - 1) / 3) = p - 1 := by omega

lemma exists_gen : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧ ∀ x, ∃ k : ℕ, g ^ k = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_, fun x => ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  · exact (mem_powers_iff_mem_zpowers.mpr (hg x))

lemma cube_iff (h3 : p % 3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    (∃ b : ZMod p, b ^ 3 = x) ↔ x ^ ((p - 1) / 3) = 1 := by
  have hp1 := hp.out.one_lt
  constructor
  · rintro ⟨b, rfl⟩
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    rw [← pow_mul, three_mul h3, ZMod.pow_card_sub_one_eq_one hb]
  · intro h
    obtain ⟨g, hg, hgen⟩ := exists_gen (p := p)
    obtain ⟨k, hk⟩ := hgen (Units.mk0 x hx)
    have h1 : g ^ (k * ((p - 1) / 3)) = 1 := by
      rw [pow_mul, hk]; ext; simpa using h
    have h2' := orderOf_dvd_of_pow_eq_one h1
    have h2 : 3 * ((p - 1) / 3) ∣ k * ((p - 1) / 3) := by
      rw [hg] at h2'; rwa [three_mul h3]
    have hpos : 0 < (p - 1) / 3 := by omega
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hpos h2
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have := congrArg (Units.val) hk
    rw [Units.val_mk0] at this
    rw [← this, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]

lemma three_values {ω x : ZMod p} (hω : IsPrimitiveRoot ω 3) (hx : x ^ 3 = 1) :
    x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
  have h1 : ω ^ 3 = 1 := hω.pow_eq_one
  have h2 : ω ≠ 1 := hω.ne_one (by norm_num)
  have h3 : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)
  have : (x - 1) * ((x - ω) * (x - ω ^ 2)) = 0 := by
    linear_combination hx - h1 + (x - x ^ 2) * h3 + x * h1
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))

lemma pow_inj {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {m n : ZMod 3}
    (h : ω ^ m.val = ω ^ n.val) : m = n :=
  ZMod.val_injective 3 (hω.pow_inj (ZMod.val_lt m) (ZMod.val_lt n) h)

lemma pow_add' {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) (m n : ZMod 3) :
    ω ^ (m + n).val = ω ^ m.val * ω ^ n.val := by
  rw [← pow_add, ZMod.val_add, ← pow_mod_orderOf ω (m.val + n.val), ← hω.eq_orderOf]

lemma spec (h3 : p % 3 = 1) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : cubicSymbol p a = ω ^ (cubicLog p ω a).val := by
  have hc : cubicSymbol p a ^ 3 = 1 := by
    rw [cubicSymbol, if_pos h3, ← pow_mul, mul_comm, three_mul h3,
      ZMod.pow_card_sub_one_eq_one (cast_ne ha)]
  have hv : (2 : ZMod 3).val = 2 := rfl
  unfold cubicLog
  split_ifs with h1 h2
  · simpa using h1
  · simpa [ZMod.val_one] using h2
  · rw [hv]
    rcases three_values hω hc with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h

lemma log_mul (h3 : p % 3 = 1) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    cubicLog p ω (a * b) = cubicLog p ω a + cubicLog p ω b := by
  have hab : ¬ (p : ℤ) ∣ a * b := by
    rw [ne_iff]; push_cast; exact mul_ne_zero (cast_ne ha) (cast_ne hb)
  apply pow_inj hω
  rw [pow_add' hω, ← spec h3 hω ha, ← spec h3 hω hb, ← spec h3 hω hab]
  simp only [cubicSymbol, if_pos h3]
  push_cast
  exact mul_pow _ _ _

lemma log_one {ω : ZMod p} : cubicLog p ω 1 = 0 := by
  have : cubicSymbol p 1 = 1 := by unfold cubicSymbol; split_ifs <;> simp
  rw [cubicLog, if_pos this]

lemma prod_ne {ι : Type} (s : Finset ι) (a : ι → ℤ) (ha : ∀ j, ¬ (p : ℤ) ∣ a j) :
    ¬ (p : ℤ) ∣ ∏ j ∈ s, a j := by
  rw [ne_iff]; push_cast
  exact Finset.prod_ne_zero_iff.mpr fun j _ => cast_ne (ha j)

lemma log_prod (h3 : p % 3 = 1) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {ι : Type}
    (s : Finset ι) (a : ι → ℤ) (ha : ∀ j, ¬ (p : ℤ) ∣ a j) :
    cubicLog p ω (∏ j ∈ s, a j) = ∑ j ∈ s, cubicLog p ω (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using log_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul h3 hω (ha i) (prod_ne s a ha), ih]

lemma log_surj (h3 : p % 3 = 1) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) (c : ZMod 3) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ a ∧ cubicLog p ω a = c := by
  have hp1 := hp.out.one_lt
  obtain ⟨g, hg, -⟩ := exists_gen (p := p)
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (g : ZMod p)
  have ha0 : ¬ (p : ℤ) ∣ a := by rw [ne_iff, ha]; exact g.ne_zero
  have hne : cubicLog p ω a ≠ 0 := by
    intro h0
    have h := spec h3 hω ha0
    rw [h0, ZMod.val_zero, pow_zero, cubicSymbol, if_pos h3, ha] at h
    have h1 : g ^ ((p - 1) / 3) = 1 := by ext; simpa using h
    have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    omega
  have haa : ¬ (p : ℤ) ∣ a * a := by
    rw [ne_iff]; push_cast; exact mul_ne_zero (cast_ne ha0) (cast_ne ha0)
  have h2 := log_mul h3 hω ha0 ha0
  have h11 : ¬ (p : ℤ) ∣ 1 := by rw [ne_iff]; simp
  have : ∀ x c : ZMod 3, x ≠ 0 → c = 0 ∨ c = x ∨ c = x + x := by decide
  rcases this _ c hne with h | h | h
  · exact ⟨1, h11, by rw [h, log_one]⟩
  · exact ⟨a, ha0, h.symm⟩
  · exact ⟨a * a, haa, by rw [h, h2]⟩

lemma row (h3 : p % 3 = 1) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) (n : ℕ) (a : Fin n → ℤ)
    (ha : ∀ j, ¬ (p : ℤ) ∣ a j) (e : Fin n → ZMod 3) :
    (∑ j, e j * cubicLog p ω (a j) = 0 ↔ ∃ b : ZMod p, b ^ 3 =
      ((∏ j with e j = 2, a j : ℤ) : ZMod p) / ((∏ j with e j = 1, a j : ℤ) : ZMod p)) := by
  have hu := prod_ne (Finset.univ.filter fun j => e j = 2) a ha
  have hv := prod_ne (Finset.univ.filter fun j => e j = 1) a ha
  have hsum : ∑ j, e j * cubicLog p ω (a j) =
      cubicLog p ω (∏ j with e j = 1, a j) - cubicLog p ω (∏ j with e j = 2, a j) := by
    rw [log_prod h3 hω _ a ha, log_prod h3 hω _ a ha, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize e j = x
    generalize cubicLog p ω (a j) = y
    revert x y
    decide
  rw [hsum, sub_eq_zero, cube_iff h3 (div_ne_zero (cast_ne hu) (cast_ne hv)), div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (cast_ne hv))]
  have su := spec h3 hω hu
  have sv := spec h3 hω hv
  rw [cubicSymbol, if_pos h3] at su sv
  rw [su, sv]
  exact ⟨fun h => by rw [h], fun h => (pow_inj hω h).symm⟩

/-- The matrices killed by a nonzero row vector. -/
lemma card_kill {k m : ℕ} (v : Fin k → ZMod 3) (hv : v ≠ 0) :
    Fintype.card {M : Matrix (Fin k) (Fin m) (ZMod 3) // Matrix.vecMul v M = 0} * 3 ^ m =
      Fintype.card (Matrix (Fin k) (Fin m) (ZMod 3)) := by
  let L : Matrix (Fin k) (Fin m) (ZMod 3) →ₗ[ZMod 3] (Fin m → ZMod 3) :=
    { toFun := fun M => Matrix.vecMul v M
      map_add' := fun M N => Matrix.vecMul_add _ _ _
      map_smul' := fun c M => Matrix.vecMul_smul _ _ _ }
  have hL : Function.Surjective L := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    intro w
    refine ⟨Matrix.of fun i' j => if i' = i then (v i)⁻¹ * w j else 0, ?_⟩
    funext j
    change ∑ i', v i' * (if i' = i then (v i)⁻¹ * w j else 0) = w j
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact mul_inv_cancel_left₀ hi _
  have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker L)
  rw [Nat.card_congr (L.quotKerEquivOfSurjective hL).toEquiv] at h
  have e1 : Nat.card (Fin m → ZMod 3) = 3 ^ m := by simp
  have e2 : Nat.card (LinearMap.ker L) =
      Fintype.card {M : Matrix (Fin k) (Fin m) (ZMod 3) // Matrix.vecMul v M = 0} := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [e1, e2, Nat.card_eq_fintype_card] at h
  rw [h]

lemma avg (k m : ℕ) : avgKer k m = 1 + (3 ^ k - 1) / 3 ^ m := by
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin k) (Fin m) (ZMod 3)) := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have hswap : ∑ M : Matrix (Fin k) (Fin m) (ZMod 3),
      (Fintype.card {v : Fin k → ZMod 3 // Matrix.vecMul v M = 0} : ℝ) =
      ∑ v : Fin k → ZMod 3,
        (Fintype.card {M : Matrix (Fin k) (Fin m) (ZMod 3) // Matrix.vecMul v M = 0} : ℝ) := by
    simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hz : (Fintype.card {M : Matrix (Fin k) (Fin m) (ZMod 3) // Matrix.vecMul (0 : Fin k → ZMod 3) M = 0} : ℝ) =
      Fintype.card (Matrix (Fin k) (Fin m) (ZMod 3)) := by
    norm_cast
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun M => Matrix.zero_vecMul M)
  have hnz : ∀ v ∈ (Finset.univ : Finset (Fin k → ZMod 3)).erase 0,
      (Fintype.card {M : Matrix (Fin k) (Fin m) (ZMod 3) // Matrix.vecMul v M = 0} : ℝ) =
      Fintype.card (Matrix (Fin k) (Fin m) (ZMod 3)) / 3 ^ m := by
    intro v hv
    rw [eq_div_iff h3.ne']
    exact_mod_cast card_kill v (Finset.ne_of_mem_erase hv)
  rw [avgKer, hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hz, Finset.sum_congr rfl hnz,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  have hc : (((Finset.univ : Finset (Fin k → ZMod 3)).card - 1 : ℕ) : ℝ) = 3 ^ k - 1 := by
    rw [Nat.cast_sub (by rw [Finset.card_univ]; exact Fintype.card_pos)]
    simp
  rw [hc]
  field_simp

lemma avg_lim (t : ℤ) :
    Filter.Tendsto (fun m : ℕ => avgKer (m + t).toNat m) Filter.atTop (nhds (1 + 3 ^ t)) := by
  have h : Filter.Tendsto (fun m : ℕ => 1 + ((3 : ℝ) ^ t - (1 / 3) ^ m)) Filter.atTop (nhds (1 + (3 ^ t - 0))) :=
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).const_add 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t.natAbs] with m hm
  have h0 : 0 ≤ (m : ℤ) + t := by omega
  have e : (3 : ℝ) ^ ((m : ℤ) + t).toNat = 3 ^ m * 3 ^ t := by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ (by norm_num), zpow_natCast]
  rw [avg, e, sub_div, mul_div_cancel_left₀ _ (by positivity), div_pow, one_pow]

end CubicLog

open CubicLog in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31330_c2.main := by
  refine ⟨avg, avg_lim, ?_⟩
  intro p hp h3 ω hω
  exact ⟨fun a ha => spec h3 hω ha, fun a b ha hb => log_mul h3 hω ha hb, log_surj h3 hω,
    row h3 hω⟩
