import OMAStatements.S_mo_360388_c2
import Mathlib

namespace EtaMod
open PowerSeries OMA.S_mo_360388_c2
open scoped PowerSeries.WithPiTopology

section core
variable {p : ℕ} [Fact p.Prime]

/-- phi(q^d) as a unit, for a unit phi (junk value 1 at d = 0). -/
noncomputable def U (phi : (ZMod p)⟦X⟧ˣ) (d : ℕ) : (ZMod p)⟦X⟧ˣ :=
  if h : d ≠ 0 then Units.map (expand d h : (ZMod p)⟦X⟧ →ₐ[ZMod p] (ZMod p)⟦X⟧).toMonoidHom phi else 1

lemma U_val (phi : (ZMod p)⟦X⟧ˣ) (d : ℕ) (h : d ≠ 0) :
    ((U phi d : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) = expand d h (phi : (ZMod p)⟦X⟧) := by
  simp [U, h]

/-- Logarithmic derivative q u'/u. -/
noncomputable def L (u : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧ :=
  X * derivative (ZMod p) (u : (ZMod p)⟦X⟧) * ((u⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧)

lemma L_mul (u v : (ZMod p)⟦X⟧ˣ) : L (u * v) = L u + L v := by
  have hu : (u : (ZMod p)⟦X⟧) * ((u⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) = 1 := u.mul_inv
  have hv : (v : (ZMod p)⟦X⟧) * ((v⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) = 1 := v.mul_inv
  unfold L
  rw [mul_inv, Units.val_mul, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (X * derivative (ZMod p) (v : (ZMod p)⟦X⟧) *
    ((v⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧)) * hu + (X * derivative (ZMod p) (u : (ZMod p)⟦X⟧) *
    ((u⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧)) * hv

/-- L as an additive homomorphism. -/
noncomputable def Lh : Additive (ZMod p)⟦X⟧ˣ →+ (ZMod p)⟦X⟧ :=
  AddMonoidHom.mk' (fun u => L u.toMul) (fun u v => L_mul u.toMul v.toMul)

lemma L_prod (s : Finset ℕ) (u : ℕ → (ZMod p)⟦X⟧ˣ) (r : ℕ → ℤ) :
    L (∏ d ∈ s, u d ^ r d) = ∑ d ∈ s, r d • L (u d) := by
  have h := map_sum (Lh (p := p)) (fun d => r d • Additive.ofMul (u d)) s
  simp only [map_zsmul] at h
  exact h

lemma L_one : L (1 : (ZMod p)⟦X⟧ˣ) = 0 := by
  have := L_mul (1 : (ZMod p)⟦X⟧ˣ) 1
  simpa using this

lemma euler_op (f : (ZMod p)⟦X⟧) (d : ℕ) (h : d ≠ 0) :
    X * derivative (ZMod p) (expand d h f) =
      (d : (ZMod p)⟦X⟧) * expand d h (X * derivative (ZMod p) f) := by
  have key : ∀ (g : (ZMod p)⟦X⟧) (n : ℕ), coeff n (X * derivative (ZMod p) g) = n * coeff n g := by
    intro g n
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  ext n
  rw [key, ← map_natCast (C (R := ZMod p)), coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h), key]; push_cast; ring
  · simp

lemma L_U (phi : (ZMod p)⟦X⟧ˣ) (d : ℕ) (h : d ≠ 0) :
    L (U phi d) = (d : (ZMod p)⟦X⟧) * expand d h (L phi) := by
  have hi : (((U phi d)⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) =
      expand d h ((phi⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) := by
    simp [U, h, ← map_inv]
  unfold L
  rw [hi, U_val phi d h, euler_op, map_mul (expand d h) (X * _)]
  ring

variable (phi : (ZMod p)⟦X⟧ˣ) (h0 : constantCoeff (phi : (ZMod p)⟦X⟧) = 1)
  (h1 : coeff 1 (phi : (ZMod p)⟦X⟧) ≠ 0)
include h0 h1

lemma L_phi : coeff 0 (L phi) = 0 ∧ coeff 1 (L phi) ≠ 0 := by
  have hc : constantCoeff ((phi⁻¹ : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) = 1 := by
    have := congrArg constantCoeff phi.mul_inv
    rwa [map_mul, h0, one_mul, map_one] at this
  unfold L
  constructor
  · simp
  · rw [mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      map_mul, hc, mul_one, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using h1

/-- Exponents at indices prime to p are divisible by p. -/
lemma claimA (N : ℕ) (r : ℕ → ℤ) (h : ∏ d ∈ Finset.Icc 1 N, U phi d ^ r d = 1) :
    ∀ d ∈ Finset.Icc 1 N, ¬ p ∣ d → (p : ℤ) ∣ r d := by
  obtain ⟨l0, l1⟩ := L_phi phi h0 h1
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd hpd
  have hd' := Finset.mem_Icc.mp hd
  have h2 := L_prod (Finset.Icc 1 N) (U phi) r
  rw [h, L_one] at h2
  have h3 := congrArg (coeff d) h2
  rw [map_zero, map_sum, Finset.sum_eq_single d] at h3
  · rw [L_U phi d (by omega), map_zsmul, ← map_natCast (C (R := ZMod p)), coeff_C_mul, coeff_expand,
      if_pos dvd_rfl, Nat.div_self (by omega), zsmul_eq_mul] at h3
    have hdz : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have h4 : (r d : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h3.symm with h | h
      · exact h
      · exact absurd h (mul_ne_zero hdz l1)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  · intro e he hne
    have he' := Finset.mem_Icc.mp he
    rw [L_U phi e (by omega), map_zsmul, ← map_natCast (C (R := ZMod p)), coeff_C_mul, coeff_expand]
    split_ifs with hed
    · have hlt : e < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hed) hne
      have := ih e hlt he (fun hh => hpd (hh.trans hed))
      rw [zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr this, zero_mul]
    · simp
  · exact fun hh => absurd hd hh

omit h0 h1 in
lemma U_pow (d : ℕ) (hd : d ≠ 0) : U phi d ^ p = U phi (p * d) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  ext1
  rw [Units.val_pow_eq_pow_val, U_val phi d hd, U_val phi _ (mul_ne_zero hp hd), expand_mul p hp d hd]
  have := MvPowerSeries.map_frobenius_expand (p := p) hp (f := expand d hd (phi : (ZMod p)⟦X⟧))
  rw [← this, ZMod.frobenius_zmod]
  simp [expand]

omit [Fact p.Prime] h0 h1 in
/-- Reindexing the multiples of p. -/
lemma reindex {M : Type} [CommMonoid M] (hp : p ≠ 0) (N : ℕ) (f : ℕ → M) :
    ∏ m ∈ Finset.Icc 1 N, (if p * m ≤ N then f (p * m) else 1) =
      ∏ d ∈ Finset.Icc 1 N, (if p ∣ d then f d else 1) := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hp' := Nat.pos_of_ne_zero hp
  refine Finset.prod_bij (fun m _ => p * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨Nat.mul_pos hp' hm.1.1, hm.2⟩, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp' hab
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hd
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    exact ⟨⟨this, (Nat.le_mul_of_pos_left m hp').trans h2⟩, h2⟩

omit [Fact p.Prime] h0 h1 in
lemma reindex_add {M : Type} [AddCommMonoid M] (hp : p ≠ 0) (N : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 N, (if p * m ≤ N then f (p * m) else 0) =
      ∑ d ∈ Finset.Icc 1 N, (if p ∣ d then f d else 0) :=
  reindex (M := Multiplicative M) hp N f

/-- The exponent sum is divisible by p - 1. -/
lemma claimB (N : ℕ) : ∀ (B : ℕ) (r : ℕ → ℤ), ∑ d ∈ Finset.Icc 1 N, d * (r d).natAbs ≤ B →
    ∏ d ∈ Finset.Icc 1 N, U phi d ^ r d = 1 → ((p : ℤ) - 1) ∣ ∑ d ∈ Finset.Icc 1 N, r d := by
  have hpp : p.Prime := Fact.out
  have hp : p ≠ 0 := hpp.ne_zero
  intro B
  induction B with
  | zero =>
    intro r hr _
    have : ∀ d ∈ Finset.Icc 1 N, r d = 0 := by
      intro d hd
      have h := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hr)) d hd
      have := (Finset.mem_Icc.mp hd).1
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact Int.natAbs_eq_zero.mp h
    rw [Finset.sum_eq_zero this]; exact dvd_zero _
  | succ B ih =>
    intro r hr h
    have hA := claimA phi h0 h1 N r h
    set s : ℕ → ℤ := fun m => (if p * m ≤ N then r (p * m) else 0) +
      (if p ∣ m then 0 else r m / p) with hs
    -- the new product is again trivial
    have hprod : ∏ d ∈ Finset.Icc 1 N, U phi d ^ s d = 1 := by
      have hpow : (∏ d ∈ Finset.Icc 1 N, U phi d ^ s d) ^ p = 1 := by
        rw [← h, ← Finset.prod_pow]
        have e1 : ∀ d ∈ Finset.Icc 1 N, (U phi d ^ s d) ^ p =
            (if p * d ≤ N then U phi (p * d) ^ r (p * d) else 1) *
              (if p ∣ d then 1 else U phi d ^ r d) := by
          intro d hd
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          rw [hs]
          simp only
          rw [zpow_add, mul_pow]
          congr 1
          · split_ifs
            · rw [← zpow_natCast, zpow_comm, zpow_natCast, U_pow phi d hd0]
            · simp
          · split_ifs with hpd
            · simp
            · rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hA d hd hpd)]
        rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib,
          reindex hp N (fun d => U phi d ^ r d), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ => ?_
        split_ifs <;> simp
      have h5 := congrArg (fun u : (ZMod p)⟦X⟧ˣ => (u : (ZMod p)⟦X⟧)) hpow
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h5
      have : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := ZMod p)) p
      have h6 : ((∏ d ∈ Finset.Icc 1 N, U phi d ^ s d : (ZMod p)⟦X⟧ˣ) : (ZMod p)⟦X⟧) - 1 = 0 := by
        apply pow_eq_zero_iff hp |>.mp
        rw [sub_pow_char, h5]; simp
      exact Units.ext (sub_eq_zero.mp h6)
    have hsum : ∑ d ∈ Finset.Icc 1 N, r d = ∑ d ∈ Finset.Icc 1 N, s d +
        ((p : ℤ) - 1) * ∑ d ∈ Finset.Icc 1 N, (if p ∣ d then 0 else r d / p) := by
      rw [hs, Finset.sum_add_distrib, reindex_add hp N r, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      split_ifs with hpd
      · simp
      · have := Int.ediv_mul_cancel (hA d hd hpd)
        linear_combination -this
    rw [hsum]
    refine dvd_add ?_ (dvd_mul_right _ _)
    by_cases hz : ∑ d ∈ Finset.Icc 1 N, d * (r d).natAbs = 0
    · refine ih s ?_ hprod
      have hr0 : ∀ d ∈ Finset.Icc 1 N, r d = 0 := by
        intro d hd
        have h := (Finset.sum_eq_zero_iff.mp hz) d hd
        have := (Finset.mem_Icc.mp hd).1
        rcases Nat.mul_eq_zero.mp h with h | h
        · omega
        · exact Int.natAbs_eq_zero.mp h
      rw [Finset.sum_eq_zero]
      · omega
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have : s d = 0 := by
        rw [hs]; simp only
        rw [hr0 d hd]
        split_ifs with a b <;> simp
        · exact hr0 _ (Finset.mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hd1, a⟩)
        · exact hr0 _ (Finset.mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hd1, a⟩)
      simp [this]
    · refine ih s ?_ hprod
      have hm : p * ∑ d ∈ Finset.Icc 1 N, d * (s d).natAbs ≤
          ∑ d ∈ Finset.Icc 1 N, d * (r d).natAbs := by
        have e2 : ∀ d ∈ Finset.Icc 1 N, p * (d * (s d).natAbs) ≤
            (if p * d ≤ N then (p * d) * (r (p * d)).natAbs else 0) +
              (if p ∣ d then 0 else d * (r d).natAbs) := by
          intro d hd
          have t : (s d).natAbs ≤ (if p * d ≤ N then r (p * d) else 0).natAbs +
              (if p ∣ d then 0 else r d / p).natAbs := Int.natAbs_add_le _ _
          calc p * (d * (s d).natAbs) ≤ p * (d * ((if p * d ≤ N then r (p * d) else 0).natAbs +
              (if p ∣ d then 0 else r d / p).natAbs)) := by gcongr
            _ = p * d * (if p * d ≤ N then r (p * d) else 0).natAbs +
              d * (p * (if p ∣ d then 0 else r d / p).natAbs) := by ring
            _ ≤ _ := by
              apply le_of_eq
              congr 1
              · split_ifs <;> simp
              · split_ifs with hpd
                · simp
                · congr 1
                  conv_rhs => rw [← Int.mul_ediv_cancel' (hA d hd hpd), Int.natAbs_mul]
                  simp
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum e2).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, reindex_add hp N (fun d => d * (r d).natAbs),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
      have h2p := hpp.two_le
      have : 2 * ∑ d ∈ Finset.Icc 1 N, d * (s d).natAbs ≤
        p * ∑ d ∈ Finset.Icc 1 N, d * (s d).natAbs := Nat.mul_le_mul_right _ h2p
      omega

end core

lemma prod_units {R : Type} [CommRing R] (S : Finset ℕ) (u : ℕ → Rˣ) (r : ℕ → ℤ)
    (h : ∏ d ∈ S, (u d : R) ^ (-r d).toNat = ∏ d ∈ S, (u d : R) ^ (r d).toNat) :
    ∏ d ∈ S, u d ^ r d = 1 := by
  have h' : ∏ d ∈ S, u d ^ (-r d).toNat = ∏ d ∈ S, u d ^ (r d).toNat := by
    ext1; push_cast; exact h
  have e : ∀ d ∈ S, u d ^ r d = u d ^ (r d).toNat * (u d ^ (-r d).toNat)⁻¹ := by
    intro d _
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1; omega
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h', mul_inv_cancel]

/-- The divisibility for any base series 1 + c q + ... with c prime to p. -/
lemma general {p : ℕ} (hp : p.Prime) (phi : ℤ⟦X⟧) (h0 : coeff 0 phi = 1)
    (h1 : ¬ (p : ℤ) ∣ coeff 1 phi) (S : Finset ℕ) (r : ℕ → ℤ) (F : ℤ⟦X⟧) (hS : ∀ d ∈ S, 0 < d)
    (hF : IsQuotient phi S r F) (hc : ∀ n, 1 ≤ n → (p : ℤ) ∣ coeff n F) :
    ((p : ℤ) - 1) ∣ ∑ d ∈ S, r d := by
  have : Fact p.Prime := ⟨hp⟩
  have c0 : constantCoeff (map (Int.castRingHom (ZMod p)) phi) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, h0]; simp
  obtain ⟨u, hu⟩ : IsUnit (map (Int.castRingHom (ZMod p)) phi) := by
    rw [isUnit_iff_constantCoeff, c0]; exact isUnit_one
  have hsub : ∀ d ∈ S, map (Int.castRingHom (ZMod p)) (phi.subst (X ^ d : ℤ⟦X⟧)) = (U u d : (ZMod p)⟦X⟧) := by
    intro d hd
    have hd0 : d ≠ 0 := (hS d hd).ne'
    rw [U_val u d hd0, hu, ← expand_apply d hd0, map_expand]
  have hFm := congrArg (map (Int.castRingHom (ZMod p))) hF
  rw [map_mul, map_prod, map_prod] at hFm
  simp only [map_pow] at hFm
  rw [Finset.prod_congr rfl (fun d hd => by rw [hsub d hd]),
    Finset.prod_congr (s₁ := S) (f := fun d => (map (Int.castRingHom (ZMod p))
      (phi.subst (X ^ d : ℤ⟦X⟧))) ^ (r d).toNat) rfl (fun d hd => by rw [hsub d hd])] at hFm
  have hcst : map (Int.castRingHom (ZMod p)) F = C ((coeff 0 F : ℤ) : ZMod p) := by
    ext n
    rw [coeff_map, coeff_C]
    split_ifs with hn
    · simp [hn]
    · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc n (by omega))
  have hU1 : ∀ d ∈ S, constantCoeff (U u d : (ZMod p)⟦X⟧) = 1 := by
    intro d hd
    rw [U_val u d (hS d hd).ne', constantCoeff_expand, hu, c0]
  have hone : ∀ e : ℕ → ℕ, constantCoeff (∏ d ∈ S, (U u d : (ZMod p)⟦X⟧) ^ e d) = 1 := by
    intro e
    rw [map_prod]
    exact Finset.prod_eq_one fun d hd => by rw [map_pow, hU1 d hd, one_pow]
  have hc1 : ((coeff 0 F : ℤ) : ZMod p) = 1 := by
    have := congrArg constantCoeff hFm
    rwa [map_mul, hone, hone, hcst, constantCoeff_C, mul_one] at this
  rw [hcst, hc1, map_one, one_mul] at hFm
  have hprod := prod_units S (U u) r hFm
  have hsubset : S ⊆ Finset.Icc 1 (S.sup id) := fun d hd =>
    Finset.mem_Icc.mpr ⟨hS d hd, Finset.le_sup (f := id) hd⟩
  have hfin := claimB u (by rw [hu, c0]) (by
      rw [hu, coeff_map]
      intro h
      exact h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h)))
    (S.sup id) _ (fun d => if d ∈ S then r d else 0) le_rfl (by
      rw [← hprod]
      symm
      rw [← Finset.prod_subset hsubset (f := fun d => U u d ^ (if d ∈ S then r d else 0))]
      · exact Finset.prod_congr rfl fun d hd => by rw [if_pos hd]
      · intro d _ hd; rw [if_neg hd, zpow_zero])
  rwa [← Finset.sum_subset hsubset (fun d _ hd => by rw [if_neg hd]),
    Finset.sum_congr rfl (fun d hd => if_pos hd)] at hfin

lemma euler_coeff : coeff 0 euler = 1 ∧ coeff 1 euler = -1 := by
  have h : euler = pentagonalSeries ℤ := WithPiTopology.tprod_one_sub_X_pow ℤ
  rw [h]
  constructor
  · have := coeff_pentagonalSeries_pentagonal ℤ 0
    simpa [pentagonal] using this
  · have := coeff_pentagonalSeries_pentagonal ℤ 1
    simpa [pentagonal] using this

lemma theta_coeff : coeff 0 theta = 1 ∧ coeff 1 theta = 2 := by
  constructor <;> simp [theta]

lemma sharp {p : ℕ} (hp : p.Prime) : ∃ F : ℤ⟦X⟧,
      IsQuotient euler {1, p} (fun d => if d = 1 then (p : ℤ) else -1) F ∧
      ConstantMod p F ∧ coeff 0 F = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.ne_zero
  have hc : constantCoeff euler = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact euler_coeff.1
  have hcp : constantCoeff (expand p hp0 euler) = 1 := by rw [constantCoeff_expand, hc]
  obtain ⟨v, hv⟩ : IsUnit (expand p hp0 euler) := by
    rw [isUnit_iff_constantCoeff, hcp]; exact isUnit_one
  have hF : euler ^ p * ((v⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * expand p hp0 euler = euler ^ p := by
    rw [← hv, mul_assoc, Units.inv_mul, mul_one]
  set F := euler ^ p * ((v⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  have hF0 : coeff 0 F = 1 := by
    have := congrArg constantCoeff hF
    rw [map_mul, hcp, map_pow, hc, one_pow, mul_one] at this
    rwa [coeff_zero_eq_constantCoeff_apply]
  have hFm : map (Int.castRingHom (ZMod p)) F = 1 := by
    have h := congrArg (map (Int.castRingHom (ZMod p))) hF
    have h2 := MvPowerSeries.map_frobenius_expand (p := p) hp0
      (f := map (Int.castRingHom (ZMod p)) euler)
    rw [ZMod.frobenius_zmod] at h2
    have h3 : expand p hp0 (map (Int.castRingHom (ZMod p)) euler) =
        (map (Int.castRingHom (ZMod p)) euler) ^ p := by
      rw [← h2]; simp [expand]
    rw [map_mul, map_expand, map_pow, h3] at h
    have hne : (map (Int.castRingHom (ZMod p)) euler) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have := congrArg constantCoeff h0
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, euler_coeff.1] at this
      simp at this
    exact mul_right_cancel₀ hne (by rw [h, one_mul])
  refine ⟨F, ?_, ⟨?_, ?_⟩, hF0⟩
  · unfold IsQuotient
    rw [Finset.prod_pair hp.one_lt.ne, Finset.prod_pair hp.one_lt.ne]
    simp only [if_true, if_neg hp.one_lt.ne', ← expand_apply p hp0, ← expand_apply 1 one_ne_zero,
      expand_one_apply]
    simpa using hF
  · rw [hF0]
    intro h
    have := Int.le_of_dvd one_pos h
    have := hp.two_le
    omega
  · intro n hn
    have := congrArg (coeff n) hFm
    rw [coeff_map, coeff_one, if_neg (by omega)] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using this)

end EtaMod

theorem OMA.solution : type_of% @OMA.S_mo_360388_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp h2 phi hphi S r F hS hF hc
    have hd : ((p : ℤ) - 1) ∣ ∑ d ∈ S, r d := by
      rcases hphi with rfl | rfl
      · refine EtaMod.general hp _ EtaMod.euler_coeff.1 ?_ S r F hS hF hc.2
        rw [EtaMod.euler_coeff.2, dvd_neg]
        intro h
        have := Int.le_of_dvd one_pos h
        omega
      · refine EtaMod.general hp _ EtaMod.theta_coeff.1 ?_ S r F hS hF hc.2
        rw [EtaMod.theta_coeff.2]
        intro h
        have := Int.le_of_dvd two_pos h
        omega
    refine ⟨hd, ?_⟩
    have h2d : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := h2d.trans hd
    refine ⟨k, ?_⟩
    unfold OMA.S_mo_360388_c2.weight
    rw [hk]; push_cast; ring
  · intro p hp
    obtain ⟨F, h1, h2, h3⟩ := EtaMod.sharp hp
    refine ⟨F, h1, h2, h3, ?_⟩
    unfold OMA.S_mo_360388_c2.weight
    rw [Finset.sum_pair hp.one_lt.ne]
    simp only [if_true, if_neg hp.one_lt.ne']
    push_cast; ring
  · unfold OMA.S_mo_360388_c2.IsQuotient
    rw [Finset.prod_singleton, Finset.prod_singleton, ← PowerSeries.expand_apply 1 one_ne_zero,
      PowerSeries.expand_one_apply]
    simp
  · refine ⟨by rw [EtaMod.theta_coeff.1]; norm_num, fun n hn => ?_⟩
    unfold OMA.S_mo_360388_c2.theta
    rw [PowerSeries.coeff_mk, if_neg (by omega)]
    split_ifs <;> simp
  · unfold OMA.S_mo_360388_c2.weight
    simp
