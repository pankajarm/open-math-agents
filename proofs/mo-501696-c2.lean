import OMAStatements.S_mo_501696_c2

/-!
# Proof of `mo-501696-c2` (Linear functionals on R^ℕ and slender rings — complete edition)

Credit: @pankajarm; generalizing the field counterexample of @DanielZagaynov (PR 178317).
-/

open OMA.S_mo_501696_c2

section Helpers

private lemma exists_nonfinite_functional_of_field (K : Type) [Field K] :
    ∃ f : (ℕ → K) →ₗ[K] K, f 1 ≠ 0 ∧ ∀ k : ℕ, f (Pi.single k 1) = 0 := by
  let p : Submodule K (ℕ → K) :=
    { carrier := {v | ∃ N, ∀ n ≥ N, v n = 0}
      add_mem' := by
        rintro a b ⟨N1, h1⟩ ⟨N2, h2⟩
        refine ⟨max N1 N2, fun n hn => ?_⟩
        simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
      zero_mem' := ⟨0, fun _ _ => rfl⟩
      smul_mem' := by
        rintro c a ⟨N, h⟩
        exact ⟨N, fun n hn => by simp [h n hn]⟩ }
  have h1 : (1 : ℕ → K) ∉ p := by
    rintro ⟨N, h⟩
    have := h N le_rfl
    simp at this
  obtain ⟨f, hf1, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  refine ⟨f, hf1, fun k => ?_⟩
  have hmem : (Pi.single k 1 : ℕ → K) ∈ p :=
    ⟨k + 1, fun n hn => by simp [show n ≠ k by omega]⟩
  have : f (Pi.single k 1) ∈ p.map f := Submodule.mem_map_of_mem hmem
  rw [hfp] at this
  simpa using this

private lemma not_isSlender_field (K : Type) [Field K] : ¬ IsSlenderRing K := by
  intro H
  obtain ⟨f, hf1, hf0⟩ := exists_nonfinite_functional_of_field K
  obtain ⟨s, α, hα⟩ := H f
  have hk : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have h0 := hf0 k
    rw [hα] at h0
    simpa [Pi.single_apply, hk] using h0
  apply hf1
  rw [hα]
  exact Finset.sum_eq_zero fun k hk' => by simp [hk k hk']

private lemma part1 :
    ¬ ∀ (R : Type) [CommRing R] [Nontrivial R] (φ : (ℕ → R) →ₗ[R] R),
      ∃ (s : Finset ℕ) (α : ℕ → R), ∀ x : ℕ → R, φ x = ∑ k ∈ s, α k * x k :=
  fun H => not_isSlender_field ℚ (H ℚ)

private lemma not_isSlender_zmod (m : ℕ) (hm : 1 < m) : ¬ IsSlenderRing (ZMod m) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have : Fact p.Prime := ⟨hp⟩
  let d := m / p
  have hdp : d * p = m := Nat.div_mul_cancel hpm
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, zero_mul] at hdp
    omega
  have hd_lt : d < m := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  obtain ⟨ψ, hψ1, hψ0⟩ := exists_nonfinite_functional_of_field (ZMod p)
  let red : ZMod m →+* ZMod p := ZMod.castHom hpm (ZMod p)
  have hlift_add : ∀ a b : ZMod p,
      (d : ZMod m) * (((a + b).val : ℕ) : ZMod m) =
        (d : ZMod m) * ((a.val : ℕ) : ZMod m) + (d : ZMod m) * ((b.val : ℕ) : ZMod m) := by
    intro a b
    rw [← mul_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    have hmod : (a + b).val ≡ a.val + b.val [MOD p] := by
      rw [ZMod.val_add]
      exact Nat.mod_modEq _ p
    have hmul := Nat.ModEq.mul_left' d hmod
    rwa [hdp] at hmul
  have hlift_mul : ∀ (r : ZMod m) (a : ZMod p),
      (d : ZMod m) * (((red r * a).val : ℕ) : ZMod m) =
        r * ((d : ZMod m) * ((a.val : ℕ) : ZMod m)) := by
    intro r a
    have hr : r = ((r.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val r).symm
    have hred_r : red r = ((r.val : ℕ) : ZMod p) := by
      conv_lhs => rw [hr]
      rw [map_natCast]
    conv_rhs => rw [hr]
    rw [← mul_assoc, mul_comm ((r.val : ℕ) : ZMod m) (d : ZMod m), mul_assoc,
      ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    have hmod : (red r * a).val ≡ r.val * a.val [MOD p] := by
      rw [hred_r, ZMod.val_mul, ZMod.val_natCast]
      exact (Nat.mod_modEq _ p).trans (Nat.ModEq.mul_right a.val (Nat.mod_modEq r.val p))
    have hmul := Nat.ModEq.mul_left' d hmod
    rwa [hdp] at hmul
  let φ : (ℕ → ZMod m) →ₗ[ZMod m] ZMod m :=
    { toFun := fun x => (d : ZMod m) * (((ψ (fun n => red (x n))).val : ℕ) : ZMod m)
      map_add' := fun x y => by
        have hfun : (fun n => red ((x + y) n)) = (fun n => red (x n)) + (fun n => red (y n)) := by
          ext n; simp [map_add]
        rw [hfun, map_add, hlift_add]
      map_smul' := fun r x => by
        have hfun : (fun n => red ((r • x) n)) = red r • (fun n => red (x n)) := by
          ext n; simp [map_mul]
        rw [hfun, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul, hlift_mul] }
  intro H
  obtain ⟨s, α, hα⟩ := H φ
  have hφ_single : ∀ k : ℕ, φ (Pi.single k 1) = 0 := by
    intro k
    have hfun : (fun n => red ((Pi.single k (1 : ZMod m) : ℕ → ZMod m) n)) =
        Pi.single k (1 : ZMod p) := by
      ext n
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [Pi.single_eq_of_ne hnk]
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfun, hψ0 k, ZMod.val_zero, Nat.cast_zero, mul_zero]
  have hk : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have h0 := hφ_single k
    rw [hα] at h0
    simpa [Pi.single_apply, hk] using h0
  have hφ1_zero : φ 1 = 0 := by
    rw [hα]
    exact Finset.sum_eq_zero fun k hk' => by simp [hk k hk']
  have hφ1_ne : φ 1 ≠ 0 := by
    have hfun : (fun n : ℕ => red ((1 : ℕ → ZMod m) n)) = (1 : ℕ → ZMod p) := by
      ext n; simp
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hfun, ← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hv_pos : 0 < (ψ 1).val := Nat.pos_of_ne_zero (fun h0 => hψ1 ((ZMod.val_eq_zero _).mp h0))
    have hv_lt : (ψ 1).val < p := ZMod.val_lt (ψ 1)
    have hprod_pos : 0 < d * (ψ 1).val := Nat.mul_pos hd_pos hv_pos
    have hprod_lt : d * (ψ 1).val < m := by
      calc
        d * (ψ 1).val < d * p := Nat.mul_lt_mul_of_pos_left hv_lt hd_pos
        _ = m := hdp
    exact Nat.not_le_of_gt hprod_lt (Nat.le_of_dvd hprod_pos hdvd)
  exact hφ1_ne hφ1_zero

private lemma vanish_of_vanish_on_basis {R : Type} [CommRing R]
    (p q : R) (hpq : IsCoprime p q)
    (hp_sep : ∀ x : R, (∀ k : ℕ, p ^ k ∣ x) → x = 0)
    (hq_sep : ∀ x : R, (∀ k : ℕ, q ^ k ∣ x) → x = 0)
    (ψ : (ℕ → R) →ₗ[R] R)
    (hψ0 : ∀ n : ℕ, ψ (Pi.single n 1) = 0) :
    ∀ x : ℕ → R, ψ x = 0 := by
  classical
  intro x
  have hcop : ∀ n : ℕ, ∃ ab : R × R, ab.1 * p ^ n + ab.2 * q ^ n = 1 := fun n => by
    obtain ⟨a, b, hab⟩ := hpq.pow (m := n) (n := n)
    exact ⟨(a, b), hab⟩
  let a : ℕ → R := fun n => (Classical.choose (hcop n)).1
  let b : ℕ → R := fun n => (Classical.choose (hcop n)).2
  have hab : ∀ n : ℕ, a n * p ^ n + b n * q ^ n = 1 := fun n => Classical.choose_spec (hcop n)
  let y : ℕ → R := fun n => a n * x n * p ^ n
  let z : ℕ → R := fun n => b n * x n * q ^ n
  have hxyz : x = y + z := by
    ext n
    dsimp only [y, z, Pi.add_apply]
    calc
      x n = (a n * p ^ n + b n * q ^ n) * x n := by rw [hab n, one_mul]
      _ = a n * x n * p ^ n + b n * x n * q ^ n := by ring
  have hψy : ψ y = 0 := by
    apply hp_sep
    intro k
    let y' : ℕ → R := fun n => if k ≤ n then a n * x n * p ^ (n - k) else 0
    have hy_split : y = (∑ i ∈ Finset.range k, y i • Pi.single i (1 : R)) + p ^ k • y' := by
      ext n
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k ≤ n
      · have hsum0 : (∑ i ∈ Finset.range k, (y i • Pi.single i (1 : R) : ℕ → R) n) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hne : n ≠ i := by have := Finset.mem_range.mp hi; omega
          simp [Pi.single_eq_of_ne hne]
        rw [hsum0, zero_add]
        dsimp only [y, y']
        rw [if_pos hkn]
        have hpow : p ^ k * p ^ (n - k) = p ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc
          a n * x n * p ^ n = a n * x n * (p ^ k * p ^ (n - k)) := by rw [hpow]
          _ = p ^ k * (a n * x n * p ^ (n - k)) := by ring
      · have hlt : n < k := by omega
        have hsum : (∑ i ∈ Finset.range k, (y i • Pi.single i (1 : R) : ℕ → R) n) = y n := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro i _ hni
            simp [Pi.single_eq_of_ne (Ne.symm hni)]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hlt))
        rw [hsum]
        dsimp only [y']
        rw [if_neg hkn, mul_zero, add_zero]
    refine ⟨ψ y', ?_⟩
    conv_lhs => rw [hy_split]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    have h0 : ∑ i ∈ Finset.range k, ψ (y i • Pi.single i (1 : R)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [map_smul, hψ0 i, smul_zero]
    rw [h0, zero_add]
  have hψz : ψ z = 0 := by
    apply hq_sep
    intro k
    let z' : ℕ → R := fun n => if k ≤ n then b n * x n * q ^ (n - k) else 0
    have hz_split : z = (∑ i ∈ Finset.range k, z i • Pi.single i (1 : R)) + q ^ k • z' := by
      ext n
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k ≤ n
      · have hsum0 : (∑ i ∈ Finset.range k, (z i • Pi.single i (1 : R) : ℕ → R) n) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hne : n ≠ i := by have := Finset.mem_range.mp hi; omega
          simp [Pi.single_eq_of_ne hne]
        rw [hsum0, zero_add]
        dsimp only [z, z']
        rw [if_pos hkn]
        have hpow : q ^ k * q ^ (n - k) = q ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc
          b n * x n * q ^ n = b n * x n * (q ^ k * q ^ (n - k)) := by rw [hpow]
          _ = q ^ k * (b n * x n * q ^ (n - k)) := by ring
      · have hlt : n < k := by omega
        have hsum : (∑ i ∈ Finset.range k, (z i • Pi.single i (1 : R) : ℕ → R) n) = z n := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro i _ hni
            simp [Pi.single_eq_of_ne (Ne.symm hni)]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hlt))
        rw [hsum]
        dsimp only [z']
        rw [if_neg hkn, mul_zero, add_zero]
    refine ⟨ψ z', ?_⟩
    conv_lhs => rw [hz_split]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    have h0 : ∑ i ∈ Finset.range k, ψ (z i • Pi.single i (1 : R)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [map_smul, hψ0 i, smul_zero]
    rw [h0, zero_add]
  rw [hxyz, map_add, hψy, hψz, add_zero]

private noncomputable def idxSeq {R : Type} [CommRing R] (φ : (ℕ → R) →ₗ[R] R)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, φ (Pi.single n 1) ≠ 0) : ℕ → ℕ
  | 0 => Classical.choose (hinf 0)
  | k + 1 => Classical.choose (hinf (idxSeq φ hinf k + 1))

private lemma pullback_all_ne_zero {R : Type} [CommRing R] (φ : (ℕ → R) →ₗ[R] R)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, φ (Pi.single n 1) ≠ 0) :
    ∃ Φ : (ℕ → R) →ₗ[R] R, ∀ k : ℕ, Φ (Pi.single k 1) ≠ 0 := by
  classical
  let idx : ℕ → ℕ := idxSeq φ hinf
  have hidx_ne : ∀ k : ℕ, φ (Pi.single (idx k) 1) ≠ 0 := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ k => exact (Classical.choose_spec (hinf (idx k + 1))).2
  have hidx_lt : ∀ k : ℕ, idx k < idx (k + 1) := fun k => by
    have h := (Classical.choose_spec (hinf (idx k + 1))).1
    change idx k + 1 ≤ idx (k + 1) at h
    omega
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ hidx_lt
  let embed : (ℕ → R) →ₗ[R] (ℕ → R) :=
    { toFun := fun v m => if hex : ∃ k, idx k = m then v (Classical.choose hex) else 0
      map_add' := fun u v => by
        ext m; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r v => by
        ext m; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  refine ⟨φ.comp embed, fun k => ?_⟩
  have hemb : embed (Pi.single k 1) = Pi.single (idx k) 1 := by
    ext m
    dsimp only [embed, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hex : ∃ j, idx j = m
    · rw [dif_pos hex]
      have hj : idx (Classical.choose hex) = m := Classical.choose_spec hex
      by_cases hjk : Classical.choose hex = k
      · rw [hjk] at hj ⊢
        rw [← hj]
        simp
      · have hmne : m ≠ idx k := by
          intro hmk; apply hjk; exact hidx_strict.injective (hj.trans hmk)
        rw [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hmne]
    · rw [dif_neg hex]
      have hmne : m ≠ idx k := fun hmk => hex ⟨k, hmk.symm⟩
      simp [Pi.single_eq_of_ne hmne]
  change φ (embed (Pi.single k 1)) ≠ 0
  rw [hemb]
  exact hidx_ne k

private lemma slender_of_eventually_zero {R : Type} [CommRing R]
    (p q : R) (hpq : IsCoprime p q)
    (hp_sep : ∀ x : R, (∀ k : ℕ, p ^ k ∣ x) → x = 0)
    (hq_sep : ∀ x : R, (∀ k : ℕ, q ^ k ∣ x) → x = 0)
    (hno_all : ¬ ∃ Φ : (ℕ → R) →ₗ[R] R, ∀ k : ℕ, Φ (Pi.single k 1) ≠ 0) :
    IsSlenderRing R := by
  intro φ
  have hev : ∃ N : ℕ, ∀ n ≥ N, φ (Pi.single n 1) = 0 := by
    by_contra hnot
    push Not at hnot
    exact hno_all (pullback_all_ne_zero φ hnot)
  obtain ⟨N, hN⟩ := hev
  let α : ℕ → R := fun k => φ (Pi.single k 1)
  let ψ : (ℕ → R) →ₗ[R] R :=
    { toFun := fun x => φ x - ∑ k ∈ Finset.range N, α k * x k
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hψ0 : ∀ n : ℕ, ψ (Pi.single n 1) = 0 := by
    intro n
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hn : n < N
    · rw [Finset.sum_eq_single n]
      · simp [α]
      · intro k _ hkn
        simp [Pi.single_eq_of_ne hkn]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hn))
    · have hge : N ≤ n := by omega
      rw [hN n hge, Finset.sum_eq_zero]
      · simp
      · intro k hk
        have hkn : k ≠ n := by have := Finset.mem_range.mp hk; omega
        simp [Pi.single_eq_of_ne hkn]
  refine ⟨Finset.range N, α, fun x => ?_⟩
  exact sub_eq_zero.mp (vanish_of_vanish_on_basis p q hpq hp_sep hq_sep ψ hψ0 x)

private lemma isSlender_int : IsSlenderRing ℤ := by
  have hpq : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hsep : ∀ (b : ℕ), 2 ≤ b → ∀ x : ℤ, (∀ k : ℕ, (b : ℤ) ^ k ∣ x) → x = 0 := by
    intro b hb x hdiv
    by_contra hx0
    have hlt : x.natAbs < b ^ (x.natAbs + 1) := by
      calc
        x.natAbs < 2 ^ (x.natAbs + 1) := Nat.lt_two_pow_self.trans
          (Nat.pow_lt_pow_right (by omega) (by omega))
        _ ≤ b ^ (x.natAbs + 1) := Nat.pow_le_pow_left hb _
    have hdvd_nat : b ^ (x.natAbs + 1) ∣ x.natAbs := by
      have h1 := hdiv (x.natAbs + 1)
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa using h1
    exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd_nat)
  refine slender_of_eventually_zero (2 : ℤ) 3 hpq (hsep 2 le_rfl) (hsep 3 (by omega)) ?_
  rintro ⟨Φ, hΦ⟩
  let c : ℕ → ℤ := fun k => Φ (Pi.single k 1)
  let recPair : ℕ → ℕ × ℕ := Nat.rec (1, (c 0).natAbs) fun k prev =>
    let aNext := prev.1 * (2 * prev.2 + k + 2)
    (aNext, prev.2 + aNext * (c (k + 1)).natAbs)
  let a : ℕ → ℕ := fun k => (recPair k).1
  have ha0 : a 0 = 1 := rfl
  have hT_eq : ∀ k : ℕ, (recPair k).2 = ∑ j ∈ Finset.range (k + 1), a j * (c j).natAbs := by
    intro k
    induction k with
    | zero => simp [recPair, a]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
  have ha_succ : ∀ k : ℕ,
      a (k + 1) = a k * (2 * (∑ j ∈ Finset.range (k + 1), a j * (c j).natAbs) + k + 2) := by
    intro k
    rw [← hT_eq k]
  have ha_pos : ∀ k : ℕ, 0 < a k := by
    intro k
    induction k with
    | zero => rw [ha0]; omega
    | succ k ih =>
      rw [ha_succ]
      exact Nat.mul_pos ih (by omega)
  have ha_dvd : ∀ m n : ℕ, m ≤ n → a m ∣ a n := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact dvd_refl _
    | succ n ih =>
      by_cases h : m ≤ n
      · exact (ih h).trans ⟨_, ha_succ n⟩
      · have : m = n + 1 := by omega
        subst this; exact dvd_refl _
  let x : ℕ → ℤ := fun k => (a k : ℤ)
  let M : ℕ := (Φ x).natAbs
  have hPhi_eq : ∀ k : ℕ, M ≤ k → Φ x = ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j := by
    intro k hk
    let y : ℕ → ℤ := fun n => if k + 1 ≤ n then ((a n / a (k + 1) : ℕ) : ℤ) else 0
    have hx_split : x = (∑ j ∈ Finset.range (k + 1), (a j : ℤ) • Pi.single j (1 : ℤ)) +
        (a (k + 1) : ℤ) • y := by
      ext n
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hle : k + 1 ≤ n
      · have hsum0 : (∑ j ∈ Finset.range (k + 1),
            ((a j : ℤ) • Pi.single j (1 : ℤ) : ℕ → ℤ) n) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne : n ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [Pi.single_eq_of_ne hne]
        rw [hsum0, zero_add]
        dsimp only [x, y]
        rw [if_pos hle, ← Nat.cast_mul, Nat.mul_div_cancel' (ha_dvd (k + 1) n hle)]
      · have hlt : n < k + 1 := by omega
        have hsum : (∑ j ∈ Finset.range (k + 1),
            ((a j : ℤ) • Pi.single j (1 : ℤ) : ℕ → ℤ) n) = (a n : ℤ) := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro j _ hnj
            simp [Pi.single_eq_of_ne (Ne.symm hnj)]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hlt))
        rw [hsum]
        dsimp only [x, y]
        rw [if_neg hle, mul_zero, add_zero]
    have hdvd : (a (k + 1) : ℤ) ∣ Φ x - ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j := by
      refine ⟨Φ y, ?_⟩
      conv_lhs => rw [hx_split]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      have hsum : ∑ j ∈ Finset.range (k + 1), Φ ((a j : ℤ) • Pi.single j (1 : ℤ)) =
          ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hsum, add_sub_cancel_left]
    have hsum_abs : (∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs ≤
        ∑ j ∈ Finset.range (k + 1), a j * (c j).natAbs := by
      have hle : ∀ S : Finset ℕ, (∑ j ∈ S, (a j : ℤ) * c j).natAbs ≤
          ∑ j ∈ S, a j * (c j).natAbs := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          have htri := Int.natAbs_add_le ((a j : ℤ) * c j) (∑ i ∈ S, (a i : ℤ) * c i)
          have hmul : ((a j : ℤ) * c j).natAbs = a j * (c j).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          omega
      exact hle (Finset.range (k + 1))
    have hlt_abs : (Φ x - ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs < a (k + 1) := by
      have htri : (Φ x - ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs ≤
          M + (∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs := by
        simpa [M] using Int.natAbs_sub_le (Φ x) (∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j)
      have ha_big : 2 * (∑ j ∈ Finset.range (k + 1), a j * (c j).natAbs) + k + 2 ≤ a (k + 1) := by
        rw [ha_succ]
        exact Nat.le_mul_of_pos_left _ (ha_pos k)
      omega
    have hdvd_nat : a (k + 1) ∣ (Φ x - ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs := by
      rw [← Int.natAbs_dvd_natAbs] at hdvd
      simpa using hdvd
    have hzero_abs : (Φ x - ∑ j ∈ Finset.range (k + 1), (a j : ℤ) * c j).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_abs
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero_abs)
  have hM := hPhi_eq M le_rfl
  have hM1 := hPhi_eq (M + 1) (Nat.le_succ M)
  have hdiff : (a (M + 1) : ℤ) * c (M + 1) = 0 := by
    have h1 := hM.symm.trans hM1
    conv_rhs at h1 => rw [Finset.sum_range_succ]
    linarith
  have ha_ne : (a (M + 1) : ℤ) ≠ 0 := by exact_mod_cast (ha_pos (M + 1)).ne'
  exact hΦ (M + 1) ((mul_eq_zero.mp hdiff).resolve_left ha_ne)

private lemma isSlender_polynomial (R : Type) [CommRing R] [IsDomain R] :
    IsSlenderRing (Polynomial R) := by
  have hpq : IsCoprime (Polynomial.X : Polynomial R) (Polynomial.X - 1) :=
    ⟨1, -1, by ring⟩
  have hsep_monic : ∀ (u : Polynomial R), u.Monic → u.natDegree = 1 →
      ∀ f : Polynomial R, (∀ k : ℕ, u ^ k ∣ f) → f = 0 := by
    intro u hu hdeg f hdiv
    by_contra hf0
    obtain ⟨g, hg⟩ := hdiv (f.natDegree + 1)
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg; exact hf0 hg
    have hum : (u ^ (f.natDegree + 1)).Monic := hu.pow _
    have hnd : f.natDegree = (u ^ (f.natDegree + 1)).natDegree + g.natDegree := by
      conv_lhs => rw [hg]
      exact hum.natDegree_mul' hg0
    rw [hu.natDegree_pow, hdeg, mul_one] at hnd
    omega
  have hX_monic : (Polynomial.X : Polynomial R).Monic := Polynomial.monic_X
  have hX1_monic : (Polynomial.X - 1 : Polynomial R).Monic := Polynomial.monic_X_sub_C 1
  have hX1_deg : (Polynomial.X - 1 : Polynomial R).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  refine slender_of_eventually_zero Polynomial.X (Polynomial.X - 1) hpq
    (hsep_monic _ hX_monic Polynomial.natDegree_X)
    (hsep_monic _ hX1_monic hX1_deg) ?_
  rintro ⟨Φ, hΦ⟩
  let c : ℕ → Polynomial R := fun k => Φ (Pi.single k 1)
  let recPair : ℕ → ℕ × Polynomial R := Nat.rec (0, c 0) fun k prev =>
    let DNext := max prev.1 (prev.2.natDegree + k + 1) + 1
    (DNext, prev.2 + Polynomial.X ^ DNext * c (k + 1))
  let D : ℕ → ℕ := fun k => (recPair k).1
  have hS_eq : ∀ k : ℕ,
      (recPair k).2 = ∑ j ∈ Finset.range (k + 1), (Polynomial.X : Polynomial R) ^ (D j) * c j := by
    intro k
    induction k with
    | zero => simp [recPair, D]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
  have hD_succ : ∀ k : ℕ,
      D (k + 1) = max (D k)
        ((∑ j ∈ Finset.range (k + 1),
          (Polynomial.X : Polynomial R) ^ (D j) * c j).natDegree + k + 1) + 1 := by
    intro k
    rw [← hS_eq k]
  have hD_lt : ∀ k : ℕ, D k < D (k + 1) := fun k => by
    rw [hD_succ]; omega
  have hD_mono : Monotone D := (strictMono_nat_of_lt_succ hD_lt).monotone
  let x : ℕ → Polynomial R := fun k => Polynomial.X ^ (D k)
  let M : ℕ := (Φ x).natDegree
  have hPhi_eq : ∀ k : ℕ, M ≤ k →
      Φ x = ∑ j ∈ Finset.range (k + 1), Polynomial.X ^ (D j) * c j := by
    intro k hk
    let y : ℕ → Polynomial R := fun n =>
      if k + 1 ≤ n then Polynomial.X ^ (D n - D (k + 1)) else 0
    have hx_split : x = (∑ j ∈ Finset.range (k + 1),
        (Polynomial.X ^ (D j) : Polynomial R) • Pi.single j 1) +
        (Polynomial.X ^ (D (k + 1)) : Polynomial R) • y := by
      ext n
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hle : k + 1 ≤ n
      · have hsum0 : (∑ j ∈ Finset.range (k + 1),
            ((Polynomial.X ^ (D j) : Polynomial R) • Pi.single j (1 : Polynomial R) :
              ℕ → Polynomial R) n) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne : n ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [Pi.single_eq_of_ne hne]
        rw [hsum0, zero_add]
        dsimp only [x, y]
        rw [if_pos hle, ← pow_add, Nat.add_sub_of_le (hD_mono hle)]
      · have hlt : n < k + 1 := by omega
        have hsum : (∑ j ∈ Finset.range (k + 1),
            ((Polynomial.X ^ (D j) : Polynomial R) • Pi.single j (1 : Polynomial R) :
              ℕ → Polynomial R) n) = Polynomial.X ^ (D n) := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro j _ hnj
            simp [Pi.single_eq_of_ne (Ne.symm hnj)]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr hlt))
        rw [hsum]
        dsimp only [x, y]
        rw [if_neg hle, mul_zero, add_zero]
    let S := ∑ j ∈ Finset.range (k + 1), (Polynomial.X : Polynomial R) ^ (D j) * c j
    have hdvd : (Polynomial.X : Polynomial R) ^ (D (k + 1)) ∣ Φ x - S := by
      refine ⟨Φ y, ?_⟩
      conv_lhs => rw [hx_split]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      have hsum : ∑ j ∈ Finset.range (k + 1),
          Φ ((Polynomial.X ^ (D j) : Polynomial R) • Pi.single j 1) = S := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hsum, add_sub_cancel_left]
    have hdeg_lt : (Φ x - S).natDegree < D (k + 1) := by
      have h1 : (Φ x - S).natDegree ≤ max (Φ x).natDegree S.natDegree :=
        Polynomial.natDegree_sub_le (Φ x) S
      have hD_big : S.natDegree + k + 1 < D (k + 1) := by
        have hsucc := hD_succ k
        change D (k + 1) = max (D k) (S.natDegree + k + 1) + 1 at hsucc
        omega
      have hM_lt : (Φ x).natDegree < D (k + 1) := by
        change M < D (k + 1); omega
      omega
    by_contra hne
    have hsub_ne : Φ x - S ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg; exact hsub_ne hg
    have hum : ((Polynomial.X : Polynomial R) ^ (D (k + 1))).Monic := Polynomial.monic_X_pow _
    have hnd : (Φ x - S).natDegree =
        ((Polynomial.X : Polynomial R) ^ (D (k + 1))).natDegree + g.natDegree := by
      rw [hg, hum.natDegree_mul' hg0]
    rw [Polynomial.natDegree_X_pow] at hnd
    omega
  have hM := hPhi_eq M le_rfl
  have hM1 := hPhi_eq (M + 1) (Nat.le_succ M)
  have hdiff : (Polynomial.X : Polynomial R) ^ (D (M + 1)) * c (M + 1) = 0 := by
    have h1 := hM.symm.trans hM1
    conv_rhs at h1 => rw [Finset.sum_range_succ]
    have h2 := congrArg (fun z => z - ∑ j ∈ Finset.range (M + 1),
      (Polynomial.X : Polynomial R) ^ (D j) * c j) h1.symm
    simpa [add_sub_cancel_left] using h2
  have hX_ne : (Polynomial.X : Polynomial R) ^ (D (M + 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  exact hΦ (M + 1) ((mul_eq_zero.mp hdiff).resolve_left hX_ne)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_501696_c2.main :=
  ⟨part1, isSlender_int, isSlender_polynomial, not_isSlender_field, not_isSlender_zmod⟩
