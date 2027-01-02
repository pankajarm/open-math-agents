import OMAStatements.S_mo_309415_c2
import Mathlib

namespace ArchSpa
open Filter Topology OMA.S_mo_309415_c2

noncomputable def ext (v : MulRingSeminorm ℤ) (q : ℚ) : ℝ := v q.num / v (q.den : ℤ)

lemma ext_eq (v : MulRingSeminorm ℤ) (hv : ∀ n, v n = 0 → n = 0) (a b : ℤ) (hb : b ≠ 0) :
    ext v ((a : ℚ) / b) = v a / v b := by
  unfold ext
  have h1 : v b ≠ 0 := fun h => hb (hv _ h)
  have h2 : v ((((a : ℚ) / b).den : ℕ) : ℤ) ≠ 0 := fun h => by
    have := hv _ h; exact ((a : ℚ) / b).den_nz (by exact_mod_cast this)
  rw [div_eq_div_iff h2 h1, ← map_mul, ← map_mul]
  congr 1
  have h3 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h4 : (((a : ℚ) / b).den : ℚ) ≠ 0 := by exact_mod_cast ((a : ℚ) / b).den_nz
  have h5 : (((a : ℚ) / b).num : ℚ) / (((a : ℚ) / b).den : ℚ) = (a : ℚ) / b := Rat.num_div_den _
  rw [div_eq_div_iff h4 h3] at h5
  exact_mod_cast h5

noncomputable def extA (v : MulRingSeminorm ℤ) (hv : ∀ n, v n = 0 → n = 0) : AbsoluteValue ℚ ℝ where
  toFun := ext v
  map_mul' x y := by
    have hx : ((x.den : ℤ)) ≠ 0 := by exact_mod_cast x.den_nz
    have hy : ((y.den : ℤ)) ≠ 0 := by exact_mod_cast y.den_nz
    have h : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℤ) : ℚ) := by
      push_cast
      rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
    rw [h, ext_eq v hv _ _ (mul_ne_zero hx hy), map_mul, map_mul]
    unfold ext
    rw [div_mul_div_comm]
  nonneg' x := div_nonneg (apply_nonneg v _) (apply_nonneg v _)
  eq_zero' x := by
    unfold ext
    have h2 : v ((x.den : ℕ) : ℤ) ≠ 0 := fun h => by
      have := hv _ h; exact x.den_nz (by exact_mod_cast this)
    constructor
    · intro h
      rcases div_eq_zero_iff.1 h with h | h
      · exact Rat.num_eq_zero.1 (hv _ h)
      · exact absurd h h2
    · rintro rfl; simp
  add_le' x y := by
    have hx : ((x.den : ℤ)) ≠ 0 := by exact_mod_cast x.den_nz
    have hy : ((y.den : ℤ)) ≠ 0 := by exact_mod_cast y.den_nz
    have h : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℤ) : ℚ) := by
      have hx' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      have hy' : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
      push_cast
      nth_rewrite 1 [← Rat.num_div_den x, ← Rat.num_div_den y]
      rw [div_add_div _ _ hx' hy']
      ring
    have vx : 0 < v (x.den : ℤ) := lt_of_le_of_ne (apply_nonneg v _) fun h => hx (hv _ h.symm)
    have vy : 0 < v (y.den : ℤ) := lt_of_le_of_ne (apply_nonneg v _) fun h => hy (hv _ h.symm)
    rw [h, ext_eq v hv _ _ (mul_ne_zero hx hy), map_mul]
    unfold ext
    rw [div_add_div _ _ vx.ne' vy.ne']
    gcongr
    refine (map_add_le_add v _ _).trans ?_
    rw [map_mul, map_mul]
    linarith [mul_comm (v y.num) (v (x.den : ℤ))]

lemma extA_int (v : MulRingSeminorm ℤ) (hv : ∀ n, v n = 0 → n = 0) (n : ℤ) : extA v hv (n : ℚ) = v n := by
  have := ext_eq v hv n 1 one_ne_zero
  rw [map_one, div_one, Int.cast_one, div_one] at this
  exact this

lemma int_nat {P : ℤ → Prop} (h : ∀ n : ℕ, P n) (hn : ∀ n, P n → P (-n)) (n : ℤ) : P n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact h m
  · exact hn _ (h m)

lemma bdd_of_pow (x C : ℝ) (h : ∀ k : ℕ, x ^ k ≤ C) : x ≤ 1 := by
  by_contra hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 hx)
  exact absurd (h k) (not_le.2 hk)

/-- a nonzero kernel gives the trivial seminorm modulo a prime -/
lemma ker_case (v : MulRingSeminorm ℤ) (n₀ : ℤ) (h0 : v n₀ = 0) (hn : n₀ ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∀ n : ℤ, v n = if (p : ℤ) ∣ n then 0 else 1 := by
  have hex : ∃ p : ℕ, p.Prime ∧ v (p : ℤ) = 0 := by
    have key : ∀ m : ℕ, m ≠ 0 → v (m : ℤ) = 0 → ∃ p : ℕ, p.Prime ∧ v (p : ℤ) = 0 := by
      intro m
      induction m using Nat.recOnMul with
      | zero => intro h; exact absurd rfl h
      | one => intro _ h; simp at h
      | prime p hp => intro _ h; exact ⟨p, hp, h⟩
      | mul a b iha ihb =>
        intro hab h
        push_cast at h
        rw [map_mul] at h
        rcases mul_eq_zero.1 h with h | h
        · exact iha (left_ne_zero_of_mul hab) h
        · exact ihb (right_ne_zero_of_mul hab) h
    refine key n₀.natAbs (Int.natAbs_ne_zero.2 hn) ?_
    rcases Int.natAbs_eq n₀ with h | h
    · rw [← h]; exact h0
    · rw [h, map_neg_eq_map] at h0; exact h0
  obtain ⟨p, hp, hv⟩ := hex
  have hdiv : ∀ n : ℤ, (p : ℤ) ∣ n → v n = 0 := by
    rintro _ ⟨c, rfl⟩; rw [map_mul, hv, zero_mul]
  have hmod : ∀ a b : ℤ, (p : ℤ) ∣ a - b → v a ≤ v b := by
    intro a b h
    have := map_add_le_add v b (a - b)
    rw [hdiv _ h, add_zero, add_sub_cancel] at this
    exact this
  have hle : ∀ n : ℤ, v n ≤ 1 := by
    intro n
    refine bdd_of_pow _ (∑ i ∈ Finset.range p, v (i : ℤ)) fun k => ?_
    rw [← map_pow]
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg (n ^ k) hp0.ne'
    have h2 := Int.emod_lt_of_pos (n ^ k) hp0
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h1
    refine (hmod (n ^ k) (r : ℤ) ?_).trans ?_
    · rw [← hr]; exact Int.dvd_self_sub_emod
    · refine Finset.single_le_sum (f := fun i : ℕ => v (i : ℤ)) (fun i _ => apply_nonneg v _) ?_
      rw [Finset.mem_range]; rw [hr] at h2; exact_mod_cast h2
  refine ⟨p, hp, fun n => ?_⟩
  split_ifs with h
  · exact hdiv n h
  · have hcop : IsCoprime (n : ℤ) p :=
      ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).symm
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : v 1 ≤ v (a * n) := hmod _ _ ⟨b, by linear_combination -hab⟩
    rw [map_one, map_mul] at h1
    have h2 := hle a
    have h3 := hle n
    have h4 := apply_nonneg v n
    nlinarith

lemma classify (v : MulRingSeminorm ℤ) :
      (∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ n : ℤ, v n = |(n : ℝ)| ^ s) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ s : ℝ, 0 < s ∧ ∀ n : ℤ, v n = (padicNorm p n : ℝ) ^ s) ∨
      (∀ n : ℤ, v n = if n = 0 then 0 else 1) ∨
      (∃ p : ℕ, p.Prime ∧ ∀ n : ℤ, v n = if (p : ℤ) ∣ n then 0 else 1) := by
  by_cases hk : ∃ n₀, v n₀ = 0 ∧ n₀ ≠ 0
  · obtain ⟨n₀, h0, hn⟩ := hk
    exact Or.inr (Or.inr (Or.inr (ker_case v n₀ h0 hn)))
  · have hv : ∀ n, v n = 0 → n = 0 := by
      intro n hn; by_contra h; exact hk ⟨n, hn, h⟩
    have inv : ∀ (f : AbsoluteValue ℚ ℝ), (extA v hv).IsEquiv f → ∃ s : ℝ, 0 < s ∧ ∀ n : ℤ, v n = f n ^ s := by
      intro f hf
      obtain ⟨c, hc, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 hf.symm
      refine ⟨c, hc, fun n => ?_⟩
      rw [← extA_int v hv n, ← h]
    by_cases ht : (extA v hv).IsNontrivial
    · rcases Rat.AbsoluteValue.equiv_real_or_padic _ ht with h | ⟨p, ⟨hp, h⟩, -⟩
      · left
        obtain ⟨s, hs, hs2⟩ := inv _ h
        have hs3 : ∀ n : ℤ, v n = |(n : ℝ)| ^ s := by
          intro n; rw [hs2 n]; simp
        refine ⟨s, hs, ?_, hs3⟩
        have h2 := hs3 2
        have h3 := map_add_le_add v 1 1
        rw [map_one] at h3
        have h4 : (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := by
          have : v 2 ≤ 2 := by norm_num at h3 ⊢; exact h3
          rw [h2] at this
          simpa using this
        exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h4
      · right; left
        obtain ⟨s, hs, hs2⟩ := inv _ h
        exact ⟨p, hp.out, s, hs, fun n => by rw [hs2 n]; rfl⟩
    · right; right; left
      intro n
      split_ifs with h
      · rw [h, map_zero]
      · rw [← extA_int v hv n]
        by_contra h1
        exact ht ⟨n, by exact_mod_cast h, h1⟩

noncomputable def arch (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : MulRingSeminorm ℤ where
  toFun n := |(n : ℝ)| ^ s
  map_zero' := by simp [Real.zero_rpow h0.ne']
  map_one' := by simp
  map_mul' a b := by push_cast; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  add_le' a b := by
    push_cast
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) h0.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) h0.le h1)
  neg' a := by simp

end ArchSpa

open ArchSpa OMA.S_mo_309415_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_309415_c2.main := by
  refine ⟨classify, fun s h0 h1 => ⟨arch s h0 h1, fun _ => rfl⟩, ?_, arch 1 one_pos le_rfl, ?_, ?_, ?_⟩
  · intro n
    split_ifs with h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      simp [h, Real.zero_rpow hs'.ne']
    · have h1 : |(n : ℝ)| ≠ 0 := by simpa using h
      have h2 := (Real.continuousAt_const_rpow h1 (b := 0)).tendsto
      rw [Real.rpow_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  · intro n; exact Real.rpow_one _
  · intro v
    have hw : ∀ n : ℤ, arch 1 one_pos le_rfl n = |(n : ℝ)| := fun n => Real.rpow_one _
    constructor
    · rintro ⟨n, hn⟩
      rcases classify v with ⟨s, h0, h1, h⟩ | ⟨p, hp, s, hs, h⟩ | h | ⟨p, hp, h⟩
      · intro a b
        rw [h, h, hw, hw]
        exact Real.rpow_le_rpow_iff (abs_nonneg _) (abs_nonneg _) h0
      · exfalso
        rw [h] at hn
        haveI : Fact p.Prime := ⟨hp⟩
        have h2 : (padicNorm p n : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int n
        have h3 : (0 : ℝ) ≤ (padicNorm p n : ℝ) := by exact_mod_cast padicNorm.nonneg _
        exact absurd hn (not_lt.2 (Real.rpow_le_one h3 h2 hs.le))
      · exfalso; rw [h] at hn; split_ifs at hn <;> norm_num at hn
      · exfalso; rw [h] at hn; split_ifs at hn <;> norm_num at hn
    · intro h
      refine ⟨2, ?_⟩
      have h2 := h 2 1
      rw [hw, hw, map_one] at h2
      by_contra h3
      have := h2.1 (not_lt.1 h3)
      norm_num at this
  · intro S
    have hw : ∀ n : ℤ, arch 1 one_pos le_rfl n = |(n : ℝ)| := fun n => Real.rpow_one _
    refine forall₂_congr fun a _ => ?_
    rw [hw]
    have : |(a : ℝ)| ≤ 1 ↔ |a| ≤ 1 := by exact_mod_cast Iff.rfl
    rw [this, abs_le]
    omega
