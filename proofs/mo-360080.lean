import OMAStatements.S_mo_360080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  have hfr : ∀ r, f r = (algebraMap R S r, Ideal.Quotient.mk (Ideal.span {a}) r) := fun r => rfl
  have hqa : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  refine ⟨?_, ?_⟩
  · intro T _ u v h
    have hf : ∀ r, u (f r) = v (f r) := fun r => RingHom.congr_fun h r
    set e : S × Q := (1, 0) with he
    set w : S × Q := (IsLocalization.Away.invSelf a, 0) with hw
    have h1 : f a * w = e := by
      rw [hfr, hw, he, Prod.mk_mul_mk, IsLocalization.Away.mul_invSelf, mul_zero]
    have h2 : f a * e = f a := by
      rw [hfr, he, Prod.mk_mul_mk, mul_one, mul_zero, hqa]
    have h3 : w * e = w := by
      rw [hw, he, Prod.mk_mul_mk, mul_one, mul_zero]
    set c := u (f a) with hc
    have hcv : v (f a) = c := (hf a).symm
    have hx : u e = c * u w := by rw [← h1, map_mul]
    have hy : v e = c * v w := by rw [← h1, map_mul, hcv]
    have hcx : c * u e = c := by rw [hc, ← map_mul, h2]
    have hcy : c * v e = c := by rw [← hcv, ← map_mul, h2]
    have hxy : u e = v e := by
      have e1 : v e * u e = u e := by
        rw [hx, ← mul_assoc, mul_comm (v e), hcy]
      have e2 : u e * v e = v e := by
        rw [hy, ← mul_assoc, mul_comm (u e), hcx]
      rw [← e1, mul_comm, e2]
    have huw : u w = v w := by
      calc u w = u w * u e := by rw [← map_mul, h3]
        _ = u w * (c * v w) := by rw [hxy, hy]
        _ = v w * (c * u w) := by ring
        _ = v w * v e := by rw [← hx, hxy]
        _ = v w := by rw [← map_mul, h3]
    apply RingHom.ext
    intro z
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a z.1
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective z.2
    have hz : z = e * f r * w ^ n + (1 - e) * f r' := by
      have hinv : (IsLocalization.Away.invSelf a : S) ^ n * algebraMap R S a ^ n = 1 := by
        rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_mul, Prod.pow_fst, Prod.fst_sub, Prod.fst_one, he, hw,
          hfr, sub_self, zero_mul, add_zero, one_mul]
        rw [← hr, mul_assoc, mul_comm (algebraMap R S a ^ n), hinv, mul_one]
      · simp only [Prod.snd_add, Prod.snd_mul, Prod.pow_snd, Prod.snd_sub, Prod.snd_one, he, hw,
          hfr, zero_mul, sub_zero, one_mul, zero_add, hr']
    rw [hz]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hxy, huw, hf]
  · intro _ _ _ hs
    obtain ⟨r, hr⟩ := hs (1, 0)
    rw [hfr, Prod.mk.injEq] at hr
    obtain ⟨hr1, hr2⟩ := hr
    have hrmem : r ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp hr2
    have hna : ¬ IsUnit a := by
      intro hu
      have : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
      have h0 : (0 : Q) = 1 := by
        rw [← map_zero (Ideal.Quotient.mk (Ideal.span {a})), ← map_one (Ideal.Quotient.mk (Ideal.span {a}))]
        exact Ideal.Quotient.eq.mpr (by rw [this]; trivial)
      exact zero_ne_one h0
    have hamax : a ∈ IsLocalRing.maximalIdeal R := hna
    have hrmax : r ∈ IsLocalRing.maximalIdeal R := by
      have : Ideal.span {a} ≤ IsLocalRing.maximalIdeal R :=
        (Ideal.span_singleton_le_iff_mem _).mpr hamax
      exact this hrmem
    have hu : IsUnit (1 - r) := by
      by_contra hn
      have h1 : 1 - r ∈ IsLocalRing.maximalIdeal R := hn
      have := (IsLocalRing.maximalIdeal R).add_mem h1 hrmax
      rw [sub_add_cancel] at this
      exact (IsLocalRing.maximalIdeal R).ne_top_iff_one.mp (IsLocalRing.maximalIdeal.isMaximal R).ne_top this
    have hu' := hu.map (algebraMap R S)
    rw [map_sub, map_one, hr1, sub_self] at hu'
    exact not_isUnit_zero hu'
