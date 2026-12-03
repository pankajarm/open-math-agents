import OMAStatements.S_mo_177482
import Mathlib

def OMA.mo177482_G : Subgroup ℂˣ where
  carrier := {z | ∃ n : ℕ, z ^ (2 ^ n) = 1}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, mul_comm, pow_mul, hn, one_pow]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

theorem OMA.mo177482_ord (z : ℂˣ) (hz : z ∈ OMA.mo177482_G) : ∃ a : ℕ, orderOf z = 2 ^ a := by
  obtain ⟨n, hn⟩ := hz
  have : orderOf z ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp this
  exact ⟨a, ha⟩

theorem OMA.mo177482_key (g h : ℂˣ) (hg : g ∈ OMA.mo177482_G) (hh : h ∈ OMA.mo177482_G)
    (hle : orderOf g ∣ orderOf h) : ∃ i : ℕ, h ^ i = g := by
  have hpos : 0 < orderOf h := by
    obtain ⟨n, hn⟩ := hh
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ n, by positivity, hn⟩)
  haveI : NeZero (orderOf h) := ⟨hpos.ne'⟩
  have hprim : IsPrimitiveRoot (h : ℂ) (orderOf h) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf h)
  have hgpow : (g : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp hle, Units.val_one]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hgpow
  exact ⟨i, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hi)⟩

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨OMA.mo177482_G, ?_, ?_⟩
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    set N := Nat.card OMA.mo177482_G
    have hζ := Complex.isPrimitiveRoot_exp (2 ^ N) (by positivity)
    have hne : Complex.exp (2 * Real.pi * Complex.I / ((2 ^ N : ℕ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    let u : ℂˣ := Units.mk0 _ hne
    have hu : u ∈ OMA.mo177482_G := ⟨N, Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]; exact hζ.pow_eq_one)⟩
    have hord : orderOf u = 2 ^ N := by
      rw [← orderOf_units]; exact hζ.eq_orderOf.symm
    have h1 := orderOf_le_card (G := OMA.mo177482_G) (x := ⟨u, hu⟩)
    rw [Subgroup.orderOf_mk, hord] at h1
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  · intro H K
    by_contra hc
    push_neg at hc
    obtain ⟨hhK, hkH⟩ := hc
    rw [SetLike.not_le_iff_exists] at hhK hkH
    obtain ⟨h, hH, hK⟩ := hhK
    obtain ⟨k, hK', hH'⟩ := hkH
    obtain ⟨a, ha⟩ := OMA.mo177482_ord h h.2
    obtain ⟨b, hb⟩ := OMA.mo177482_ord k k.2
    rcases le_total a b with hab | hab
    · obtain ⟨i, hi⟩ := OMA.mo177482_key h k h.2 k.2
        (by rw [ha, hb]; exact Nat.pow_dvd_pow 2 hab)
      have : k ^ i = h := Subtype.ext (by rw [Subgroup.coe_pow]; exact hi)
      exact hK (this ▸ K.pow_mem hK' i)
    · obtain ⟨i, hi⟩ := OMA.mo177482_key k h k.2 h.2
        (by rw [ha, hb]; exact Nat.pow_dvd_pow 2 hab)
      have : h ^ i = k := Subtype.ext (by rw [Subgroup.coe_pow]; exact hi)
      exact hH' (this ▸ H.pow_mem hH i)
