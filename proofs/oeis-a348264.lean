import OMAStatements.S_oeis_a348264
import Mathlib

namespace OMA.W224

open OMA.S_oeis_a348264

theorem mem_ud {n d : ℕ} : d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ Nat.Coprime d (n / d) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

theorem mem_ud_mul {a r d : ℕ} (hr : r.Prime) (ha : a ≠ 0) (hra : ¬ r ∣ a) :
    d ∈ unitaryDivisors (a * r) ↔ d ∈ unitaryDivisors a ∨ ∃ e ∈ unitaryDivisors a, d = e * r := by
  have hr0 : 0 < r := hr.pos
  have har : a * r ≠ 0 := Nat.mul_ne_zero ha hr.ne_zero
  simp only [mem_ud]
  constructor
  · rintro ⟨hd, -, hc⟩
    by_cases hrd : r ∣ d
    · obtain ⟨e, rfl⟩ := hrd
      right
      refine ⟨e, ?_, by ring⟩
      have he : e ∣ a := by
        have : e * r ∣ a * r := by rw [mul_comm e r]; exact hd
        exact (Nat.mul_dvd_mul_iff_right hr0).mp this
      refine ⟨he, ha, ?_⟩
      have h2 : a * r / (r * e) = a / e := by
        rw [mul_comm r e]; exact Nat.mul_div_mul_right a e hr0
      rw [h2] at hc
      exact Nat.Coprime.coprime_mul_left hc
    · left
      have hcop : Nat.Coprime r d := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrd
      have hda : d ∣ a := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hd
      refine ⟨hda, ha, ?_⟩
      have h2 : a * r / d = a / d * r := (Nat.div_mul_right_comm hda r).symm
      rw [h2] at hc
      exact Nat.Coprime.coprime_mul_right_right hc
  · rintro (⟨hda, -, hc⟩ | ⟨e, ⟨hea, -, hc⟩, rfl⟩)
    · refine ⟨Dvd.dvd.mul_right hda r, har, ?_⟩
      have h2 : a * r / d = a / d * r := (Nat.div_mul_right_comm hda r).symm
      rw [h2]
      have hrd : ¬ r ∣ d := fun h => hra (h.trans hda)
      have hcop : Nat.Coprime d r := ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrd).symm
      exact Nat.Coprime.mul_right hc hcop
    · refine ⟨Nat.mul_dvd_mul_right hea r, har, ?_⟩
      have h2 : a * r / (e * r) = a / e := Nat.mul_div_mul_right a e hr0
      rw [h2]
      have hrd : ¬ r ∣ a / e := fun h => hra (h.trans (Nat.div_dvd_of_dvd hea))
      have hcop : Nat.Coprime r (a / e) := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrd
      exact Nat.Coprime.mul_left hc hcop

theorem uphi_mul {e r : ℕ} (hr : r.Prime) (he : e ≠ 0) (hre : ¬ r ∣ e) :
    uphi (e * r) = uphi e * (r - 1) := by
  unfold uphi
  have hpf : (e * r).primeFactors = insert r e.primeFactors := by
    rw [Nat.primeFactors_mul he hr.ne_zero, hr.primeFactors]
    ext x; simp
  have hnot : r ∉ e.primeFactors := by
    intro h; exact hre (Nat.dvd_of_mem_primeFactors h)
  rw [hpf, Finset.prod_insert hnot, mul_comm]
  have hf : (e * r).factorization = e.factorization + r.factorization :=
    Nat.factorization_mul he hr.ne_zero
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hpr : p ≠ r := fun h => hnot (h ▸ hp)
    rw [hf, Finsupp.add_apply, hr.factorization, Finsupp.single_apply, if_neg (Ne.symm hpr),
      add_zero]
  · rw [hf, Finsupp.add_apply, hr.factorization, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hre, zero_add, pow_one]

theorem uphi_le {d : ℕ} (hd : d ≠ 0) : uphi d ≤ d := by
  unfold uphi
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_le_prod' (fun p _ => Nat.sub_le _ _)

theorem uphi_pos (d : ℕ) : 0 < uphi d := by
  unfold uphi
  apply Finset.prod_pos
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hf0 : d.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  have hf : 0 < d.factorization p := Nat.pos_of_ne_zero hf0
  have : 2 ≤ p ^ d.factorization p :=
    le_trans hpp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hf) p)
  omega

theorem F_mul {a r : ℕ} (hr : r.Prime) (ha : a ≠ 0) (har : a + 1 < r) :
    A348173 (a * r) = r * A348173 a := by
  have hra : ¬ r ∣ a := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h; omega
  have himg : (unitaryDivisors (a * r)).image uphi =
      (unitaryDivisors a).image uphi ∪
        ((unitaryDivisors a).image uphi).image (fun v => v * (r - 1)) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_union, mem_ud_mul hr ha hra]
    constructor
    · rintro ⟨d, hd | ⟨e, he, rfl⟩, rfl⟩
      · exact Or.inl ⟨d, hd, rfl⟩
      · right
        have he0 : e ≠ 0 := by
          rintro rfl
          have := (mem_ud.mp he).1; rw [zero_dvd_iff] at this; exact ha this
        refine ⟨uphi e, ⟨e, he, rfl⟩, ?_⟩
        have hre : ¬ r ∣ e := fun h => hra (h.trans (mem_ud.mp he).1)
        rw [uphi_mul hr he0 hre]
    · rintro (⟨d, hd, rfl⟩ | ⟨w, ⟨e, he, rfl⟩, rfl⟩)
      · exact ⟨d, Or.inl hd, rfl⟩
      · refine ⟨e * r, Or.inr ⟨e, he, rfl⟩, ?_⟩
        have he0 : e ≠ 0 := by
          rintro rfl
          have := (mem_ud.mp he).1; rw [zero_dvd_iff] at this; exact ha this
        have hre : ¬ r ∣ e := fun h => hra (h.trans (mem_ud.mp he).1)
        rw [uphi_mul hr he0 hre]
  have hbound : ∀ v ∈ (unitaryDivisors a).image uphi, 1 ≤ v ∧ v ≤ a := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    have hda := (mem_ud.mp hd).1
    have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hda; exact ha hda
    exact ⟨uphi_pos d, (uphi_le hd0).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hda)⟩
  have hdisj : Disjoint ((unitaryDivisors a).image uphi)
      (((unitaryDivisors a).image uphi).image (fun v => v * (r - 1))) := by
    rw [Finset.disjoint_left]
    intro v hv hv2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv2
    have h1 := hbound _ hv
    have h2 := hbound _ hw
    have : 1 * (r - 1) ≤ w * (r - 1) := Nat.mul_le_mul_right _ h2.1
    omega
  unfold A348173
  have hs : ∑ x ∈ ((unitaryDivisors a).image uphi).image (fun v => v * (r - 1)), x =
      ∑ x ∈ (unitaryDivisors a).image uphi, x * (r - 1) := by
    apply Finset.sum_image
    intro x _ y _ hxy
    have : 0 < r - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right this hxy
  rw [himg, Finset.sum_union hdisj, hs, ← Finset.sum_mul]
  have : r = 1 + (r - 1) := by omega
  conv_rhs => rw [this]
  ring

theorem ps_eq (m : ℕ) : ∑ k ∈ Finset.range (m + 1), A219977 k = if m % 4 = 0 then 1 else 0 := by
  induction m with
  | zero => simp [A219977]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold A219977
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 2 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 3 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp [h, h1]

theorem F84 : A348173 84 = 78 := by decide +kernel
theorem F78 : A348173 78 = 39 := by decide +kernel
theorem F39 : A348173 39 = 39 := by decide +kernel

theorem A_eq_two {r : ℕ} (hr : r.Prime) (h100 : 100 ≤ r) : A348264 (84 * r) = 2 := by
  have e1 : A348173 (84 * r) = 78 * r := by rw [F_mul hr (by norm_num) (by omega), F84, mul_comm]
  have e2 : A348173 (78 * r) = 39 * r := by rw [F_mul hr (by norm_num) (by omega), F78, mul_comm]
  have e3 : A348173 (39 * r) = 39 * r := by rw [F_mul hr (by norm_num) (by omega), F39, mul_comm]
  have hr0 := hr.pos
  unfold A348264
  have h2 : (2 : ℕ) ∈ {k | A348173 (A348173^[k] (84 * r)) = A348173^[k] (84 * r)} := by
    simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [e1, e2, e3]
  apply le_antisymm (Nat.sInf_le h2)
  have hm := Nat.sInf_mem ⟨2, h2⟩
  by_contra hlt
  rw [not_le] at hlt
  interval_cases h : sInf {k | A348173 (A348173^[k] (84 * r)) = A348173^[k] (84 * r)}
  · simp only [Set.mem_ofPred_eq, Function.iterate_zero_apply] at hm
    rw [e1] at hm; omega
  · simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', Function.iterate_zero_apply] at hm
    rw [e1, e2] at hm; omega

end OMA.W224

open OMA.S_oeis_a348264 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348264.main) := by
  rintro ⟨c, d, h⟩
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (c + 100)
  have h1 : ((A348264 (84 * r - c + c) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (84 * r - c + d + 1), A219977 k := h (84 * r - c)
  have hc : 84 * r - c + c = 84 * r := by omega
  rw [hc, OMA.W224.A_eq_two hr (by omega), OMA.W224.ps_eq] at h1
  split_ifs at h1 <;> norm_num at h1
