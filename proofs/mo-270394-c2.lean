import OMAStatements.S_mo_270394_c2
import Mathlib

namespace P1CI

section ring
variable {R : Type} [CommRing R] [IsDomain R] {x y a b c d f g : R} {k : ℕ}

theorem key (hx : x ≠ 0) (hxy : ∀ i j u, x ^ i ∣ y ^ j * u → x ^ i ∣ u) (hf : f ≠ 0) {u : R}
    (h1 : f ∣ x ^ k * u) (h2 : f ∣ y ^ k * u) : f ∣ u := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have e : y ^ k * s = x ^ k * t := mul_left_cancel₀ hf (by linear_combination (-y ^ k) * hs + x ^ k * ht)
  obtain ⟨w, hw⟩ := hxy k k s ⟨t, e⟩
  exact ⟨w, mul_left_cancel₀ (pow_ne_zero k hx) (by rw [hs, hw]; ring)⟩

theorem regular (hx : x ≠ 0) (hxy : ∀ i j u, x ^ i ∣ y ^ j * u → x ^ i ∣ u) (hf : f ≠ 0)
    (h1 : a * f + b * g = x ^ k) (h2 : c * f + d * g = y ^ k) {u : R} (h : f ∣ g * u) : f ∣ u := by
  obtain ⟨t, ht⟩ := h
  exact key (k := k) hx hxy hf ⟨a * u + b * t, by rw [← h1]; linear_combination b * ht⟩
    ⟨c * u + d * t, by rw [← h2]; linear_combination d * ht⟩

theorem inj (hx : x ≠ 0) (hxy : ∀ i j u, x ^ i ∣ y ^ j * u → x ^ i ∣ u) (hf : f ≠ 0)
    (h1 : a * f + b * g = x ^ k) (h2 : c * f + d * g = y ^ k) {u p q : R}
    (h : (a * d - b * c) * u = x ^ k * p + y ^ k * q) : ∃ α β, α * f + β * g = u := by
  obtain ⟨z, hz⟩ := hxy k k (b * u + f * q) ⟨d * u - f * p, by
    rw [← h1, ← h2] at *; linear_combination (-f) * h⟩
  have hz2 : d * u - f * p = y ^ k * z := mul_left_cancel₀ (pow_ne_zero k hx) (by
    have : y ^ k * (b * u + f * q) = x ^ k * (d * u - f * p) := by
      rw [← h1, ← h2] at *; linear_combination (-f) * h
    rw [← this, hz]; ring)
  obtain ⟨w, hw⟩ := key (k := k) (u := u - g * z) hx hxy hf
    ⟨a * (u - g * z) + g * (a * z - q), by rw [← h1] at *; linear_combination g * hz⟩
    ⟨c * (u - g * z) + g * (p + c * z), by rw [← h2] at *; linear_combination g * hz2⟩
  exact ⟨w, z, by linear_combination -hw⟩

theorem colon (hx : x ≠ 0) (hxy : ∀ i j u, x ^ i ∣ y ^ j * u → x ^ i ∣ u)
    {m : ℕ} {u p q r s : R} (h1 : x * u = x ^ (m + 1) * p + y ^ (m + 1) * q)
    (h2 : y * u = x ^ (m + 1) * r + y ^ (m + 1) * s) :
    ∃ σ p' q', u = x ^ m * y ^ m * σ + x ^ (m + 1) * p' + y ^ (m + 1) * q' := by
  obtain ⟨q1, hq⟩ := hxy 1 (m + 1) q ⟨u - x ^ m * p, by linear_combination -h1⟩
  have e1 : u = x ^ m * p + y ^ (m + 1) * q1 := mul_left_cancel₀ hx (by rw [h1, hq]; ring)
  obtain ⟨s1, hs⟩ := hxy m (m + 1) (s - y * q1) ⟨y * p - x * r, by
    rw [e1] at h2; linear_combination -h2⟩
  have e2 : y * p - x * r = y ^ (m + 1) * s1 := mul_left_cancel₀ (pow_ne_zero m hx) (by
    rw [e1] at h2; linear_combination h2 + y ^ (m + 1) * hs)
  obtain ⟨p1, hp⟩ := hxy 1 1 (p - y ^ m * s1) ⟨r, by linear_combination e2⟩
  exact ⟨s1, p1, q1, by rw [e1]; linear_combination x ^ m * hp⟩

theorem f_ne (hx : x ≠ 0) (hxy : ∀ i j u, x ^ i ∣ y ^ j * u → x ^ i ∣ u)
    (h1 : a * f + b * g = x ^ k) (h2 : c * f + d * g = y ^ k)
    (hI : ¬ ∃ α β, α * f + β * g = 1) : f ≠ 0 := by
  rintro rfl
  have hxk := pow_ne_zero k hx
  have hg : g ≠ 0 := by
    rintro rfl
    exact hxk (by rw [← h1]; ring)
  have e : y ^ k * b = x ^ k * d := mul_left_cancel₀ hg (by linear_combination y ^ k * h1 - x ^ k * h2)
  obtain ⟨t, ht⟩ := hxy k k b ⟨d, e⟩
  exact hI ⟨0, t, mul_left_cancel₀ hxk (by linear_combination h1 - g * ht)⟩

end ring

open MvPowerSeries

variable {K : Type} [Field K]

theorem X_dvd (i j : ℕ) (u : MvPowerSeries (Fin 2) K)
    (h : (X 0 : MvPowerSeries (Fin 2) K) ^ i ∣ X 1 ^ j * u) : (X 0 : MvPowerSeries (Fin 2) K) ^ i ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h (Finsupp.single 1 j + m) (by simpa using hm)
  rwa [X_pow_eq, coeff_add_monomial_mul, one_mul] at this

theorem split_const (s : MvPowerSeries (Fin 2) K) :
    ∃ (c : K) (p q : MvPowerSeries (Fin 2) K), s = C c + X 0 * p + X 1 * q := by
  let t : MvPowerSeries (Fin 2) K := fun m => if m 0 = 0 then coeff m s else 0
  have ht : ∀ m, coeff m t = if m 0 = 0 then coeff m s else 0 := fun m => rfl
  obtain ⟨p, hp⟩ : (X 0 : MvPowerSeries (Fin 2) K) ∣ s - t := by
    rw [X_dvd_iff]
    intro m hm
    rw [map_sub, ht, if_pos hm, sub_self]
  obtain ⟨q, hq⟩ : (X 1 : MvPowerSeries (Fin 2) K) ∣ t - C (coeff 0 s) := by
    classical
    rw [X_dvd_iff]
    intro m hm
    rw [map_sub, ht, coeff_C]
    by_cases h0 : m 0 = 0
    · have : m = 0 := by
        ext i; fin_cases i
        · exact h0
        · exact hm
      simp [this]
    · have : m ≠ 0 := by rintro rfl; exact h0 rfl
      simp [this, h0]
  exact ⟨_, p, q, by rw [← hp, ← hq]; ring⟩

end P1CI

open P1CI MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_270394_c2.main := by
  intro K _ k hk f a ha hI
  have : Nontrivial (MvPowerSeries (Fin 2) K) := inferInstance
  have : IsDomain (MvPowerSeries (Fin 2) K) := NoZeroDivisors.to_isDomain _
  have hx : (X 0 : MvPowerSeries (Fin 2) K) ≠ 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single 0 1)) h
    rw [coeff_index_single_self_X, map_zero] at this
    exact one_ne_zero this
  have h1 : a 0 0 * f 0 + a 0 1 * f 1 = X 0 ^ k := by rw [← ha 0, Fin.sum_univ_two]
  have h2 : a 1 0 * f 0 + a 1 1 * f 1 = X 1 ^ k := by rw [← ha 1, Fin.sum_univ_two]
  have hmem : ∀ u, u ∈ Ideal.span (Set.range f) ↔ ∃ α β, α * f 0 + β * f 1 = u := by
    intro u
    have : Set.range f = {f 0, f 1} := by
      ext z; simp [Fin.exists_fin_two, eq_comm]
    rw [this, Ideal.mem_span_pair]
  have hf : f 0 ≠ 0 := f_ne hx X_dvd h1 h2 (fun h => hI ((Ideal.eq_top_iff_one _).mpr ((hmem 1).mpr h)))
  have hreg : ∀ g, f 0 ∣ f 1 * g → f 0 ∣ g := fun g h => regular hx X_dvd hf h1 h2 h
  refine ⟨⟨hf, hreg⟩, ?_, ?_⟩
  · intro g h hgh
    obtain ⟨w, hw⟩ := hreg h ⟨-g, by linear_combination hgh⟩
    refine ⟨-w, mul_left_cancel₀ hf ?_, by rw [hw]; ring⟩
    rw [hw] at hgh
    linear_combination hgh
  set I := Ideal.span (Set.range f) with hIdef
  have hxI : X 0 ^ k ∈ I := (hmem _).mpr ⟨_, _, h1⟩
  have hyI : X 1 ^ k ∈ I := (hmem _).mpr ⟨_, _, h2⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set D := a 0 0 * a 1 1 - a 0 1 * a 1 0 with hD
  have hDI : ∀ u ∈ I, ∃ p q, D * u = X 0 ^ (m + 1) * p + X 1 ^ (m + 1) * q := by
    intro u hu
    obtain ⟨α, β, rfl⟩ := (hmem u).mp hu
    refine ⟨α * a 1 1 - β * a 1 0, β * a 0 0 - α * a 0 1, ?_⟩
    rw [← h1, ← h2, hD]; ring
  have hsoc : ∀ u, (∀ i, X i * u ∈ I) → ∃ (c : K) (p q : MvPowerSeries (Fin 2) K),
      D * u = X 0 ^ m * X 1 ^ m * C c + X 0 ^ (m + 1) * p + X 1 ^ (m + 1) * q := by
    intro u hu
    obtain ⟨p, q, e1⟩ := hDI _ (hu 0)
    obtain ⟨r, s, e2⟩ := hDI _ (hu 1)
    obtain ⟨σ, p', q', e⟩ := colon (u := D * u) hx X_dvd (by rw [← e1]; ring) (by rw [← e2]; ring)
    obtain ⟨c, v, w, hσ⟩ := split_const σ
    exact ⟨c, p' + X 1 ^ m * v, q' + X 0 ^ m * w, by rw [e, hσ]; ring⟩
  have hback : ∀ u p q, D * u = X 0 ^ (m + 1) * p + X 1 ^ (m + 1) * q → u ∈ I := fun u p q h =>
    (hmem u).mpr (inj hx X_dvd hf h1 h2 h)
  obtain ⟨e, he, hes⟩ : ∃ e, e ∉ I ∧ ∀ i, X i * e ∈ I := by
    classical
    have hex : ∃ N, ∀ i j, i + j = N → (X 0 ^ i * X 1 ^ j : MvPowerSeries (Fin 2) K) ∈ I := by
      refine ⟨2 * (m + 1), fun i j hij => ?_⟩
      rcases le_or_gt (m + 1) i with h | h
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_pow_mem _ hxI h)
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_pow_mem _ hyI (by omega))
    have hspec := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      have := hspec 0 0 (by rw [h0])
      rw [pow_zero, pow_zero, one_mul] at this
      exact hI ((Ideal.eq_top_iff_one _).mpr this)
    have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    push Not at hmin
    obtain ⟨i, j, hij, hnot⟩ := hmin
    refine ⟨_, hnot, fun l => ?_⟩
    fin_cases l
    · have := hspec (i + 1) j (by omega)
      rw [pow_succ] at this
      convert this using 1
      simp only [Fin.zero_eta]; ring
    · have := hspec i (j + 1) (by omega)
      rw [pow_succ] at this
      convert this using 1
      simp only [Fin.mk_one]; ring
  refine ⟨e, he, hes, fun u hu => ?_⟩
  obtain ⟨c, p, q, hc⟩ := hsoc e hes
  obtain ⟨c', p', q', hc'⟩ := hsoc u hu
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact he (hback e p q (by rw [hc, map_zero]; ring))
  refine ⟨c' / c, hback _ (p' - C (c' / c) * p) (q' - C (c' / c) * q) ?_⟩
  have hCc : (C c' : MvPowerSeries (Fin 2) K) = C (c' / c) * C c := by
    rw [← map_mul, div_mul_cancel₀ _ hc0]
  rw [mul_sub, hc', hCc]
  linear_combination (-C (c' / c)) * hc
