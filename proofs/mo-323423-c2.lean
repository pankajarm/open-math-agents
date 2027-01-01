import OMAStatements.S_mo_323423_c2
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_323423_c2

private lemma powDiff {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (x y : R) : (p : R) ∣ x ^ p - y ^ p ↔ (p : R) ∣ (x - y) ^ p := by
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq hp (x - y) y
  rw [sub_add_cancel] at h
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t - (x - y) * y * r, ?_⟩
    linear_combination ht - h
  · rintro ⟨t, ht⟩
    refine ⟨t + (x - y) * y * r, ?_⟩
    linear_combination ht + h

private lemma adjust {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    {π x y : R} (hπ : (p : R) ∣ π ^ p) (hy : (p : R) ∣ y ^ p - x) (b : R) :
    (p : R) ∣ (y - π * b) ^ p - x := by
  have hs : (p : R) ∣ (y - π * b) ^ p - y ^ p := by
    rw [powDiff hp, sub_right_comm, sub_self, zero_sub,
      ← mul_neg, mul_pow]
    exact dvd_mul_of_dvd_left hπ _
  simpa only [sub_add_sub_cancel] using dvd_add hs hy

theorem OMA.solution : type_of% @OMA.S_mo_323423_c2.main := by
  intro A B C D _ _ _ _ i j u v p π hp comm inj glue onto cancel hπ root hB hC x
  obtain ⟨b, hb⟩ := hB (i x)
  obtain ⟨c, hc⟩ := hC (j x)
  have hu := map_dvd u hb
  have hv := map_dvd v hc
  rw [map_natCast, map_sub, map_pow, comm] at hu
  rw [map_natCast, map_sub, map_pow] at hv
  have hd : (p : D) ∣ u b ^ p - v c ^ p := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hv
  obtain ⟨d, hd⟩ := root _ ((powDiff hp _ _).mp hd)
  obtain ⟨s, t, hst⟩ := onto d
  have he : u (b - i π * s) = v (c - j π * t) := by
    rw [map_sub, map_sub, map_mul, map_mul, ← comm]
    rw [← hst] at hd
    linear_combination hd
  obtain ⟨a, ha, ha'⟩ := glue _ _ he
  refine ⟨a, ?_⟩
  have hb' : (p : B) ∣ i (a ^ p - x) := by
    rw [map_sub, map_pow, ha]
    apply adjust hp _ hb
    simpa only [map_natCast, map_pow] using map_dvd i hπ
  have hc' : (p : C) ∣ j (a ^ p - x) := by
    rw [map_sub, map_pow, ha']
    apply adjust hp _ hc
    simpa only [map_natCast, map_pow] using map_dvd j hπ
  obtain ⟨y, hy⟩ := hb'
  obtain ⟨z, hz⟩ := hc'
  have he' : u y = v z := by
    apply cancel
    change (p : D) * u y = (p : D) * v z
    simpa only [hy, hz, map_mul, map_natCast] using comm (a ^ p - x)
  obtain ⟨w, hw, hw'⟩ := glue _ _ he'
  refine ⟨w, inj _ _ ?_ ?_⟩
  · rw [map_mul, map_natCast, hw, hy]
  · rw [map_mul, map_natCast, hw', hz]
