import OMAStatements.S_mo_467697_c2
import Mathlib

namespace P_mo_467697

open MvPowerSeries


theorem A (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] (x y : R) (hx : Prime x) (hy : ¬ x ∣ y)
    (h1 : (1:R) ∉ Ideal.span {x, y}) :
    (Ideal.span {x ^ 2, x * y}).height = 1 ∧ ¬ ∃ f, Ideal.span {x ^ 2, x * y} = Ideal.span {f} := by
  have hx0 := hx.ne_zero
  constructor
  · apply le_antisymm
    · have hp : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx0).2 hx
      have hle : Ideal.span {x ^ 2, x * y} ≤ Ideal.span {x} := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · exact Ideal.mem_span_singleton.2 (dvd_pow_self x two_ne_zero)
        · exact Ideal.mem_span_singleton.2 (dvd_mul_right x y)
      refine (Ideal.height_mono hle).trans ?_
      exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) (Ideal.span {x}) (by
        rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
    · rw [Order.one_le_iff_pos, pos_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      have : x ^ 2 ∈ Ideal.span {x ^ 2, x * y} := Ideal.subset_span (by simp)
      rw [h, Ideal.mem_bot] at this
      exact pow_ne_zero 2 hx0 this
  · rintro ⟨f, hf⟩
    have m1 : f ∣ x ^ 2 := Ideal.mem_span_singleton.1 (hf ▸ Ideal.subset_span (by simp))
    have m2 : f ∣ x * y := Ideal.mem_span_singleton.1 (hf ▸ Ideal.subset_span (by simp))
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hf ▸ Ideal.mem_span_singleton_self f : f ∈ Ideal.span {x ^ 2, x * y})
    have hg : f = x * (a * x + b * y) := by rw [← hab]; ring
    set g := a * x + b * y with hgd
    have g1 : g ∣ x := by
      rw [hg, pow_two] at m1; exact (mul_dvd_mul_iff_left hx0).1 m1
    have g2 : g ∣ y := by
      rw [hg] at m2; exact (mul_dvd_mul_iff_left hx0).1 m2
    have gu : IsUnit g := by
      obtain ⟨h, hh⟩ := g1
      rcases hx.irreducible.isUnit_or_isUnit hh with h' | h'
      · exact h'
      · exact absurd ((h'.dvd_mul_right.1 (by rw [← hh] : x ∣ g * h)).trans g2) hy
    apply h1
    obtain ⟨u, hu⟩ := gu.exists_left_inv
    rw [← hu]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_pair.2 ⟨a, b, rfl⟩)


theorem X_prime {σ : Type} {R : Type} [CommRing R] [IsDomain R] (s : σ) : Prime (X s : MvPowerSeries σ R) := by
  classical
  have hX : (X s : MvPowerSeries σ R) ≠ 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single s 1)) h
    simp [coeff_X] at this
  refine ⟨hX, ?_, ?_⟩
  · intro h
    have := h.map (constantCoeff (σ := σ) (R := R))
    simp at this
  · intro f g h
    let t : MvPowerSeries σ R → MvPowerSeries σ R := fun f m => if m s = 0 then coeff m f else 0
    have ct : ∀ f m, coeff m (t f) = if m s = 0 then coeff m f else 0 := fun f m => rfl
    have d1 : ∀ f, X s ∣ f - t f := by
      intro f; rw [X_dvd_iff]; intro m hm; rw [map_sub, ct, if_pos hm, sub_self]
    have h0 : t f * t g = 0 := by
      have hd : X s ∣ t f * t g := by
        have e : t f * t g = f * g - (f - t f) * g - t f * (g - t g) := by ring
        rw [e]
        exact dvd_sub (dvd_sub h ((d1 f).mul_right _)) ((d1 g).mul_left _)
      ext m
      by_cases hm : m s = 0
      · exact (X_dvd_iff.1 hd m hm)
      · rw [coeff_mul, map_zero]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have : p.1 s + p.2 s ≠ 0 := by rw [← Finsupp.add_apply, hp]; exact hm
        rw [ct, ct]
        by_cases h1 : p.1 s = 0
        · rw [if_neg (show ¬ p.2 s = 0 by omega), mul_zero]
        · rw [if_neg h1, zero_mul]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; have := d1 f; rwa [h1, sub_zero] at this
    · right; have := d1 g; rwa [h1, sub_zero] at this

theorem T : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
    (∀ (I : Ideal (MvPowerSeries (Fin n) ℤ_[p])) (r : ℕ), I ≠ ⊤ → I.height = r →
      (∃ f : Fin r → MvPowerSeries (Fin n) ℤ_[p], I = Ideal.span (Set.range f)) → I.spanFinrank = r) ∧
    (2 ≤ n → ∃ I : Ideal (MvPowerSeries (Fin n) ℤ_[p]),
      I ≤ Ideal.span (Set.range MvPowerSeries.X) ^ 2 ∧ I.spanFinrank = 2 ∧ I.height = 1 ∧
      ¬ ∃ (r : ℕ) (f : Fin r → MvPowerSeries (Fin n) ℤ_[p]), I = Ideal.span (Set.range f) ∧ I.height = r) := by
  intro p _ n
  have up : ∀ (I : Ideal (MvPowerSeries (Fin n) ℤ_[p])) (r : ℕ) (f : Fin r → MvPowerSeries (Fin n) ℤ_[p]),
      I = Ideal.span (Set.range f) → I.spanFinrank ≤ r := by
    rintro I r f rfl
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := MvPowerSeries (Fin n) ℤ_[p]) (Set.finite_range f)
    refine this.trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le).trans ?_
    simp [Set.ncard_univ]
  have A1 : ∀ (I : Ideal (MvPowerSeries (Fin n) ℤ_[p])) (r : ℕ), I ≠ ⊤ → I.height = r →
      (∃ f : Fin r → MvPowerSeries (Fin n) ℤ_[p], I = Ideal.span (Set.range f)) → I.spanFinrank = r := by
    rintro I r hI hr ⟨f, hf⟩
    refine le_antisymm (up I r f hf) ?_
    have := Ideal.height_le_spanFinrank I hI
    rw [hr] at this
    exact_mod_cast this
  refine ⟨A1, fun hn => ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hnd : ¬ (X i : MvPowerSeries (Fin n) ℤ_[p]) ∣ X j := by
    rw [X_dvd_iff]; intro h
    have := h (Finsupp.single j 1) (by simp [hij.symm])
    simp [coeff_X] at this
  have h1 : (1 : MvPowerSeries (Fin n) ℤ_[p]) ∉ Ideal.span {X i, X j} := by
    intro h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
    have := congrArg (constantCoeff (σ := Fin n) (R := ℤ_[p])) hab
    simp at this
  have : IsDomain (MvPowerSeries (Fin n) ℤ_[p]) := NoZeroDivisors.to_isDomain _
  obtain ⟨hh, hnp⟩ := A _ (X i) (X j) (X_prime i) hnd h1
  have mm : ∀ k : Fin n, (X k : MvPowerSeries (Fin n) ℤ_[p]) ∈ Ideal.span (Set.range MvPowerSeries.X) :=
    fun k => Ideal.subset_span ⟨k, rfl⟩
  have hfr : (Ideal.span {X i ^ 2, X i * X j} : Ideal (MvPowerSeries (Fin n) ℤ_[p])).spanFinrank = 2 := by
    apply le_antisymm
    · exact up _ 2 ![X i ^ 2, X i * X j] (by simp [Matrix.range_cons, Set.pair_comm])
    · by_contra hlt
      have hfg : (Ideal.span {X i ^ 2, X i * X j} : Ideal (MvPowerSeries (Fin n) ℤ_[p])).FG := IsNoetherian.noetherian _
      obtain ⟨g, hg, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
      rcases Nat.lt_or_ge g.card 1 with h0 | h0
      · obtain rfl : g = ∅ := by simpa using h0
        exact hnp ⟨0, by rw [← hs]; simp⟩
      · obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 (show g.card = 1 by omega)
        exact hnp ⟨f, by rw [← hs]; simp⟩
  have hne : (Ideal.span {X i ^ 2, X i * X j} : Ideal (MvPowerSeries (Fin n) ℤ_[p])) ≠ ⊤ := by
    intro h; rw [h] at hh; simp at hh
  refine ⟨Ideal.span {X i ^ 2, X i * X j}, ?_, hfr, hh, ?_⟩
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.pow_mem_pow (mm i) 2
    · rw [pow_two]; exact Ideal.mul_mem_mul (mm i) (mm j)
  · rintro ⟨r, f, hf, hr⟩
    have h2 := A1 _ r hne hr ⟨f, hf⟩
    rw [hfr] at h2
    rw [hh, ← h2] at hr
    norm_num at hr

end P_mo_467697

theorem OMA.solution : type_of% @OMA.S_mo_467697_c2.main := P_mo_467697.T
