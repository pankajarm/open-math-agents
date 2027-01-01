import OMAStatements.S_arxiv_2402_16974_c2
import Mathlib

namespace SplitFRegVal
open OMA.S_arxiv_2402_16974_c2

lemma bound {p : ℕ} (hp : p.Prime) {R : Type} [CommRing R]
    (h : SplitFRegular p R) (c : R) (hc : c ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : R, ¬ IsUnit r → ¬ r ^ N ∣ c := by
  obtain ⟨e, -, φ, hφ, h1⟩ := h c hc
  refine ⟨p ^ e, pow_pos hp.pos _, fun r hr ⟨s, hs⟩ => hr ?_⟩
  rw [hs, hφ] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- If the maximal ideal is not principal, every nonunit is divisible by high powers of a nonunit. -/
lemma deep {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (hm : ∀ π : V, ¬ IsUnit π → ∃ d : V, ¬ IsUnit d ∧ ¬ π ∣ d) (n : ℕ) :
    ∀ c : V, ¬ IsUnit c → ∃ d : V, ¬ IsUnit d ∧ d ^ (2 ^ n) ∣ c := by
  induction n with
  | zero => exact fun c hc => ⟨c, hc, by simp⟩
  | succ n ih =>
    intro c hc
    obtain ⟨d, hd, hcd⟩ := hm c hc
    obtain ⟨x, hx⟩ := (ValuationRing.dvd_total c d).resolve_left hcd
    have hxu : ¬ IsUnit x := by
      rintro ⟨u, rfl⟩
      exact hcd ⟨(↑u⁻¹ : V), by rw [hx, mul_assoc, Units.mul_inv, mul_one]⟩
    have : ∃ y : V, ¬ IsUnit y ∧ y ^ 2 ∣ c := by
      rcases ValuationRing.dvd_total d x with h | h
      · exact ⟨d, hd, by rw [hx, sq]; exact mul_dvd_mul_left d h⟩
      · exact ⟨x, hxu, by rw [hx, sq]; exact mul_dvd_mul_right h x⟩
    obtain ⟨y, hy, hyc⟩ := this
    obtain ⟨z, hz, hzy⟩ := ih y hy
    refine ⟨z, hz, dvd_trans ?_ hyc⟩
    rw [pow_succ, pow_mul]
    exact pow_dvd_pow_of_dvd hzy 2

lemma dvr {p : ℕ} (hp : p.Prime) {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (h : SplitFRegular p V) (hf : ¬ IsField V) : IsDiscreteValuationRing V := by
  obtain ⟨c, hc0, hcu⟩ : ∃ c : V, c ≠ 0 ∧ ¬ IsUnit c := by
    by_contra hcon
    push Not at hcon
    exact hf ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => (hcon a ha).exists_right_inv⟩
  obtain ⟨π, hπ, hdiv⟩ : ∃ π : V, ¬ IsUnit π ∧ ∀ d : V, ¬ IsUnit d → π ∣ d := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, -, hN⟩ := bound hp h c hc0
    obtain ⟨d, hd, hdc⟩ := deep hcon N c hcu
    exact hN d hd (dvd_trans (pow_dvd_pow d (Nat.lt_two_pow_self).le) hdc)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hc0 (zero_dvd_iff.1 (hdiv c hcu))
  have hirr : Irreducible π := by
    refine ⟨hπ, fun a b hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hdiv a hcon.1
    refine hcon.2 (IsUnit.of_mul_eq_one x ?_)
    have : π * (b * x) = π * 1 := by
      calc π * (b * x) = (π * x) * b := by ring
        _ = π * 1 := by rw [← hx, ← hab, mul_one]
    exact mul_left_cancel₀ hπ0 this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨π, hirr, fun {x} hx => ?_⟩
  obtain ⟨N, -, hN⟩ := bound hp h x hx
  obtain ⟨n, ⟨y, hy⟩, hn'⟩ : ∃ n, π ^ n ∣ x ∧ ¬ π ^ (n + 1) ∣ x := by
    by_contra hcon
    push Not at hcon
    have : ∀ n, π ^ n ∣ x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => exact hcon n ih
    exact hN π hπ (this N)
  have hyu : IsUnit y := by
    by_contra hy'
    obtain ⟨z, rfl⟩ := hdiv y hy'
    exact hn' ⟨z, by rw [hy]; ring⟩
  exact ⟨n, hyu.unit, by rw [hy]; rfl⟩

end SplitFRegVal

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_16974_c2.main := by
  refine ⟨?_, ?_⟩
  · intro p hp V _ _ _ _ h
    by_cases hf : IsField V
    · letI := hf.toField
      exact ⟨inferInstance, Or.inl hf⟩
    · haveI := SplitFRegVal.dvr hp.out h hf
      exact ⟨inferInstance, Or.inr this⟩
  · intro p hp R _ _ _ h c hc
    exact SplitFRegVal.bound hp.out h c hc
