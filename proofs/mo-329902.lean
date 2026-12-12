import OMAStatements.S_mo_329902
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace OMA.H329902

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace PrimeSpectrum

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

lemma choose_f (U : Opens (PrimeSpectrum.Top R)) (x : PrimeSpectrum R) (hx : x ∈ U) :
    ∃ f : R, U ≤ basicOpen f ∧ ∀ b : R, b ≠ 0 → U ≤ basicOpen b → ∃ (m : ℕ) (c : R), b * c = f ^ m := by
  obtain ⟨_, ⟨_, ⟨g0, rfl⟩, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  have hg0 : g0 ≠ 0 := by
    rintro rfl; simp at hxg
  let C : Set R := {c | ∃ e, e * c = g0 ∧ U ≤ basicOpen e}
  have hC : g0 ∈ C := ⟨1, one_mul _, by simp only [basicOpen_one]; exact le_top⟩
  obtain ⟨c, ⟨e, hec, hUe⟩, hmin⟩ := (wellFounded_dvdNotUnit (α := R)).has_min C ⟨g0, hC⟩
  have hprime : ∀ q : R, Prime q → U ≤ basicOpen q → q ∣ e := by
    intro q hq hUq
    have hqg : q ∣ g0 := by
      have h1 : basicOpen g0 ≤ basicOpen q := le_trans hgU hUq
      rw [basicOpen_le_basicOpen_iff] at h1
      have hp : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
      rw [hp.radical, Ideal.mem_span_singleton] at h1
      exact h1
    rw [← hec] at hqg
    rcases hq.dvd_or_dvd hqg with h | ⟨c', rfl⟩
    · exact h
    · exfalso
      apply hmin c' ⟨e * q, by rw [← hec]; ring, by
        rw [basicOpen_mul]; exact le_inf hUe hUq⟩
      refine ⟨?_, q, hq.not_isUnit, by ring⟩
      rintro rfl
      apply hg0; rw [← hec]; ring
  refine ⟨e, hUe, fun b => ?_⟩
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ u hu =>
    intro _ _
    obtain ⟨v, rfl⟩ := hu
    exact ⟨0, ↑v⁻¹, by simp⟩
  | h₃ a p ha hp ih =>
    intro hpa hU
    rw [basicOpen_mul] at hU
    obtain ⟨m, c1, hc1⟩ := ih ha (le_trans hU inf_le_right)
    obtain ⟨d, hd⟩ := hprime p hp (le_trans hU inf_le_left)
    exact ⟨m + 1, c1 * d, by rw [pow_succ, ← hc1, hd]; ring⟩

lemma loc_eq_iff (p : PrimeSpectrum R) (a a' : R) (b b' : p.asIdeal.primeCompl) :
    LocalizedModule.mk a b = LocalizedModule.mk a' b' ↔ a * b' = a' * b := by
  rw [LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    simp only [Submonoid.smul_def, smul_eq_mul] at hu
    have hu0 : (u : R) ≠ 0 := by
      intro h0; apply u.2; rw [h0]; exact p.asIdeal.zero_mem
    have := mul_left_cancel₀ hu0 hu
    linear_combination this
  · intro h
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, one_mul]
    linear_combination h

lemma surj_aux [IsNoetherianRing R] (U : Opens (PrimeSpectrum.Top R)) :
    ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
  by_cases hU : ∃ x, x ∈ U
  swap
  · push Not at hU
    refine ⟨1, by simp only [basicOpen_one]; exact le_top, fun s => ⟨0, ?_⟩⟩
    apply Subtype.ext
    funext x
    exact absurd x.2 (hU x.1)
  obtain ⟨x0, hx0⟩ := hU
  obtain ⟨f, hUf, hf⟩ := choose_f U x0 hx0
  refine ⟨f, hUf, fun s => ?_⟩
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ U := by
    have : η ⤳ x0 := (PrimeSpectrum.le_iff_specializes η x0).mp bot_le
    exact this.mem_open U.2 hx0
  have hηg : ∀ g : R, g ≠ 0 → η ∈ basicOpen g := by
    intro g hg
    show g ∉ (⊥ : Ideal R)
    simpa using hg
  obtain ⟨a0, b0, hab0⟩ : ∃ (a0 : R) (b0 : η.asIdeal.primeCompl),
      s.1 ⟨η, hη⟩ = LocalizedModule.mk a0 b0 := by
    induction s.1 ⟨η, hη⟩ using LocalizedModule.induction_on with
    | h m t => exact ⟨m, t, rfl⟩
  have hb0 : (b0 : R) ≠ 0 := fun h => b0.2 (by rw [h]; exact Ideal.zero_mem _)
  have loc : ∀ x (hx : x ∈ U), ∃ (g f' : R) (hg : g ∉ x.asIdeal),
      s.1 ⟨x, hx⟩ = LocalizedModule.mk f' ⟨g, hg⟩ ∧ f' * b0 = a0 * g := by
    intro x hx
    obtain ⟨g, hxg, i, f', hc⟩ := StructureSheaf.exists_const (M := R) U s x hx
    have hg0 : g ≠ 0 := by rintro rfl; exact hxg x.asIdeal.zero_mem
    have e1 := congrArg (fun t => t.1 ⟨x, hxg⟩) hc
    have e2 := congrArg (fun t => t.1 ⟨η, hηg g hg0⟩) hc
    refine ⟨g, f', hxg, e1.symm, ?_⟩
    have e3 : LocalizedModule.mk f' (⟨g, hηg g hg0⟩ : η.asIdeal.primeCompl) =
        LocalizedModule.mk a0 b0 := e2.trans hab0
    rw [loc_eq_iff] at e3
    linear_combination e3
  obtain ⟨a, b, c', hrel, ha0, hb0'⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a0 (b0 : R) hb0
  have hc'0 : c' ≠ 0 := by rintro rfl; apply hb0; rw [← hb0']; ring
  have hb00 : b ≠ 0 := by rintro rfl; apply hb0; rw [← hb0']; ring
  have hUb : U ≤ basicOpen b := by
    intro x hx
    obtain ⟨g, f', hg, -, he⟩ := loc x hx
    rw [← ha0, ← hb0'] at he
    have he' : f' * b = a * g := mul_left_cancel₀ hc'0 (by linear_combination he)
    have hdvd : b ∣ a * g := ⟨f', by linear_combination -he'⟩
    have hbg : b ∣ g := hrel.symm.dvd_of_dvd_mul_left hdvd
    intro hbx
    exact hg (Ideal.mem_of_dvd _ hbg hbx)
  obtain ⟨m, c, hbc⟩ := hf b hb00 hUb
  have hfm : basicOpen f ≤ basicOpen (f ^ m) := by
    intro x hx h
    exact hx (x.isPrime.mem_of_pow_mem m h)
  refine ⟨StructureSheaf.const (M := R) (a * c) (f ^ m) (basicOpen f) hfm, ?_⟩
  apply Subtype.ext
  funext ⟨x, hx⟩
  obtain ⟨g, f', hg, hs, he⟩ := loc x hx
  show LocalizedModule.mk (a * c) _ = s.1 ⟨x, hx⟩
  rw [hs]
  refine (loc_eq_iff x (a * c) f' _ _).mpr ?_
  rw [← ha0, ← hb0'] at he
  have he' : f' * b = a * g := mul_left_cancel₀ hc'0 (by linear_combination he)
  show a * c * g = f' * f ^ m
  rw [← hbc]
  linear_combination (-c) * he'

lemma final329 : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] (U : Opens (PrimeSpectrum.Top R)),
    IsNoetherianRing ((Spec.structureSheaf R).1.obj (op U)) ∧
    ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
  intro R _ _ _ _ U
  obtain ⟨f, h, hs⟩ := surj_aux U
  refine ⟨?_, f, h, hs⟩
  have h1 : IsNoetherianRing ((structureSheafInType R R).obj.obj (op (basicOpen f))) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ inferInstance
  have : IsNoetherianRing ((Spec.structureSheaf R).1.obj (op (basicOpen f))) := h1
  exact isNoetherianRing_of_surjective _ _ ((Spec.structureSheaf R).1.map (homOfLE h).op).hom hs

end OMA.H329902

theorem OMA.solution : type_of% @OMA.S_mo_329902.main := OMA.H329902.final329
