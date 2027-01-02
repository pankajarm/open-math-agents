import OMAStatements.S_mo_495165_c2
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_495165_c2

namespace HeckeTorsion

variable {p : ℕ} [Fact p.Prime]

private lemma annihilator (x : R p) : (p : R p) * x = 0 ↔ red p x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : R p) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff, pow_two]
  exact Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos

private lemma nilProduct {x y : R p} (hx : red p x = 0) (hy : red p y = 0) :
    x * y = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : R p) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨m, rfl⟩ := hx
  rw [Nat.cast_mul, mul_comm (p : R p), mul_assoc, (annihilator y).mpr hy, mul_zero]

private lemma nz (p : ℕ) [Fact p.Prime] : -(p : R p) ≠ 0 := by
  intro h
  have e := (annihilator (1 : R p)).mp (by rw [mul_one]; exact neg_eq_zero.mp h)
  exact one_ne_zero ((map_one (red p)).symm.trans e)

private lemma liftUnit {x : R p} (hx : red p x ≠ 0) : IsUnit x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : R p) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by decide : 0 < 2)).mpr hx

private lemma fermatZero {x : R p} (h : red p x ≠ 0) : red p (fermat p x) = 0 := by
  rw [fermat, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one h, sub_self]

private lemma fermatMul {x y : R p} (hx : red p x ≠ 0) (hy : red p y ≠ 0) :
    fermat p (x*y) = fermat p x + fermat p y := by
  have hz := nilProduct (fermatZero hx) (fermatZero hy)
  unfold fermat at *
  rw [mul_pow]
  linear_combination hz

private lemma fermatPrincipal (p : ℕ) [Fact p.Prime] :
    fermat p (1 + (p : R p)) = -(p : R p) := by
  have sq : (p : R p)^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have bin (n : ℕ) : (1 + (p : R p))^n = 1 + (n : R p) * p := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    | succ n hn =>
      rw [pow_succ, hn, Nat.cast_succ]
      linear_combination (n : R p) * sq
  rw [fermat, bin, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  linear_combination sq

-- A simple residual root 1 of T² − pT − (1+p) can only lift to 1+p.
private lemma liftRoot (odd : p ≠ 2) {x y : R p} (hs : x+y = p)
    (hd : x*y = -(1 + (p : R p))) (hr : red p x = 1) :
    fermat p x = -(p : R p) ∧ fermat p y = 0 := by
  have hu : IsUnit (x + 1) := by
    apply liftUnit
    rw [map_add, hr, map_one, one_add_one_eq_two]
    intro h
    have h2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp : p.Prime := Fact.out
    exact odd (le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le)
  have hx : x = 1 + p := by
    apply hu.mul_right_inj.mp
    linear_combination x * hs - hd
  have hy : y = -1 := by linear_combination hs - hx
  rw [hx, hy]
  exact ⟨fermatPrincipal p, by
    rw [fermat, ((Fact.out : p.Prime).even_sub_one odd).neg_one_pow, sub_self]⟩

variable {G : Type} [Group G] (ρ : G →* GLtwo p)
    (split : ∀ γ i j, i ≠ j → red p ((ρ γ).val i j) = 0)

include split in
private lemma diagonal (i : Fin 2) (γ δ : G) :
    (ρ (γ * δ)).val i i = (ρ γ).val i i * (ρ δ).val i i := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · exact (congrArg (_ + ·) (nilProduct (split γ 0 1 (by decide)) (split δ 1 0 (by decide)))).trans
      (add_zero _)
  · exact (congrArg (· + _) (nilProduct (split γ 1 0 (by decide)) (split δ 0 1 (by decide)))).trans
      (zero_add _)

include split in
private lemma regular (i : Fin 2) (γ : G) : red p ((ρ γ).val i i) ≠ 0 := by
  have h := congrArg (red p) (diagonal ρ split i γ γ⁻¹)
  rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_eq, map_one, map_mul] at h
  intro hz
  rw [hz, zero_mul] at h
  exact one_ne_zero h

include split in
private lemma det (γ : G) : (ρ γ).val.det = (ρ γ).val 0 0 * (ρ γ).val 1 1 := by
  rw [Matrix.det_fin_two, nilProduct (split γ 0 1 (by decide)) (split γ 1 0 (by decide)), sub_zero]

omit [Fact p.Prime] in
private lemma firstOrder {X : Type} [Group X] (t : X) (ht : torsion p t) (hne : t ≠ 1) :
    ∃ x : X, x ≠ 1 ∧ x ^ p = 1 := by
  obtain ⟨j, hj⟩ := ht
  induction j with
  | zero => rw [pow_zero, pow_one] at hj; exact (hne hj).elim
  | succ j ih =>
    by_cases h : t ^ (p^j) = 1
    · exact ih h
    rw [pow_succ, pow_mul] at hj
    exact ⟨_, h, hj⟩

private lemma detect {X : Type} [CommGroup X] (χ : Fin 2 → X →* Multiplicative (R p))
    (hk : ∀ i x, (p : R p) * (χ i x).toAdd = 0)
    (x y : X)
    (hx : (χ 0 x).toAdd = -(p : R p))
    (hy : (χ 0 y).toAdd = 0) (hy' : (χ 1 y).toAdd = -(p : R p))
    (hb : rankBound p X) :
    (∃ t : X, torsion p t ∧ ∃ i, χ i t ≠ 1) ∧ (∃ z : X, z ≠ 1 ∧ z^p = 1) := by
  have hit : ∃ t : X, torsion p t ∧ ∃ i, χ i t ≠ 1 := by
    by_contra miss
    obtain ⟨u, hu⟩ := hb
    have coords (z : X) : ∃ a : ℕ, ∀ i, (χ i z).toAdd = (a : R p) * (χ i u).toAdd := by
      obtain ⟨a, v, t, ht, rfl⟩ := hu z
      refine ⟨a, fun i => ?_⟩
      have hz : χ i t = 1 := by
        by_contra h
        exact miss ⟨t, ht, i, h⟩
      rw [map_mul, hz, mul_one, map_mul, map_pow, map_pow]
      change a • (χ i u).toAdd + p • (χ i v).toAdd = _
      rw [nsmul_eq_mul, nsmul_eq_mul, hk, add_zero]
    obtain ⟨a, ha⟩ := coords x
    obtain ⟨b, hb'⟩ := coords y
    have e : (p : R p) * (b : R p) = 0 := by
      have h : (b : R p) * (-(p : R p)) = 0 := by
        rw [← hx, ha, mul_left_comm, ← hb' 0, hy, mul_zero]
      rw [mul_neg, mul_comm] at h
      exact neg_eq_zero.mp h
    apply nz p
    rw [← hy', hb', nilProduct ((annihilator _).mp e) ((annihilator _).mp (hk 1 u))]
  refine ⟨hit, ?_⟩
  obtain ⟨t, ht, i, hi⟩ := hit
  exact firstOrder t ht (fun he => hi (he ▸ map_one (χ i)))

end HeckeTorsion

open HeckeTorsion

theorem OMA.solution : type_of% @OMA.S_mo_495165_c2.main := by
  intro F E _ _ _ _ _ _ p _ odd L ρ hcont hunr hsplit a d eigen Q Q' σ τ hs ht hq hq' hd hd' rs rt
  have hσ := eigen Q σ hs
  have hτ := eigen Q' τ ht
  rw [Matrix.trace_fin_two, det ρ hsplit σ, hq, hd] at hσ
  rw [Matrix.trace_fin_two, det ρ hsplit τ, hq', hd'] at hτ
  obtain ⟨s₀, s₁⟩ := liftRoot odd hσ.1 hσ.2 rs
  obtain ⟨t₁, t₀⟩ := liftRoot odd ((add_comm _ _).trans hτ.1) ((mul_comm _ _).trans hτ.2) rt
  let φ (i : Fin 2) : Gal F E →* Multiplicative (R p) :=
    { toFun := fun γ => Multiplicative.ofAdd (fermat p ((ρ γ).val i i))
      map_one' := by
        apply Multiplicative.toAdd.injective
        change fermat p ((ρ 1).val i i) = 0
        rw [map_one, Units.val_one, Matrix.one_apply_eq, fermat, one_pow, sub_self]
      map_mul' := by
        intro γ δ
        apply Multiplicative.toAdd.injective
        change fermat p ((ρ (γ*δ)).val i i) = fermat p ((ρ γ).val i i) + fermat p ((ρ δ).val i i)
        rw [diagonal ρ hsplit i γ δ]
        exact fermatMul (regular ρ hsplit i γ) (regular ρ hsplit i δ) }
  have same (i : Fin 2) {γ δ} (e : ρ γ = ρ δ) : φ i γ = φ i δ :=
    congrArg (fun M : GLtwo p => Multiplicative.ofAdd (fermat p (M.val i i))) e
  let test (i : Fin 2) : Test E p L :=
    { n := 2
      χ := φ i
      openKer := by
        apply isOpen_iff_forall_mem_open.mpr
        intro γ h
        exact ⟨{δ | ρ δ = ρ γ}, fun _ he => (same i he).trans h, hcont _, rfl⟩
      unramified := fun P hP γ hγ =>
        (same i ((hunr P hP γ hγ).trans (map_one ρ).symm)).trans (map_one (φ i)) }
  let χ (i : Fin 2) : XS E p L →* Multiplicative (R p) :=
    { toFun := fun x => x.val (test i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk (i : Fin 2) (x : XS E p L) : (p : R p) * (χ i x).toAdd = 0 := by
    obtain ⟨γ, rfl⟩ := (evaluate E p L).rangeRestrict_surjective x
    exact (annihilator _).mpr (fermatZero (regular ρ hsplit i γ))
  exact ⟨χ, fun _ _ => rfl, hk, s₀, s₁, t₀, t₁,
    detect χ hk ((evaluate E p L).rangeRestrict σ) ((evaluate E p L).rangeRestrict τ) s₀ t₀ t₁⟩
