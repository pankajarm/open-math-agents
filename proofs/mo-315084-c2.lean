import OMAStatements.S_mo_315084_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
open OMA.S_mo_315084_c2 Matrix

namespace TowerLayer
noncomputable section

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
variable (ρ : G →* SL p) (n : ℕ)
abbrev M (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]

private lemma nonzero : ((p : ℤ_[p]) ^ n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Fact.out : p.Prime)))

private lemma red_iff (z : ℤ_[p]) : (PadicInt.toZModPow (p := p) n) z = 0 ↔ ((p : ℤ_[p]) ^ n) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private lemma mem (x : G) :
    x ∈ level ρ n ↔ ∃ A : M p, (ρ x).val = 1 + ((p : ℤ_[p]) ^ n) • A := by
  change SpecialLinearGroup.map (PadicInt.toZModPow (p := p) n) (ρ x) = 1 ↔ _
  have aux : SpecialLinearGroup.map (PadicInt.toZModPow (p := p) n) (ρ x) = 1 ↔
      ∀ i j, ((p : ℤ_[p]) ^ n) ∣ (((ρ x).val - 1 : M p) i j) := by
    rw [SpecialLinearGroup.ext_iff]
    have h : (1 : Matrix (Fin 2) (Fin 2) (ZMod (p^n))) =
        ((PadicInt.toZModPow (p := p) n)).mapMatrix (1 : M p) := (map_one _).symm
    change (∀ i j, (PadicInt.toZModPow (p := p) n) ((ρ x).val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p^n))) i j) ↔ _
    rw [h]
    simp only [← red_iff, Matrix.sub_apply, map_sub, sub_eq_zero]
    rfl
  rw [aux]
  constructor
  · intro h
    choose f hf using h
    refine ⟨Matrix.of f, ?_⟩
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact Matrix.ext hf
  · rintro ⟨A, hA⟩ i j
    rw [hA, add_sub_cancel_left]
    exact ⟨A i j, rfl⟩

private def D (x : level ρ n) : M p := ((mem ρ n x.val).mp x.property).choose

private lemma reprD (x : level ρ n) :
    (ρ x.val).val = 1 + ((p : ℤ_[p]) ^ n) • D ρ n x :=
  ((mem ρ n x.val).mp x.property).choose_spec

private lemma identify (x : level ρ n) (A : M p)
    (h : (ρ x.val).val = 1 + ((p : ℤ_[p]) ^ n) • A) : D ρ n x = A := by
  have he := add_left_cancel ((reprD ρ n x).symm.trans h)
  ext i j
  apply mul_left_cancel₀ (nonzero (p := p) n)
  exact congrArg (fun T : M p => T i j) he

private lemma mulD (x y : level ρ n) :
    D ρ n (x*y) = D ρ n x + D ρ n y + ((p : ℤ_[p]) ^ n) • (D ρ n x * D ρ n y) := by
  apply identify
  change (ρ (x.val*y.val)).val = _
  rw [map_mul]
  change (ρ x.val).val * (ρ y.val).val = _
  rw [reprD, reprD, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_add]
  rw [add_assoc, ← add_assoc (_ • D ρ n y), add_comm (_ • D ρ n y) (_ • D ρ n x)]

private def coords (A : M p) : Triple (p^n) := ((PadicInt.toZModPow (p := p) n) (A 0 0), (PadicInt.toZModPow (p := p) n) (A 0 1), (PadicInt.toZModPow (p := p) n) (A 1 0))

private lemma zeroq : (PadicInt.toZModPow (p := p) n) ((p : ℤ_[p]) ^ n) = 0 := (red_iff n ((p : ℤ_[p]) ^ n)).mpr (dvd_refl _)

private def projection : level ρ n →* Multiplicative (Triple (p^n)) where
  toFun x := Multiplicative.ofAdd (coords n (D ρ n x))
  map_one' := by
    have h : D ρ n 1 = 0 := by
      apply identify
      change (ρ 1).val = _
      rw [map_one, smul_zero, add_zero]
      rfl
    change coords n (D ρ n 1) = 0
    rw [h]
    simp [coords]
  map_mul' x y := by
    change coords n (D ρ n (x*y)) = coords n (D ρ n x) + coords n (D ρ n y)
    rw [mulD]
    simp [coords, zeroq]

private lemma det (A : M p) :
    Matrix.det (1 + ((p : ℤ_[p]) ^ n) • A) =
      1 + ((p : ℤ_[p]) ^ n) * (A 0 0 + A 1 1 + ((p : ℤ_[p]) ^ n) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by
  simp [Matrix.det_fin_two]
  ring

private lemma traceD (x : level ρ n) :
    (PadicInt.toZModPow (p := p) n) (D ρ n x 0 0) + (PadicInt.toZModPow (p := p) n) (D ρ n x 1 1) = 0 := by
  have h := (ρ x.val).property
  rw [reprD, det, add_eq_left] at h
  have h' := congrArg (PadicInt.toZModPow (p := p) n) ((mul_eq_zero.mp h).resolve_left (nonzero n))
  simpa [zeroq] using h'

private lemma kernel (x : level ρ n) :
    projection ρ n x = 1 ↔ x.val ∈ level ρ (2*n) := by
  change coords n (D ρ n x) = 0 ↔ _
  rw [mem]
  constructor
  · intro h
    change (_,_,_) = ((0,0,0) : Triple (p^n)) at h
    simp only [Prod.mk.injEq] at h
    have ht := traceD ρ n x
    rw [h.1, zero_add] at ht
    have allD (i j : Fin 2) : ((p : ℤ_[p]) ^ n) ∣ D ρ n x i j := by
      rw [← red_iff]
      fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2
      · exact ht
    choose B hB using allD
    have he : D ρ n x = ((p : ℤ_[p]) ^ n) • Matrix.of B := Matrix.ext hB
    refine ⟨Matrix.of B, ?_⟩
    rw [reprD, he, smul_smul, two_mul, pow_add]
  · rintro ⟨A, h⟩
    rw [two_mul, pow_add, ← smul_smul] at h
    rw [identify ρ n x _ h]
    simp [coords, zeroq]

private lemma onto (hρ : Function.Surjective ρ) (hn : 0 < n) :
    Function.Surjective (projection ρ n) := by
  intro t
  have aux (x y z : ℤ_[p]) :
      ∃ v : level ρ n, projection ρ n v = Multiplicative.ofAdd ((PadicInt.toZModPow (p := p) n) x, (PadicInt.toZModPow (p := p) n) y, (PadicInt.toZModPow (p := p) n) z) := by
    have hu : IsUnit (1 + ((p : ℤ_[p]) ^ n)*x) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      simp [zero_pow hn.ne']
    obtain ⟨u, hu⟩ := hu
    let w : ℤ_[p] := ↑u⁻¹ * (((p : ℤ_[p]) ^ n)*y*z-x)
    have hw : (1+((p : ℤ_[p]) ^ n)*x)*w = ((p : ℤ_[p]) ^ n)*y*z-x := by
      unfold w
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    let A : M p := !![x,y;z,w]
    have hA : Matrix.det (1 + ((p : ℤ_[p]) ^ n) • A) = 1 := by
      rw [det]
      change 1 + ((p : ℤ_[p]) ^ n) * (x+w+((p : ℤ_[p]) ^ n)*(x*w-y*z)) = 1
      linear_combination ((p : ℤ_[p]) ^ n) * hw
    obtain ⟨g, hg⟩ := hρ ⟨_, hA⟩
    have hm : (ρ g).val = 1 + ((p : ℤ_[p]) ^ n) • A := by rw [hg]
    let v : level ρ n := ⟨g, (mem ρ n g).mpr ⟨A, hm⟩⟩
    refine ⟨v, ?_⟩
    change coords n (D ρ n v) = ((PadicInt.toZModPow (p := p) n) x, (PadicInt.toZModPow (p := p) n) y, (PadicInt.toZModPow (p := p) n) z)
    rw [identify ρ n v A hm]
    rfl
  have H : ∀ T : Triple (p^n), ∃ v : level ρ n,
      projection ρ n v = Multiplicative.ofAdd T := by
    rintro ⟨i,j,k⟩
    simpa only [map_natCast, ZMod.natCast_zmod_val] using aux i.val j.val k.val
  exact H t.toAdd

end
end TowerLayer

open TowerLayer

theorem OMA.solution : type_of% @OMA.S_mo_315084_c2.main := by
  intro G _ p _ ρ hρ I hI n hn
  refine ⟨Abelianization.lift (projection ρ n), ?_, ?_, kernel ρ n⟩
  · intro y
    obtain ⟨x, hx⟩ := onto ρ n hρ hn y
    exact ⟨Abelianization.of x, hx⟩
  · intro x hx
    apply (kernel ρ n x).mpr
    change (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (2*n))) (ρ x.val) = 1
    rw [MonoidHom.mem_ker.mp (hI hx), map_one]
