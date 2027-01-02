import OMAStatements.S_mo_138423_c2
import Mathlib.Tactic.Linarith

open MvPolynomial OMA.S_mo_138423_c2
namespace RuledTest

private lemma criterion (K : Type) [Field K] (p a b : ℤ) (hp : 2 ≤ p) :
    chartTest K p a b ↔ 0 < a ∧ a < (p-1)*b := by
  constructor
  · intro h
    have gen := (h false).2
    let origin := aeval (R := K) (fun _ : Bool => (0 : K))
    let fibre := aeval (R := K) (fun t : Bool => if t then (1 : K) else 0)
    let base := aeval (R := K) (fun t : Bool => if t then (0 : K) else 1)
    constructor
    · by_contra! h0
      have e : origin = fibre := by
        apply AlgHom.ext_of_adjoin_eq_top gen
        rintro f ⟨i,u,j,hi,_,rfl⟩
        have z : i = 0 := by omega
        simp [origin, fibre, z]
      have := AlgHom.congr_fun e (X true)
      simp [origin, fibre] at this
    · by_contra! h0
      have e : origin = base := by
        apply AlgHom.ext_of_adjoin_eq_top gen
        rintro f ⟨i,u,j,hi,hj,rfl⟩
        by_cases z : i = 0
        · subst i
          simp only [Nat.cast_zero, mul_zero] at hi hj
          have zj : j = 0 := by omega
          simp [origin, base, zj]
        · simp [origin, base, zero_pow z]
      have := AlgHom.congr_fun e (X false)
      simp [origin, base] at this
  · rintro ⟨ha,hb⟩ rev
    have ok (i u j : ℕ) (e : (i : ℤ) + u = a) (hj : j ≤ 1) :
        X false ^ j * X true ^ (if rev then u else i) ∈ sections K p a b rev := by
      refine ⟨i,u,j,e,?_,rfl⟩
      have hpi := mul_nonneg (show 0 ≤ p by omega) (Int.natCast_nonneg i)
      omega
    have rows (j : ℕ) (hj : j ≤ 1) : (X false ^ j) ∈ sections K p a b rev := by
      cases rev
      · simpa using ok 0 a.toNat j (by omega) hj
      · simpa using ok a.toNat 0 j (by omega) hj
    have col : X true ∈ sections K p a b rev := by
      cases rev
      · simpa using ok 1 (a-1).toNat 0 (by omega) (by decide)
      · simpa using ok (a-1).toNat 1 0 (by omega) (by decide)
    refine ⟨by simpa using rows 0 (by decide), ?_⟩
    apply top_unique
    rw [← adjoin_range_X]
    apply Algebra.adjoin_mono
    rintro _ ⟨t,rfl⟩
    cases t
    · simpa using rows 1 le_rfl
    · exact col

end RuledTest

theorem OMA.solution : type_of% @OMA.S_mo_138423_c2.main := by
  intro K inst p hp
  have allk (a b k : ℤ) (hk : 0 < k) :
      chartTest K p (k*a) (k*b) ↔ 0 < a ∧ a < (p-1)*b := by
    rw [RuledTest.criterion K p _ _ hp, mul_left_comm (p-1) k b, mul_lt_mul_iff_right₀ hk]
    have t : k*0 < k*a ↔ 0 < a := mul_lt_mul_iff_right₀ hk
    exact and_congr (by simpa using t) Iff.rfl
  refine ⟨allk, ?_, ?_⟩
  · intro a ha
    refine ⟨a+1, fun b hb => (RuledTest.criterion K p _ _ hp).mpr ⟨ha,?_⟩⟩
    nlinarith
  · rintro ⟨B,h⟩
    specialize h (max 1 ((p-1)*B)) B (by omega) le_rfl
    obtain ⟨k,hk,he⟩ := h
    have := ((allk _ _ k hk).mp he).2
    omega
