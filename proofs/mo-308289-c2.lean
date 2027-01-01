import OMAStatements.S_mo_308289_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_308289_c2

theorem OMA.solution : type_of% @OMA.S_mo_308289_c2.main := by
  intro A B
  have trace (d : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
      ap A B d p = legendreSym p d * ap A B 1 p := by
    have odd : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    let q := quadraticChar (ZMod p)
    let f := fun x : ZMod p => x ^ 3 + A*x + B
    have count (r : ℤ) :
        ap A B r p = -(q (r : ZMod p) * ∑ x, q (f x)) := by
      unfold ap
      simp_rw [quadraticChar_card_sqrts odd, map_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
      dsimp [q,f]
      ring
    rw [count,count,Int.cast_one,map_one,one_mul,mul_neg]
    rfl
  refine ⟨trace, ?_⟩
  intro I a twist
  have move (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) :
      matched a A B c → matched a A B d := by
    rintro ⟨π,N,hπ⟩
    obtain ⟨π',M,hπ'⟩ := twist π (d*c) (mul_ne_zero hd hc)
    refine ⟨π',N + M + c.natAbs + 2, ?_⟩
    intro p _ h
    have hp : p ≠ 2 := by omega
    have hpc : (c : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) (by omega)
    rw [hπ' p (by omega),hπ p (by omega), trace c p hp, trace d p hp,
      legendreSym.mul, ← Int.cast_mul]
    apply congrArg (Int.cast : ℤ → ℂ)
    rw [mul_assoc,← mul_assoc (legendreSym p c),← sq,legendreSym.sq_one _ hpc,one_mul]
  exact fun c d hc hd => ⟨move c d hc hd, move d c hd hc⟩
