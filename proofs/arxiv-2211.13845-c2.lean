import OMAStatements.S_arxiv_2211_13845_c2

open OMA.S_arxiv_2211_13845_c2

namespace FermatMixed

variable {K : Type} [Field K]

set_option maxHeartbeats 800000 in
private theorem test (p : Tuple4 K) (h : M K) :
    exterior p dirW (dirX h) = 4 * tr (mul h (bracketM p.y p.z)) := by
  simp [exterior, derivative, dirW, dirX, term, prodJ, diffJ, constJ,
    tr, bracketM, zeroM, oneM, diag, mul, subM, plus]
  ring

private theorem detect [CharZero K] (c : M K)
    (z : ∀ h, 4 * tr (mul h c) = 0) : c = zeroM := by
  have nz : (4 : K) ≠ 0 := by norm_num
  have e (h) := (mul_eq_zero.mp (z h)).resolve_left nz
  cases c with
  | mk a b c d =>
    have ha : a = 0 := by simpa [tr, mul] using e ⟨1,0,0,0⟩
    have hb : b = 0 := by simpa [tr, mul] using e ⟨0,0,1,0⟩
    have hc : c = 0 := by simpa [tr, mul] using e ⟨0,1,0,0⟩
    have hd : d = 0 := by simpa [tr, mul] using e ⟨0,0,0,1⟩
    rw [ha,hb,hc,hd]
    rfl

private theorem anchor : fermatPoint (line (0 : K)) := by
  simp [fermatPoint, line, zeroM, diag, bracketM, mul, fifth, subM, plus]

private theorem onLine (t : K) :
    chart (line t) ∧ exterior (line t) dirW (dirX (diag 1 0)) = 4*t := by
  rw [test]
  simp [chart, line, diag, tr, mul, bracketM, subM]

end FermatMixed

open FermatMixed in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13845_c2.main := by
  intro K _ _
  refine ⟨test, ?_, anchor, onLine, ?_⟩
  · intro p
    constructor
    · intro vanish
      apply detect
      intro h
      rw [← test, vanish]
    · intro e h
      rw [test,e]
      simp [tr, mul, zeroM, diag]
  · intro closed
    obtain ⟨openChart, coeff⟩ := onLine (1 : K)
    rw [closed _ openChart] at coeff
    norm_num at coeff
