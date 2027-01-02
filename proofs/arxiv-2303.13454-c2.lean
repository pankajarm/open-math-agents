import OMAStatements.S_arxiv_2303_13454_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt

open OMA.S_arxiv_2303_13454_c2

variable {H P G Y : Type} [NonUnitalRing H] [Preorder Y]
  {D : Data H P G Y} {z : H →+ H}

private theorem coherent (hz : depthZero D z) : compatible D (kernel D z) := by
  unfold compatible kernel
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · rw [← hz.2.1, D.idem]
    · rw [← hz.1, D.idem]
  · intro p g h
    rw [← hz.2.2.1, D.fixed p g h]
  · intro p q hpq
    rw [← hz.1,D.absorb p q hpq]

private theorem commutes (hz : depthZero D z) (t : Y) (f : H) :
    average D.ad D.sgn (D.reps t) (kernel D z) * f =
      z (average D.ad D.sgn (D.reps t) D.e * f) := by
  rw [hz.1]
  congr 1
  unfold average
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_zsmul, hz.2.2.1]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13454_c2.main := by
  intro H P G Y inst ord D z hz
  refine ⟨coherent hz,?_,?_⟩
  · intro f
    obtain ⟨y,hy⟩ := D.stable f
    exact ⟨y, fun t ht => by rw [commutes hz, hy t ht, hz.2.2.2]⟩
  · intro w hw
    constructor
    · intro p
      change z (kernel D w p) = z (D.e p) * kernel D w p
      rw [← hz.1, ((coherent hw).1 p).1]
    · intro h
      apply AddMonoidHom.ext
      intro f
      obtain ⟨y,hy⟩ := D.stable f
      have hs := hy y le_rfl
      calc
        z f = average D.ad D.sgn (D.reps y) (kernel D z) * f := by
          rw [commutes hz,hs,hz.2.2.2]
        _ = average D.ad D.sgn (D.reps y) (kernel D w) * f := by rw [h]
        _ = w f := by rw [commutes hw,hs,hw.2.2.2]
