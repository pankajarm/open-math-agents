import OMAStatements.S_arxiv_2605_10506_c2
open OMA.S_arxiv_2605_10506_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_10506_c2.main := by
  intro R _ _ _
  have lower (e d M : R) (he : 0 < e) (hs : 32*e ≤ 1) (hd : 0 < d)
      (hm : 64*e*M ≤ d) : gap e d M (d^2/128) := by
    intro x y z U V W T box lim visc
    obtain ⟨hx,hx',hy,hy',_,_⟩ := box
    obtain ⟨s,h,G,A,B,es,_,hl,_,hu,hv,ha,_,_,hb⟩ := lim
    obtain ⟨t,k,H,C,D,et,hk,_,ku,hw,ht,_,hc,hD,_⟩ := visc
    have px : 0 ≤ x := by linarith only [hx,he]
    have py : 0 ≤ y := by linarith only [hy]
    have x2 : x^2 ≤ 4*e^2 := by
      nlinarith only [mul_self_le_mul_self px hx']
    have y2 : 1 ≤ y^2 := by nlinarith only [hy]
    have small : 8*s ≤ 1 := by
      apply le_of_mul_le_mul_left _ he
      linarith only [es,x2,mul_le_mul_of_nonneg_left hs he.le]
    have large : 1 ≤ t := by
      apply le_of_mul_le_mul_left _ he
      linarith only [et,sq_nonneg x,mul_le_mul_of_nonneg_left y2 he.le,
        mul_nonneg he.le (sq_nonneg z)]
    have sep : 3 ≤ 8*(h-k) := by
      linarith only [small,hl,ku,mul_le_mul_of_nonneg_right large hk]
    have mainTerm : 3*d ≤ 8*(h-k)*d*(y^2+x^2) := by
      have a := mul_le_mul_of_nonneg_right sep hd.le
      have b : 1 ≤ y^2+x^2 := by linarith only [y2,sq_nonneg x]
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 3*d by linarith only [hd]),
        mul_le_mul_of_nonneg_right a (show 0 ≤ y^2+x^2 by linarith only [b])]
    have x1 : x ≤ 1 := by linarith only [hx',hs]
    have yt : y ≤ 2 := by linarith only [hy',hs]
    have err (p q a : R) (lo : -e*M ≤ p) (hi : q ≤ e*M) (pa : 0 ≤ a)
        (ua : a ≤ 2) : 16*a*(p-q) ≥ -d := by
      have b : -2*d ≤ 64*(p-q) := by linarith only [lo,hi,hm]
      linarith only [mul_le_mul_of_nonneg_left b pa,mul_le_mul_of_nonneg_left ua hd.le]
    have proj : d ≤ 4*(y*(U-W)-x*(V-T)) := by
      rw [hu,hv,hw,ht]
      linarith only [mainTerm,err A C y ha hc py yt,err D B x hD hb px (by linarith only [x1])]
    have size : x^2+y^2 ≤ 5 := by
      nlinarith only [mul_self_le_mul_self px x1,mul_self_le_mul_self py yt]
    have sq := mul_self_le_mul_self hd.le proj
    have pos := add_nonneg (sq_nonneg (U-W)) (sq_nonneg (V-T))
    linarith only [sq, sq_nonneg (x*(U-W)+y*(V-T)),
      mul_le_mul_of_nonneg_right size pos, mul_pos hd hd]
  refine ⟨lower, ?_⟩
  intro e d r M good slow C N
  obtain ⟨j,hj,h⟩ := slow (128*C) N
  obtain ⟨a,b,c,f⟩ := good j
  refine ⟨j,hj,?_⟩
  intro x y z U V W T box lim visc
  exact lt_trans (by linarith only [h])
    (lower _ _ _ a b c f x y z U V W T box lim visc)
