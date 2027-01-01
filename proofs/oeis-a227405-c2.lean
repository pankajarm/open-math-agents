import OMAStatements.S_oeis_a227405_c2

open OMA.S_oeis_a227405_c2

private def pts : List (Int × Int) :=
  [(100,0),(80,60),(30,95),(-30,95),(-80,60),(-100,0),(-80,-60),
   (-30,-95),(30,-95),(80,-60),(40,0),(0,40),(-40,0),(0,-40)]

private def liftPt (x : Int × Int) : Pt := ((x.1:ℝ),(x.2:ℝ))

private theorem feasible : packing (pts.map liftPt) 3200 := by
  have small : ∀ x ∈ pts, x.1^2 + x.2^2 ≤ 10000 := by decide
  have separate : pts.Pairwise (fun x y => 3200 ≤ (x.1-y.1)^2 + (x.2-y.2)^2) := by decide
  refine ⟨by rw [List.length_map]; rfl,?_,List.pairwise_map.mpr ?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    simp only [rad,liftPt]
    exact_mod_cast small x hx
  · apply separate.imp
    intro x y h
    simp only [dist2,liftPt]
    exact_mod_cast h

private theorem pair {P : List Pt} {D : ℝ} (h : P.Pairwise (fun p q => D ≤ dist2 p q))
    {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : D ≤ dist2 p q := by
  induction P with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with rfl|hpTail
    · rcases List.mem_cons.mp hq with rfl|hq
      · exact (hne rfl).elim
      exact head q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [show dist2 p q = dist2 q p by unfold dist2; ring]
      exact head p hpTail
    exact ih tail hpTail hq

private theorem furthest (p : Pt) (L : List Pt) (h : L ≠ []) :
    ∃ q ∈ L, ∀ x ∈ L, dot p x ≤ dot p q := by
  induction L with
  | nil => exact (h rfl).elim
  | cons a L ih =>
    by_cases e : L = []
    · subst L; exact ⟨a,by simp,by simp⟩
    obtain ⟨q,hq,top⟩ := ih e
    rcases le_total (dot p a) (dot p q) with le|le
    · refine ⟨q,by simp [hq],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact le
      exact top x hx
    refine ⟨a,by simp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    exact (top x hx).trans le

private theorem room {x y m : ℝ} (xl : 4000 ≤ x) (xh : x ≤ 10000)
    (yl : 4000 ≤ y) (yh : y ≤ 10000) (hm : 0 ≤ m) (near : 4*x*y ≤ 5*m^2) :
    x+y-2*m < 3200 := by
  apply lt_of_not_ge
  intro far
  have sq := mul_nonneg (show 0 ≤ x+y-3200-2*m by linarith)
    (show 0 ≤ x+y-3200+2*m by linarith)
  have X := sub_nonneg.mpr xl
  have Y := sub_nonneg.mpr yl
  have U := sub_nonneg.mpr xh
  have V := sub_nonneg.mpr yh
  linarith [mul_nonneg X Y,mul_nonneg U V,mul_nonneg X U,mul_nonneg Y V]

private theorem arc (p q : Pt) {c s : ℝ} (circle : c^2+s^2 = 1)
    (lo : 3 ≤ 5*c) (hi : 25*c ≤ 21)
    (right : dot p (rot c s q) ≤ dot p q) (left : dot p (rot c (-s) q) ≤ dot p q) :
    0 ≤ dot p q ∧ 4*rad p*rad q ≤ 5*(dot p q)^2 := by
  let m := dot p q
  let b := p.2*q.1-p.1*q.2
  have e : dot p (rot c s q) = c*m+s*b := by simp only [m,b,dot,rot]; ring
  have f : dot p (rot c (-s) q) = c*m-s*b := by simp only [m,b,dot,rot]; ring
  rw [e] at right
  rw [f] at left
  change c*m+s*b ≤ m at right
  change c*m-s*b ≤ m at left
  have h : 0 < 1-c := by linarith
  have ht : 0 ≤ m := nonneg_of_mul_nonneg_left (show 0 ≤ m*(1-c) by linarith) h
  have prod := mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr left)
  have eq : (m-(c*m+s*b))*(m-(c*m-s*b)) =
      (1-c)*(2*m^2 - (1+c)*(rad p*rad q)) := by
    calc
      _ = (1-c)^2*m^2 - s^2*b^2 := by ring
      _ = _ := by
        rw [show s^2 = 1-c^2 by linarith,
          show b^2 = rad p*rad q - m^2 by simp only [rad,b,m,dot]; ring]
        ring
  rw [eq] at prod
  have le := nonneg_of_mul_nonneg_right prod h
  have nn (x : Pt) : 0 ≤ rad x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨ht,?_⟩
  change 4*rad p*rad q ≤ 5*m^2
  linarith [mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (nn p) (nn q))]

theorem OMA.solution : type_of% @OMA.S_oeis_a227405_c2.main := by
  refine ⟨⟨_,feasible⟩,?_⟩
  intro P D H c s unit lo p hp hp' ne
  have best := H.2 _ _ feasible
  have limit := H.1.2.1
  have moved (x) (hx : x ∈ P) (hx' : rot c s x ∈ P) (diff : rot c s x ≠ x) :
      4000 ≤ rad x ∧ 25*c ≤ 21 := by
    have e : dist2 (rot c s x) x = 2*(1-c)*rad x := by
      calc
        _ = (c^2+s^2+1-2*c)*rad x := by simp only [dist2,rot,rad]; ring
        _ = _ := by rw [unit]; ring
    have sep := best.trans (pair H.1.2.2 hx' hx diff)
    rw [e] at sep
    have nn : 0 ≤ rad x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have up : c ≤ 1 := by nlinarith [sq_nonneg s]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr lo) nn]
    · linarith [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr (limit x hx))]
  obtain ⟨xl,hi⟩ := moved p hp hp' ne
  refine ⟨hi,?_⟩
  intro L sub nonempty stable
  obtain ⟨q,hq,maximal⟩ := furthest p L nonempty
  obtain ⟨rq,lq,dq⟩ := stable q hq
  have yl := (moved q (sub hq) (sub rq) dq).1
  obtain ⟨hm,near⟩ := arc p q unit lo hi (maximal _ rq) (maximal _ lq)
  have small := room xl (limit p hp) yl (limit q (sub hq)) hm near
  by_cases eq : p = q
  · exact eq.symm ▸ hq
  have far := best.trans (pair H.1.2.2 hp (sub hq) eq)
  rw [show dist2 p q = rad p + rad q - 2*dot p q by unfold dist2 rad dot; ring] at far
  exact (small.not_ge far).elim
