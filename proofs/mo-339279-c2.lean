import OMAStatements.S_mo_339279_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_339279_c2

private theorem relabb (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ab * (spin x y).ab = (spin x y).aa * (spin x y).bb := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x2^2)*hx + (4*x.x2^2)*hy + (-4*x.x2*y.x2)*hxy

private theorem relabc (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ab * (spin x y).ac = (spin x y).aa * (spin x y).bc := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x1*y.x2)*hx + (-4*x.x1*x.x2)*hy + (2*x.x1*y.x2 + 2*x.x2*y.x1)*hxy

private theorem relabd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ab * (spin x y).ad = (spin x y).aa * (spin x y).bd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x2*y.x3)*hx + (-4*x.x2*x.x3)*hy + (2*x.x2*y.x3 + 2*x.x3*y.x2)*hxy

private theorem relacc (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ac * (spin x y).ac = (spin x y).aa * (spin x y).cc := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x1^2)*hx + (4*x.x1^2)*hy + (-4*x.x1*y.x1)*hxy

private theorem relacd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ac * (spin x y).ad = (spin x y).aa * (spin x y).cd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x1*y.x3)*hx + (4*x.x1*x.x3)*hy + (-2*x.x1*y.x3 - 2*x.x3*y.x1)*hxy

private theorem reladd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ad * (spin x y).ad = (spin x y).aa * (spin x y).dd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x3^2)*hx + (-4*x.x1*x.x4 - 4*x.x2*x.x5)*hy + (x.x1*y.x4 + x.x2*y.x5 - 2*x.x3*y.x3 + x.x4*y.x1 + x.x5*y.x2)*hxy

private theorem relbac (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ab * (spin x y).bc = (spin x y).bb * (spin x y).ac := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x2*y.x3)*hx + (4*x.x2*x.x3)*hy + (-2*x.x2*y.x3 - 2*x.x3*y.x2)*hxy

private theorem relbad (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ab * (spin x y).bd = (spin x y).bb * (spin x y).ad := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x2*y.x4)*hx + (-4*x.x2*x.x4)*hy + (2*x.x2*y.x4 + 2*x.x4*y.x2)*hxy

private theorem relbcc (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).bc * (spin x y).bc = (spin x y).bb * (spin x y).cc := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x3^2)*hx + (-4*x.x1*x.x4 - 4*x.x2*x.x5)*hy + (x.x1*y.x4 + x.x2*y.x5 - 2*x.x3*y.x3 + x.x4*y.x1 + x.x5*y.x2)*hxy

private theorem relbcd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).bc * (spin x y).bd = (spin x y).bb * (spin x y).cd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x3*y.x4)*hx + (-4*x.x3*x.x4)*hy + (2*x.x3*y.x4 + 2*x.x4*y.x3)*hxy

private theorem relbdd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).bd * (spin x y).bd = (spin x y).bb * (spin x y).dd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x4^2)*hx + (4*x.x4^2)*hy + (-4*x.x4*y.x4)*hxy

private theorem relcab (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ac * (spin x y).bc = (spin x y).cc * (spin x y).ab := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x1*y.x3)*hx + (4*x.x1*x.x3)*hy + (-2*x.x1*y.x3 - 2*x.x3*y.x1)*hxy

private theorem relcad (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ac * (spin x y).cd = (spin x y).cc * (spin x y).ad := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x1*y.x5)*hx + (4*x.x1*x.x5)*hy + (-2*x.x1*y.x5 - 2*x.x5*y.x1)*hxy

private theorem relcbd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).bc * (spin x y).cd = (spin x y).cc * (spin x y).bd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x3*y.x5)*hx + (4*x.x3*x.x5)*hy + (-2*x.x3*y.x5 - 2*x.x5*y.x3)*hxy

private theorem relcdd (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).cd * (spin x y).cd = (spin x y).cc * (spin x y).dd := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x5^2)*hx + (4*x.x5^2)*hy + (-4*x.x5*y.x5)*hxy

private theorem reldab (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ad * (spin x y).bd = (spin x y).dd * (spin x y).ab := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x3*y.x4)*hx + (-4*x.x3*x.x4)*hy + (2*x.x3*y.x4 + 2*x.x4*y.x3)*hxy

private theorem reldac (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).ad * (spin x y).cd = (spin x y).dd * (spin x y).ac := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (-4*y.x3*y.x5)*hx + (-4*x.x3*x.x5)*hy + (2*x.x3*y.x5 + 2*x.x5*y.x3)*hxy

private theorem reldbc (x y : Row) (hx : q x = 0) (hy : q y = 0) (hxy : polar x y = 0) :
    (spin x y).bd * (spin x y).cd = (spin x y).dd * (spin x y).bc := by
  unfold q at hx hy
  unfold polar at hxy
  dsimp only [spin, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  linear_combination (4*y.x4*y.x5)*hx + (4*x.x4*x.x5)*hy + (-2*x.x4*y.x5 - 2*x.x5*y.x4)*hxy

private theorem allzero {a b z : ℂ} (ha : a = 0) (hz : z*z = a*b) : z = 0 := by
  rw [ha,zero_mul] at hz
  exact (mul_eq_zero.mp hz).elim id id

theorem OMA.solution : type_of% @OMA.S_mo_339279_c2.main := by
  intro x y full hx hy hxy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases ha : (spin x y).aa = 0
    · by_cases hb : (spin x y).bb = 0
      · by_cases hc : (spin x y).cc = 0
        · by_cases hd : (spin x y).dd = 0
          · exfalso
            have hab := allzero ha (relabb x y hx hy hxy)
            have hac := allzero ha (relacc x y hx hy hxy)
            have had := allzero ha (reladd x y hx hy hxy)
            have hbc := allzero hb (relbcc x y hx hy hxy)
            have hbd := allzero hb (relbdd x y hx hy hxy)
            have hcd := allzero hc (relcdd x y hx hy hxy)
            dsimp only [spin] at ha hb hc hd hab hac had hbc hbd hcd
            apply full
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · linear_combination (ha) / 2
            · linear_combination (hac) / 2
            · linear_combination (-had - hbc) / 2
            · linear_combination (-hc) / 2
            · linear_combination (-hab) / 2
            · linear_combination (hb) / 2
            · linear_combination (-had + hbc) / 2
            · linear_combination (-hbd) / 2
            · linear_combination (-hcd) / 2
            · linear_combination (hd) / 2
          · exact Or.inr (Or.inr (Or.inr hd))
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha
  · exact ⟨rfl,
           rfl,
           rfl,
           rfl,
           relabb x y hx hy hxy,
           relabc x y hx hy hxy,
           relabd x y hx hy hxy,
           relacc x y hx hy hxy,
           relacd x y hx hy hxy,
           reladd x y hx hy hxy⟩
  · exact ⟨(relabb x y hx hy hxy).trans (mul_comm _ _),
           mul_comm _ _,
           relbac x y hx hy hxy,
           relbad x y hx hy hxy,
           rfl,
           rfl,
           rfl,
           relbcc x y hx hy hxy,
           relbcd x y hx hy hxy,
           relbdd x y hx hy hxy⟩
  · exact ⟨(relacc x y hx hy hxy).trans (mul_comm _ _),
           relcab x y hx hy hxy,
           mul_comm _ _,
           relcad x y hx hy hxy,
           (relbcc x y hx hy hxy).trans (mul_comm _ _),
           mul_comm _ _,
           relcbd x y hx hy hxy,
           rfl,
           rfl,
           relcdd x y hx hy hxy⟩
  · exact ⟨(reladd x y hx hy hxy).trans (mul_comm _ _),
           reldab x y hx hy hxy,
           reldac x y hx hy hxy,
           mul_comm _ _,
           (relbdd x y hx hy hxy).trans (mul_comm _ _),
           reldbc x y hx hy hxy,
           mul_comm _ _,
           (relcdd x y hx hy hxy).trans (mul_comm _ _),
           mul_comm _ _,
           rfl⟩
