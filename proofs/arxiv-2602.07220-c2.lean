import OMAStatements.S_arxiv_2602_07220_c2

open OMA.S_arxiv_2602_07220_c2

private def energy (a b c d : ℝ) := (a+d)^2 + (c-b)^2
private def diff (a b c d : ℝ) := a^2+c^2-b^2-d^2
private def mix (a b c d : ℝ) := a*b+c*d

private theorem squeeze {u v z w R H : ℝ}
    (h : u^2+v^2 = H) (nn : 0 ≤ R) (e : R^2 = z^2+w^2)
    (pair : u*z+v*w = R^2+1) :
    4*(R^2+1) ≤ (H+4)*R := by
  have id : H*R^2 = (R^2+1)^2 + (u*w-v*z)^2 := by
    rw [← pair, ← h,e]
    ring
  have pos : 0 < R := by
    apply lt_of_le_of_ne nn
    intro hz
    subst R
    linarith [sq_nonneg (u*w-v*z)]
  have aux := sq_nonneg (R^2+1-2*R)
  apply le_of_mul_le_mul_right _ pos
  linarith [sq_nonneg (u*w-v*z)]

private theorem bounds {a b c d x y R : ℝ}
    (unit : x^2+y^2 = 1) (det : a*d-b*c = 1)
    (nn : 0 ≤ R) (e : R^2 = (a*x+b*y)^2+(c*x+d*y)^2) :
    let m := energy a b c d + diff a b c d * (x^2-y^2) + 4*mix a b c d*(x*y)
    2*m ≤ (energy a b c d+4)*R ∧ 4*R ≤ m := by
  let u := (a+d)*x+(b-c)*y
  let v := (c-b)*x+(a+d)*y
  have h : u^2+v^2 = energy a b c d := by
    calc
      _ = energy a b c d * (x^2+y^2) := by unfold u v energy; ring
      _ = _ := by rw [unit, mul_one]
  have pair : u*(a*x+b*y)+v*(c*x+d*y) = R^2+1 := by
    calc
      _ = R^2 + (a*d-b*c)*(x^2+y^2) := by rw [e]; unfold u v; ring
      _ = _ := by rw [unit,det,one_mul]
  have mEq : energy a b c d + diff a b c d*(x^2-y^2) + 4*mix a b c d*(x*y) =
      2*(R^2+1) := by
    rw [e]
    unfold diff mix energy
    have eq := congrArg (fun t => (a^2+b^2+c^2+d^2)*t) unit
    linarith
  dsimp only
  rw [mEq]
  exact ⟨by linarith [squeeze h nn e pair],by linarith [sq_nonneg (R-1)]⟩

private theorem sumBounds (N : ℝ → ℝ → ℝ)
    (len : ∀ u v, 0 ≤ N u v ∧ N u v ^ 2 = u^2+v^2)
    (E : List Edge) (a b c d : ℝ) (det : a*d-b*c = 1) :
    let m := energy a b c d * perim E + diff a b c d * imbalance E + 4*mix a b c d*cross E
    2*m ≤ (energy a b c d+4)*imageLen N a b c d E ∧ 4*imageLen N a b c d E ≤ m := by
  induction E with
  | nil => simp [imageLen,perim,imbalance,cross,total]
  | cons e E ih =>
    have ⟨nn,eq⟩ := len (a*e.x+b*e.y) (c*e.x+d*e.y)
    obtain ⟨lo,hi⟩ := bounds e.unit det nn eq
    obtain ⟨l,r⟩ := ih
    simp only [imageLen,perim,imbalance,cross,total] at l r ⊢
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_left lo e.positive.le]
    · linarith only [r,mul_le_mul_of_nonneg_left hi e.positive.le]

private lemma vanishes (x y : ℝ) (h : ∀ t : ℝ, 0 ≤ t^2*x+4*t*y) : y = 0 := by
  have hx : 0 ≤ x := by linarith [h 1,h (-1)]
  have hp : 0 < x+1 := by linarith
  have u := h (-y/(x+1))
  field_simp at u
  apply eq_zero_of_pow_eq_zero (n := 2)
  linarith [sq_nonneg y, mul_nonneg (sq_nonneg y) hx]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_07220_c2.main := by
  intro N n E p
  have sufficient (x : imbalance E = 0) (y : cross E = 0)
      (a b c d : ℝ) (det : a*d-b*c = 1) :
      perim E ≤ imageLen N a b c d E ∧
      (imageLen N a b c d E = perim E ↔ a = d ∧ b = -c) := by
    obtain ⟨lo,hi⟩ := sumBounds N n E a b c d det
    rw [x,y] at lo hi
    have rotation : energy a b c d = 4 + (a-d)^2 + (b+c)^2 := by unfold energy; linarith
    have ge : 4 ≤ energy a b c d := by linarith [sq_nonneg (a-d),sq_nonneg (b+c)]
    have le : perim E ≤ imageLen N a b c d E := by
      apply le_of_mul_le_mul_left _ (show 0 < energy a b c d + 4 by linarith)
      linarith only [lo,mul_nonneg (sub_nonneg.mpr ge) p.le]
    refine ⟨le,?_,?_⟩
    · intro h
      rw [h] at lo
      have upper : energy a b c d ≤ 4 := by
        apply le_of_mul_le_mul_right _ p
        linarith only [lo]
      have ad : a-d = 0 := eq_zero_of_pow_eq_zero
        (show (a-d)^2 = 0 by linarith [sq_nonneg (a-d),sq_nonneg (b+c)])
      have bc : b+c = 0 := eq_zero_of_pow_eq_zero
        (show (b+c)^2 = 0 by linarith [sq_nonneg (a-d),sq_nonneg (b+c)])
      constructor <;> linarith
    · rintro ⟨e,f⟩
      have v : energy a b c d = 4 := by rw [rotation,e,f]; ring
      rw [v] at hi
      linarith only [hi,le]
  refine ⟨⟨?_,fun h a b c d det => (sufficient h.1 h.2 a b c d det).1⟩,
    fun x y a b c d det => (sufficient x y a b c d det).2⟩
  intro opt
  have test (a b c d : ℝ) (det : a*d-b*c = 1) :
      4*perim E ≤ energy a b c d*perim E + diff a b c d*imbalance E +
        4*mix a b c d*cross E :=
    (mul_le_mul_of_nonneg_left (opt a b c d det) (show 0 ≤ (4:ℝ) by linarith)).trans
      (sumBounds N n E a b c d det).2
  constructor
  · apply vanishes (4*perim E-8*cross E)
    intro t
    have h := test (1+t) (-t) t (1-t) (by ring)
    unfold energy diff mix at h
    linarith only [h]
  · apply vanishes (perim E-imbalance E)
    intro t
    have h := test 1 t 0 1 (by ring)
    unfold energy diff mix at h
    linarith only [h]
