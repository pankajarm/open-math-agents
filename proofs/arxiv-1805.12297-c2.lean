import OMAStatements.S_arxiv_1805_12297_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic

open OMA.S_arxiv_1805_12297_c2

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem swap {Y : Form K E} (h : skew Y) (x y : E) : Y x y = -Y y x := by
  have e := h (x+y)
  simp only [map_add, LinearMap.add_apply, h x, h y, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)

private theorem smoothZero {X : Biv K E} {Y : Form K E} (h : reg X Y) (f : D K E) :
    Y (X f) = 0 := by
  obtain ⟨s,u,v,w,h⟩ := h
  have a : Y v = 0 := by
    ext z
    rw [swap s]
    have e := h z 0
    simp only [map_zero,add_zero] at e
    simp [e]
  have b : Y u = 0 := by
    ext z
    have e := h 0 z
    simpa using e
  rw [w.2, map_sub, map_smul, map_smul, a,b,smul_zero, smul_zero, sub_zero]

private theorem zero {X : Biv K E} {Y : Form K E} (h : normal X Y) (f : D K E) :
    Y (X f) = 0 := by
  ext z
  apply h.2.2 1 (fun W Z => Z (W f) z) (.mixed f z)
  intro W Z r
  rw [smoothZero r]
  rfl

private theorem regular {X : Biv K E} {Y : Form K E} (s : skew Y)
    (c : cone X) (h : X ≠ 0) (e : ∀ f, Y (X f) = 0) : normal X Y := by
  obtain ⟨u,v,w⟩ := c.resolve_left h
  obtain ⟨f,g,a,b,d,j⟩ := w.1
  have vf := e f
  rw [w.2, a,b,one_smul,zero_smul,sub_zero] at vf
  have ug := e g
  rw [w.2,d,j,zero_smul,one_smul,zero_sub,map_neg,neg_eq_zero] at ug
  refine ⟨c,s,fun n p _ hp => hp X Y ⟨s,u,v,w,?_⟩⟩
  intro i k
  rw [swap s i v,vf,ug]
  simp

private theorem shrink (X : Biv K E) (Y : Form K E)
    {p : Biv K E → Form K E → K} {n : ℕ} (h : Poly n p) :
    p 0 Y = (0 : K)^n * p X Y := by
  induction h with
  | const c => simp
  | first f g => simp
  | second u v => simp
  | mixed f z => simp
  | plus _ _ a b => dsimp only; rw [a,b,mul_add]
  | times _ _ a b => dsimp only; rw [a,b,pow_add,mul_mul_mul_comm]

private theorem collapse {X : Biv K E} {Y : Form K E} (h : normal X Y) :
    normal 0 Y := by
  refine ⟨Or.inl rfl,h.2.1,fun n p hp e => ?_⟩
  rw [shrink X Y hp,h.2.2 n p hp e,mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297_c2.main := by
  intro K E _ _ _ X Y s
  refine ⟨⟨fun h => ⟨h.1,X,Y,h,rfl⟩,?_⟩,
    fun h c => ⟨zero,regular s c h⟩,collapse⟩
  rintro ⟨c,W,Z,hw,eq⟩
  have yeq : Z = Y := by
    apply LinearMap.ext
    intro v
    have m := congrArg Prod.snd (congrFun (congrFun eq v) 0)
    simpa [moment] using m
  subst Z
  by_cases h : X = 0
  · subst X
    exact collapse hw
  apply regular s c h
  intro f
  have m := congrArg Prod.snd (congrFun (congrFun eq 0) f)
  have e := zero hw f
  simpa [moment,e,eq_comm] using m
