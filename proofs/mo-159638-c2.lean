import OMAStatements.S_mo_159638_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_159638_c2

private def assemble {A : Type} [AddCommGroup A] {T : Tower} {q : ℤ}
    (a : ∀ i, A →+ (T.X i).C (q+1)) (b : ∀ i, A →+ (T.X i).C q) :
    A →+ Fib T q where
  toFun v := (fun i => a i v,fun i => b i v)
  map_zero' := by apply Prod.ext <;> funext i <;> simp
  map_add' x y := by apply Prod.ext <;> funext i <;> simp

private theorem components {T : Tower} {q : ℤ} (x y : Fib T q) :
    x = y ↔ ∀ i, x.1 i = y.1 i ∧ x.2 i = y.2 i := by
  constructor
  · rintro rfl i
    simp
  exact fun h => Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)

private theorem kernel (x : ℕ → ℤ) (h : ∀ i, x i - 3*x (i+1) = 0) : x = 0 := by
  have z (n i : ℕ) (hi : (x i).natAbs ≤ n) : x i = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      have e := h i
      have := ih (i+1) (by omega)
      omega
  exact funext fun i => z _ _ le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_159638_c2.main := by
  refine ⟨?_,?_,?_,kernel,?_⟩
  · intro T q x y
    constructor
    · apply (components ..).mpr
      intro i
      simp only [D,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,true_and]
      abel
    apply (components ..).mpr
    intro i
    simp [D,Cpx.sq,map_sub,T.comm]
  · intro V T a b
    constructor
    · rintro ⟨f,⟨hp,h⟩,_⟩ q i v
      have hc := (components ..).mp (h q v) i
      simp only [D,(hp _ _ _).1,(hp _ _ _).2] at hc
      exact ⟨hc.1,(sub_eq_iff_eq_add'.mp hc.2)⟩
    intro h
    refine ⟨fun q => assemble (T:=T) (q:=q) (a q) (b q),⟨fun q v i => ⟨rfl,rfl⟩,?_⟩,?_⟩
    · intro q v
      apply (components ..).mpr
      intro i
      exact ⟨(h q i v).1,sub_eq_iff_eq_add'.mpr (h q i v).2⟩
    intro g hg
    funext q
    apply AddMonoidHom.ext
    intro v
    exact (components ..).mpr (hg.1 q v)
  · intro V T f g
    constructor
    · rintro ⟨u,h⟩
      refine ⟨fun q i => ⟨⟨fun v => (u q v).1 i,by simp⟩,by intros; simp⟩,
          fun q i => ⟨⟨fun v => (u q v).2 i,by simp⟩,by intros; simp⟩,?_⟩
      intro q i v
      exact (components ..).mp (h q v) i
    rintro ⟨s,t,h⟩
    exact ⟨fun q => assemble (T:=T) (q:=q) (s q) (t q),
      fun q v => (components ..).mpr fun i => h q i v⟩
  rintro ⟨x,h⟩
  have hz := kernel (fun i => 2*x i+1) (by intro i; have := h i; omega)
  have he : 2*x 0 + 1 = 0 := congrFun hz 0
  omega
