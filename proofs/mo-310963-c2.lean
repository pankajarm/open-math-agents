import OMAStatements.S_mo_310963_c2
import Mathlib.Data.Quot

open OMA.S_mo_310963_c2

namespace SplitPages

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] (A : Model V) (B : Model W)

private def diff (r p : ℤ) : page A r p → page A r (p+r) :=
  Quot.map (step A) (by
    rintro x y ⟨u, hu, h⟩
    refine ⟨x.val - y.val - A.d u, ?_, ?_⟩
    · rw [show p+r-r+1=p+1 by omega]
      exact h
    · change A.d x.val - A.d y.val - A.d (x.val - y.val - A.d u) ∈ _
      rw [map_sub, map_sub, A.sq, sub_zero, sub_self]
      exact (A.F _).zero_mem)

variable (s r p : ℤ)

private def fst (z : Z (split A B s) r p) : Z A r p :=
  ⟨z.val.1,z.property.1.1,z.property.2.1⟩

private def snd (z : Z (split A B s) r p) : Z B r (p-s) :=
  ⟨z.val.2,z.property.1.2,by rw [show p-s+r=p+r-s by omega]; exact z.property.2.2⟩

private def combine (x : Z A r p) (y : Z B r (p-s)) : Z (split A B s) r p :=
  ⟨(x.val,y.val),⟨x.property.1,y.property.1⟩,x.property.2,by
    change B.d y.val ∈ B.F (p+r-s)
    rw [show p+r-s=p-s+r by omega]
    exact y.property.2⟩

private def iso : page (split A B s) r p ≃ page A r p × page B r (p-s) where
  toFun := Quot.lift (fun z => (Quot.mk _ (fst A B s r p z), Quot.mk _ (snd A B s r p z))) (by
    rintro x y ⟨u, hu, h⟩
    refine Prod.ext (Quot.sound ⟨u.1,hu.1,h.1⟩) (Quot.sound ⟨u.2,?_,?_⟩)
    · rw [show p-s-r+1=p-r+1-s by omega]
      exact hu.2
    · rw [show p-s+1=p+1-s by omega]
      exact h.2)
  invFun t := Quot.map₂ (combine A B s r p) (by
    rintro x y z ⟨u,hu,h⟩
    refine ⟨(0,u), ⟨(A.F _).zero_mem,?_⟩, ?_, ?_⟩
    · rw [show p-s-r+1=p-r+1-s by omega] at hu
      exact hu
    · change x.val - x.val - A.d 0 ∈ A.F (p+1)
      simp
    · rw [show p-s+1=p+1-s by omega] at h
      exact h) (by
    rintro x y z ⟨u,hu,h⟩
    refine ⟨(u,0), ⟨hu,(B.F _).zero_mem⟩, h, ?_⟩
    change z.val - z.val - B.d 0 ∈ B.F (p+1-s)
    simp) t.1 t.2
  left_inv q := Quot.induction_on q fun _ => rfl
  right_inv t := by
    rcases t with ⟨a,b⟩
    induction a using Quot.induction_on
    induction b using Quot.induction_on
    rfl

private lemma castMk {i j : ℤ} (h : i = j) (x : Z A r i) (y : Z A r j)
    (e : x.val = y.val) :
    cast (congrArg (page A r) h) (Quot.mk _ x) = Quot.mk _ y := by
  subst j
  rw [show x = y from Subtype.ext e]
  rfl

end SplitPages

open SplitPages

theorem OMA.solution : type_of% @OMA.S_mo_310963_c2.main := by
  intro V W _ _ A B s r _ C
  refine ⟨iso A B s r, diff C r, diff A r, diff B r, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro p z
    exact ⟨fst A B s r p z, snd A B s r p z, rfl,rfl⟩
  · intro p z
    refine Quot.induction_on z fun x => ⟨rfl,?_⟩
    exact (castMk B r (show p-s+r=p+r-s by omega)
      (step B (snd A B s r p x)) (snd A B s r (p+r) (step C x)) rfl).symm
