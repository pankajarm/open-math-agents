import OMAStatements.S_mo_260421_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.NatInt

open OMA.S_mo_260421_c2

namespace EllipticLattice

private lemma axis (A : ℤ →+ B) (n : ℤ) : A n = n * A 1 := by
  simpa [zsmul_eq_mul] using map_zsmul A n 1

private lemma classify (d : B) (q : L → B) :
    Semi d q ↔ ∃! p : V, q = form d p := by
  constructor
  · intro h
    have h0 : q (0,0) = 0 := by
      have hh := h (0,0) (0,0)
      simpa [Prod.mk_add_mk] using hh.symm
    let A : ℤ →+ B := {
      toFun := fun m => q (m,0)
      map_zero' := h0
      map_add' := fun m n => by simpa [Prod.mk_add_mk] using h (m,0) (n,0) }
    let C : ℤ →+ B := {
      toFun := fun n => q (0,n)
      map_zero' := h0
      map_add' := fun m n => by simpa [Prod.mk_add_mk] using h (0,m) (0,n) }
    refine ⟨(q (1,0),q (0,1)), ?_, ?_⟩
    · funext x
      rcases x with ⟨m,n⟩
      have ha : q (m,0) = (m:B)*q (1,0) := axis A m
      have hc : q (0,n) = (n:B)*q (0,1) := axis C n
      have hs := h (m,0) (0,n)
      simp [Prod.mk_add_mk,ha,hc] at hs
      rw [hs]
      simp only [form]
      ring
    · intro p hp
      rw [hp]
      simp [form]
  · rintro ⟨p,rfl,_⟩ x y
    simp only [form, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

private lemma obstruction : ∀ d a b u v w z : B,
    u*z - v*w = 1 →
    d*u*v + u*a + v*b = 0 → d*w*z + w*a + z*b = 0 → criterion d (a,b) := by
  intro d a
  have hx : ∀ i : B, i = 0 ∨ i = 1 := by decide
  rcases hx d with rfl | rfl <;> rcases hx a with rfl | rfl <;> decide

private lemma test (d : B) (p : V) : ZeroChar d (form d p) ↔ criterion d p := by
  rcases p with ⟨a,b⟩
  constructor
  · rintro ⟨u,v,w,z,he,hq⟩
    apply obstruction d a b u v w z
    · simpa using congrArg (fun x : ℤ => (x:B)) he
    · simpa [form] using hq 1 0
    · simpa [form] using hq 0 1
  · intro h
    have cases : ∀ d a b : B, criterion d (a,b) →
        (a = 0 ∧ b = 0) ∨ (d = 1 ∧ a = 1 ∧ b = 0) ∨
        (d = 1 ∧ a = 0 ∧ b = 1) := by decide
    have he : ∀ x : B, x*x+x=0 := by decide
    rcases cases d a b h with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨1,0,0,1,by decide,fun m n => by simp [form]⟩
    · refine ⟨1,1,0,1,by decide,?_⟩
      intro m n
      simp [form, mul_add]
      rw [add_right_comm, he, zero_add]
    · refine ⟨1,0,1,1,by decide,?_⟩
      intro m n
      simp [form, add_mul]
      rw [add_assoc, he, add_zero]

private lemma count : ∀ d : B, ∀ p : V,
    (Finset.univ.filter (fun t : V => criterion d (p+t))).card =
      if d = 0 then 1 else 3 := by decide

end EllipticLattice

open EllipticLattice

theorem OMA.solution : type_of% @OMA.S_mo_260421_c2.main := by
  classical
  intro d
  refine ⟨classify d, test d, ?_⟩
  intro p
  exact (congrArg Finset.card (Finset.filter_congr
    (s := Finset.univ) (fun t _ => test d (p+t)))).trans (count d p)
