import OMAStatements.S_mo_362894_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_362894_c2

private def rep {E : Type} (f : E → E) (v : E) : ℕ → E
  | 0 => v
  | n+1 => f (rep f v n)

theorem OMA.solution : type_of% @OMA.S_mo_362894_c2.main := by
  intro K E _ _ _ A B
  have curv : ∀ (u : Jet E) i j, exterior A B (dx A u) (dy B u) i j =
      A (B (u i j)) - B (A (u i j)) := by
    intro u i j
    simp only [exterior,dx,dy,map_sub]
    abel
  refine ⟨curv, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h v
    apply sub_eq_zero.mp
    rw [← curv (fun _ _ => v) 0 0, h]
    rfl
  · intro h u
    funext i j
    rw [curv, h, sub_self]
    rfl
  · intro h v
    let u : Jet E := fun i j => rep A (rep B v j) i
    have uy : ∀ i j, u i (j+1) = B (u i j) := by
      intro i j
      induction i with
      | zero => rfl
      | succ i ih =>
        change A (u i (j+1)) = B (A (u i j))
        rw [ih,h]
    refine ⟨u, ⟨rfl, ?_, ?_⟩, ?_⟩
    · funext i j
      exact sub_self (A (u i j))
    · funext i j
      exact sub_eq_zero.mpr (uy i j)
    · rintro w ⟨hw,hx,hy⟩
      have wx : ∀ i j, w (i+1) j = A (w i j) :=
        fun i j => sub_eq_zero.mp (congrFun (congrFun hx i) j)
      have wy : ∀ j, w 0 (j+1) = B (w 0 j) :=
        fun j => sub_eq_zero.mp (congrFun (congrFun hy 0) j)
      funext i j
      induction i with
      | zero =>
        induction j with
        | zero => exact hw
        | succ j ih => rw [wy, ih, uy]
      | succ i ih =>
        rw [wx, ih]
        rfl
  · intro h v
    obtain ⟨u,⟨hv,hx,hy⟩,_⟩ := h v
    have e := curv u 0 0
    rw [hx,hy,hv] at e
    apply sub_eq_zero.mp
    rw [← e]
    simp [exterior,dx,dy]
