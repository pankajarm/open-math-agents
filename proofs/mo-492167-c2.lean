import OMAStatements.S_mo_492167_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_492167_c2

theorem OMA.solution : type_of% @OMA.S_mo_492167_c2.main := by
  intro k V W _ _ _ _ _ d a b f g
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    simp [change]
  · constructor
    · intro e v
      have h := congrArg Prod.snd (e (v,0))
      simp [change,liftD] at h
      simp only [act,LinearMap.sub_apply,LinearMap.comp_apply]
      calc
        b v - a v = (d (f v) + b v) - a v - d (f v) := by abel
        _ = g (d v) - d (f v) := by rw [← h]; abel
    intro e x
    apply Prod.ext
    · rfl
    have h := e x.1
    simp only [act,LinearMap.sub_apply,LinearMap.comp_apply] at h
    simp only [change,liftD,map_add]
    rw [show g (d x.1) = b x.1 - a x.1 + d (f x.1) from (sub_eq_iff_eq_add.mp h.symm)]
    abel
  · intro h v hv
    refine ⟨-f v,?_⟩
    rw [h]
    simp [act,hv]
  intro e
  have cyc (v : V) (h : d v = 0) : d (f v) = 0 := by rw [← e,h,map_zero]
  refine ⟨cyc,?_,?_,?_⟩
  · rintro y z ⟨x,h⟩
    exact ⟨f x,by rw [← map_sub,h,e]⟩
  · intro h l hl v
    simp only [lie,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hl,e]
  intro H v hv
  obtain ⟨x,hx⟩ := H v hv
  obtain ⟨y,hy⟩ := H _ (cyc v hv)
  refine ⟨f x - y,?_⟩
  simp only [act,LinearMap.sub_apply,LinearMap.comp_apply]
  calc
    _ = (g (a v) - g (b v)) - (a (f v) - b (f v)) := by abel
    _ = _ := by rw [← map_sub,hx,hy,e,map_sub]
