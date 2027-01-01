import OMAStatements.S_mo_229941_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_229941_c2

theorem OMA.solution : type_of% @OMA.S_mo_229941_c2.main := by
  intro G A _ _ _ _ _ _ ρ hc z w hz hw
  have e0 : z 1 = 0 := by simpa using (hz.2 1 1).symm
  let B := fun (a : A) (i : Bool) => if i then a else 0
  let C := fun a i j g => z g + B a j - ρ g (B a i)
  have formula {u : G → A} {c : Bool → Bool → G → A} (h : Cylinder ρ z u c) :
      c = C (c false true 1) := by
    funext i j g
    have hi (k : Bool) : c false k 1 = B (c false true 1) k := by
      cases k
      · exact h.2.1 false
      · rfl
    have h₁ := h.2.2.1 false i j g 1
    have h₂ := h.2.2.1 false false j 1 g
    rw [mul_one,hi] at h₁
    rw [one_mul,hi j,h.2.2.2.1,map_one,AddMonoid.End.one_apply] at h₂
    exact eq_sub_of_add_eq (h₁.symm.trans (h₂.trans (add_comm _ _)))
  have nec {u : G → A} {c : Bool → Bool → G → A} (h : Cylinder ρ z u c) (g : G) :
      u g = z g + c false true 1 - ρ g (c false true 1) := by
    exact (congrFun h.2.2.2.2 g).symm.trans (congrArg (fun d => d true true g) (formula h))
  have build (u : G → A) (a : A) (h : ∀ g, u g = z g + a - ρ g a) :
      ∃! c, Cylinder ρ z u c ∧ c false true 1 = a := by
    refine ⟨C a,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
    · intro i j
      exact (hz.1.add continuous_const).sub (hc _)
    · intro i
      simp [C,e0]
    · intro i j k g l
      have mulapp (r s : AddMonoid.End A) (x : A) : (r*s) x = r (s x) := rfl
      simp only [C,hz.2,map_mul,mulapp,map_sub,map_add]
      abel
    · funext g
      simp [C,B]
    · exact funext fun g => (h g).symm
    · simp [C,B,e0]
    · rintro c ⟨h',he⟩
      exact (formula h').trans (congrArg C he)
  refine ⟨⟨?_,?_⟩,build w,?_⟩
  · rintro ⟨c,hc'⟩
    exact ⟨_,nec hc'⟩
  · rintro ⟨a,ha⟩
    obtain ⟨c,hc',_⟩ := build w a ha
    exact ⟨c,hc'.1⟩
  · intro a
    constructor
    · rintro ⟨c,hc',ha⟩ g
      have h := nec hc' g
      rw [ha,eq_sub_iff_add_eq] at h
      exact add_left_cancel h
    · intro h
      exact (build z a (by intro g; rw [h,add_sub_cancel_right])).exists
