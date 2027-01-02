import OMAStatements.S_mo_355344_c2
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice

open OMA.S_mo_355344_c2

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

private theorem li (x : P) : lower (Set.Iic x) :=
  fun _ h _ g => le_trans g h

private theorem reprP (F : P → Q) (m : Monotone F) (x : P) :
    extL F (Set.Iic x) = Set.Iic (F x) := by
  ext y
  exact ⟨fun ⟨z,h,g⟩ => le_trans g (m h),fun h => ⟨x,le_rfl,h⟩⟩

private theorem liftC (F : P → Q) (m : Monotone F) :
    cones F ↔ lexL (extL F) := by
  classical
  constructor
  · intro h
    constructor
    · ext y
      obtain ⟨z,g,_⟩ := h y ∅ (by simp)
      exact ⟨fun _ => trivial,fun _ => ⟨z,trivial,g⟩⟩
    intro U V u v
    ext y
    constructor
    · rintro ⟨z,⟨a,b⟩,g⟩
      exact ⟨⟨z,a,g⟩,⟨z,b,g⟩⟩
    rintro ⟨⟨x,a,g⟩,⟨w,b,f⟩⟩
    obtain ⟨z,k,r⟩ := h y {x,w} (by simp [g,f])
    exact ⟨z,⟨u _ a _ (r x (by simp)),v _ b _ (r w (by simp))⟩,k⟩
  rintro ⟨t,b⟩ y S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have h : y ∈ extL F Set.univ := by rw [t]; trivial
    obtain ⟨z,_,g⟩ := h
    exact ⟨z,g,by simp⟩
  | @insert x S _ ih =>
    intro a
    obtain ⟨z,g,r⟩ := ih fun w hw => a w (Finset.mem_insert_of_mem hw)
    have h : y ∈ extL F (Set.Iic x ∩ Set.Iic z) := by
      rw [b _ _ (li x) (li z),reprP _ m,reprP _ m]
      exact ⟨a x (by simp),g⟩
    obtain ⟨w,⟨wx,wz⟩,k⟩ := h
    refine ⟨w,k,fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl|us
    · exact wx
    exact le_trans wz (r _ us)

theorem OMA.solution : type_of% @OMA.S_mo_355344_c2.main := by
  intro P Q _ _
  constructor
  · intro F m
    refine ⟨liftC F m,fun x => ⟨F x,reprP _ m x⟩,fun h =>
      ⟨(liftC _ m).mp h,?_,?_⟩⟩
    · rintro _ _ y ⟨x,hx,g⟩ z k
      exact ⟨x,hx,le_trans k g⟩
    intro A _
    ext y
    constructor
    · rintro ⟨x,⟨U,hU,hx⟩,g⟩
      exact ⟨extL F U,⟨U,hU,rfl⟩,x,hx,g⟩
    rintro ⟨_,⟨U,hU,rfl⟩,x,hx,g⟩
    exact ⟨x,⟨U,hU,hx⟩,g⟩
  rintro H ⟨⟨t,b⟩,_,s⟩ h
  choose F f using h
  have v (U : Set P) (a : lower U) : H U = extL F U := by
    have e : ⋃₀ (Set.Iic '' U) = U := by
      ext x
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,g⟩
        exact a _ hz _ g
      intro hx
      exact ⟨Set.Iic x,⟨x,hx,rfl⟩,le_rfl⟩
    have w := s (Set.Iic '' U) (by rintro _ ⟨x,_,rfl⟩; exact li x)
    rw [e] at w
    rw [w]
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,g⟩
      rw [f] at g
      exact ⟨x,hx,g⟩
    rintro ⟨x,hx,g⟩
    exact ⟨H (Set.Iic x),⟨_,⟨x,hx,rfl⟩,rfl⟩,by rw [f]; exact g⟩
  have m : Monotone F := by
    intro x z g
    have h : F x ∈ H (Set.Iic z) := by
      rw [v _ (li z)]
      exact ⟨x,g,le_rfl⟩
    rw [f] at h
    exact h
  refine ⟨F,⟨m,(liftC F m).mpr ⟨?_,?_⟩,v⟩,?_⟩
  · rw [← v _ (by intro _ _ _ _; trivial),t]
  · intro U V u w
    rw [← v _ u,← v _ w,← b _ _ u w,v]
    exact fun _ h _ g => ⟨u _ h.1 _ g,w _ h.2 _ g⟩
  rintro G ⟨mg,_,a⟩
  funext x
  have e := a _ (li x)
  rw [reprP _ mg,f] at e
  exact (Set.Iic_injective e).symm
