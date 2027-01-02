import OMAStatements.S_mo_450827_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_450827_c2

theorem OMA.solution : type_of% @OMA.S_mo_450827_c2.main := by
  intro R B _ _ π onto
  have criterion (K : R → R → Prop) :
      flatLift π K ↔ ∃ s, normal π s ∧ K = graph π s := by
    constructor
    · rintro ⟨red,nil,sub,mul⟩
      classical
      let f := fun x => if h : π x = 0 then ((red x).mpr h).choose else 0
      have mem (x) (hx : π x = 0) : K x (f x) := by
        unfold f
        rw [dif_pos hx]
        exact ((red x).mpr hx).choose_spec
      have eq (x y) (h : K x y) : π y = π (f x) := by
        have p := sub _ _ _ _ h (mem x ((red x).mp ⟨_,h⟩))
        rw [sub_self,nil,map_sub,sub_eq_zero] at p
        exact p
      refine ⟨fun x => π (f x),⟨?_,?_⟩,?_⟩
      · intro x y hx hy
        dsimp only
        rw [← eq _ _ (sub _ _ _ _ (mem x hx) (mem y hy)),map_sub]
      · intro x u hx
        dsimp only
        rw [← eq _ _ (mul _ _ (mem x hx) u 0),zero_mul,add_zero,map_mul]
      funext x y
      apply propext
      constructor
      · intro h
        exact ⟨(red x).mp ⟨_,h⟩,eq _ _ h⟩
      rintro ⟨hx,hy⟩
      have k : K 0 (f x-y) := (nil _).mpr (by rw [map_sub,hy,sub_self])
      simpa using sub _ _ _ _ (mem x hx) k
    rintro ⟨s,⟨ha,hm⟩,rfl⟩
    have z : s 0 = 0 := by simpa using hm 0 0 (map_zero _)
    refine ⟨?_,?_,?_,?_⟩
    · intro x
      exact ⟨fun ⟨_,e,_⟩ => e,fun h => ⟨_,h,(onto (s x)).choose_spec⟩⟩
    · intro y
      simp [graph,z]
    · rintro x y a b ⟨hx,hy⟩ ⟨ha',hb⟩
      exact ⟨by rw [map_sub,hx,ha',sub_self],by rw [map_sub,hy,hb,ha _ _ hx ha']⟩
    · rintro x y ⟨hx,hy⟩ u v
      exact ⟨by rw [map_mul,hx,mul_zero],by rw [map_add,map_mul,map_mul,hy,hx,mul_zero,
        add_zero,hm _ _ hx]⟩
  refine ⟨criterion,?_⟩
  intro D leib
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y _ _
    dsimp only
    rw [map_sub,map_sub]
  · intro x u hx
    dsimp only
    rw [leib,map_add,map_mul,map_mul,hx,zero_mul,add_zero]
  intro L P hl hp
  constructor
  · rintro ⟨s,t,l,p,_,_,h⟩
    refine ⟨s,t,l,p,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := onto (s x)
    have eq := ((h x y).mp ⟨hx,hy⟩).2
    rw [map_add,hy] at eq
    rw [← eq,add_sub_cancel_left]
  rintro ⟨s,t,l,p,h⟩
  refine ⟨s,t,l,p,(criterion _).mpr ⟨s,hl _ l,rfl⟩,
    (criterion _).mpr ⟨t,hp _ p,rfl⟩,?_⟩
  intro x y
  by_cases hx : π x = 0
  · unfold graph
    simp only [hx,true_and,map_add,h x hx]
    constructor
    · intro e
      rw [e]
      abel
    intro e
    apply add_right_cancel (b := t x-s x)
    rw [e]
    abel
  simp [graph,hx]
