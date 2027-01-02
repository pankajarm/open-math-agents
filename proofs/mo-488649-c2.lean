import OMAStatements.S_mo_488649_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_488649_c2

theorem OMA.solution : type_of% @OMA.S_mo_488649_c2.main := by
  intro A B g e
  -- Kill successive leading terms of a cycle of the comparison cone.
  have improve (n : ℕ) (x : A.V (n+2)) (y : B.V (n+1))
      (dx : A.d (n+2) x = 0) (fy : g.f (n+2) x = B.d (n+1) y) (p : ℕ) :
      ∃ (u : A.V (n+1)) (v : B.V n), x - A.d (n+1) u ∈ A.F (n+2) p ∧
        y - g.f (n+1) u - B.d n v ∈ B.F (n+1) p := by
    induction p with
    | zero => exact ⟨0,0,by rw [A.start]; exact Submodule.mem_top,
        by rw [B.start]; exact Submodule.mem_top⟩
    | succ p ih =>
      obtain ⟨u,v,hx,hy⟩ := ih
      have hs : A.d (n+2) (x - A.d (n+1) u) ∈ A.F (n+3) (p+1) := by
        rw [map_sub, dx, A.sq, sub_zero]
        exact Submodule.zero_mem _
      have hs' : g.f (n+2) (x - A.d (n+1) u) -
          B.d (n+1) (y - g.f (n+1) u - B.d n v) ∈ B.F (n+2) (p+1) := by
        rw [map_sub, fy, g.square, map_sub, map_sub, B.sq, sub_zero, sub_self]
        exact Submodule.zero_mem _
      obtain ⟨a,ha,ha'⟩ := (e (n+1) p).1 _ hx hs _ hy hs'
      have hm := (B.F (n+1) p).sub_mem hy (g.stable _ _ _ ha)
      have hd : B.d (n+1) (y - g.f (n+1) u - B.d n v - g.f (n+1) a) ∈
          B.F (n+2) (p+1) := by
        have h := g.stable _ _ _ ha'
        rw [map_sub, map_sub, g.square, g.square, fy] at h
        rw [map_sub, map_sub, map_sub, B.sq, sub_zero]
        exact h
      obtain ⟨b,_,hb,c,_,hc⟩ := (e n p).2 _ hm hd
      refine ⟨u + a + b, v + c, ?_, ?_⟩
      · rw [map_add,map_add,← sub_sub,← sub_sub]
        exact (A.F _ _).sub_mem ha' hb
      · rw [map_add,map_add,map_add]
        convert hc using 1
        abel
  have cone (n : ℕ) (x : A.V (n+2)) (y : B.V (n+1))
      (dx : A.d (n+2) x = 0) (fy : g.f (n+2) x = B.d (n+1) y) :
      ∃ (u : A.V (n+1)) (v : B.V n), x = A.d (n+1) u ∧
        y = g.f (n+1) u + B.d n v := by
    obtain ⟨u,v,hx,hy⟩ := improve n x y dx fy (n+2)
    have hy' := B.dec (n+1) (Nat.le_succ (n+1)) hy
    rw [A.stop,Submodule.mem_bot,sub_eq_zero] at hx
    rw [B.stop,Submodule.mem_bot,sub_eq_zero] at hy'
    exact ⟨u,v,hx,sub_eq_iff_eq_add'.mp hy'⟩
  intro n
  constructor
  · intro x dx
    constructor
    · rintro ⟨y,fy⟩
      cases n with
      | succ m =>
        obtain ⟨u,_,hu,_⟩ := cone m x y dx fy
        exact ⟨u,hu⟩
      | zero =>
        obtain ⟨u,_,h⟩ := (e 0 0).1 x (by rw [A.start]; exact Submodule.mem_top)
          (by rw [dx]; exact Submodule.zero_mem _) y (by rw [B.start]; exact Submodule.mem_top)
          (by rw [fy, sub_self]; exact Submodule.zero_mem _)
        rw [A.stop, Submodule.mem_bot, sub_eq_zero] at h
        exact ⟨u,h⟩
    · rintro ⟨u,rfl⟩
      exact ⟨g.f n u, g.square _ _⟩
  · intro y dy
    obtain ⟨u,v,hx,hy⟩ := cone n 0 y (map_zero _) (by rw [map_zero,dy])
    exact ⟨u,hx.symm,v,hy⟩
