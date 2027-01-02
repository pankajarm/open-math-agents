import OMAStatements.S_mo_405522_c2
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open OMA.S_mo_405522_c2

theorem OMA.solution : type_of% @OMA.S_mo_405522_c2.main := by
  intro R P N M _ _ _ _ _ _ _ _ a D T f π i r reg rel nil sur ex split lift τ K
  have commute (x : P) : D (T x) = T (D x) := by
    rw [rel,rel x,map_add,map_smul]
  have noKer (n : ℕ) (x : P) (hn : (T^[n]) x = 0) (h : D x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => exact hn
    | succ n ih =>
      have e : T x = 0 := ih (T x) hn (by rw [commute,h,map_zero])
      rw [rel,e,add_zero] at h
      exact reg _ h
  have inj : Function.Injective D := by
    intro x y h
    obtain ⟨n,hn⟩ := nil (x-y)
    exact sub_eq_zero.mp (noKer n _ hn (by rw [map_sub,h,sub_self]))
  have onto : Function.Surjective τ := by
    intro m
    obtain ⟨x,hx⟩ := sur (i m)
    exact ⟨x,by change r (π x) = m; rw [hx,split]⟩
  have dead (x : P) : τ (D x) = 0 := by
    change r (π (D x)) = 0
    rw [(ex _).mpr ⟨x,rfl⟩,map_zero]
  refine ⟨inj,onto,?_,?_⟩
  · rintro ⟨s,hs⟩
    have kill (n : ℕ) (x : P) (hn : (T^[n]) x = 0) : s (τ x) = 0 := by
      induction n generalizing x with
      | zero =>
        change x = 0 at hn
        rw [hn,map_zero,map_zero]
      | succ n ih =>
        have h : s (τ (D x)) = 0 := by rw [dead,map_zero]
        rw [rel,map_add,map_add,map_smul,map_smul,ih (T x) hn,add_zero] at h
        exact reg _ h
    obtain ⟨m,hm⟩ := exists_ne (0 : M)
    obtain ⟨x,hx⟩ := onto m
    obtain ⟨n,hn⟩ := nil x
    have h := kill n x hn
    rw [hx] at h
    apply hm
    rw [← hs m,h,map_zero]
  have lands (x : K) : ∃ y, D y = f x.val := by
    apply (ex _).mp
    have hx : r (π x.val) = 0 := x.property
    rw [lift,hx,map_zero]
  choose b hb using lands
  let A : K →ₗ[R] P := {
    toFun := b
    map_add' := by
      intro x y
      apply inj
      rw [hb,map_add,hb,hb]
      exact map_add f x.val y.val
    map_smul' := by
      intro t x
      apply inj
      change D (b (t • x)) = D (t • b x)
      rw [hb,map_smul,hb]
      exact map_smul f t x.val }
  let U := LinearMap.codRestrict K D dead
  let g : P →ₗ[R] P := (LinearMap.id : P →ₗ[R] P) - f
  have lands' (x : P) : g x ∈ K := by
    change r (π (x - f x)) = 0
    rw [map_sub,lift,map_sub,split,sub_self]
  let V := LinearMap.codRestrict K g lands'
  refine ⟨U,V,A,K.subtype,?_⟩
  intro x
  apply Subtype.ext
  change D (b x) + (x.val - f x.val) = x.val
  rw [hb]; abel
