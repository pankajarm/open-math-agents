import OMAStatements.S_mo_423233_c2
import Mathlib.Topology.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open OMA.S_mo_423233_c2

theorem OMA.solution : type_of% @OMA.S_mo_423233_c2.main := by
  intro I X _ _ A B R S K _ _ _ _ _ U ev f g l r L D t inj left right powers T up down
  have desc (n : ℕ) (b : ∀ i, B i) (h : glues L D T n b) :
      ∃ (m : ℕ) (a : ∀ i, A i), 0 < m ∧ glues l r t (n*m) a ∧
        ∀ i, f i (a i) = b i ^ m := by
    obtain ⟨e,he⟩ := Classical.axiomOfChoice (fun i => powers i (b i))
    let m := ∏ i, e i
    have hm : 0 < m := Finset.prod_pos (fun i _ => (he i).1)
    have each (i : I) : ∃ a, f i a = b i^m := by
      obtain ⟨u,hu⟩ := (he i).2
      obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ i)
      refine ⟨u^d,?_⟩
      unfold m
      rw [hd,map_pow,hu,pow_mul]
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice each
    refine ⟨m,a,hm,?_,ha⟩
    intro i j
    apply inj i j
    rw [left,map_mul,map_pow,right,ha,ha,map_pow,map_pow,h i j,mul_pow,pow_mul]
  have eq : down = up := by
    apply Set.ext
    intro W
    constructor
    · rintro ⟨n,a,hn,ha,rfl⟩
      refine ⟨n,fun i => f i (a i),hn,?_,rfl⟩
      intro i j
      have z := congrArg (g i j) (ha i j)
      rw [left,map_mul,map_pow,right] at z
      exact z
    · rintro ⟨n,b,hn,hb,rfl⟩
      obtain ⟨m,a,hm,glue,ha⟩ := desc n b hb
      refine ⟨n*m,a,Nat.mul_pos hn hm,glue,?_⟩
      apply Set.ext
      intro x
      simp only [Set.mem_setOf_eq,RingHom.comp_apply,ha,map_pow]
      constructor
      · rintro ⟨i,h,ne⟩
        exact ⟨i,h,pow_ne_zero _ ne⟩
      · rintro ⟨i,h,ne⟩
        refine ⟨i,h,?_⟩
        intro z
        exact ne (by rw [z,zero_pow hm.ne'])
  exact ⟨desc,eq,by rw [eq]⟩
