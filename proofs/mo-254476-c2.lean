import OMAStatements.S_mo_254476_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_254476_c2

private theorem descend (m : ℕ) (a b c d : ℕ)
    (hc : c < a) (hb : b < d) (hm : a-c+(d-b) = m) :
    ∃ n, Resolves a b c d n ∧ n < m := by
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    rcases lt_trichotomy (a+b) (c+d) with h|h|h
    · obtain ⟨s,hs,lt⟩ := ih (a-c+(c+d-(a+b))) (by omega) a (a+b) c (c+d) hc h rfl
      exact ⟨0+s+1,.blow (.done (.inl ⟨h.le,hb.le⟩)) hs,by omega⟩
    · exact ⟨0+0+1,.blow (.done (.inl ⟨h.le,hb.le⟩))
        (.done (.inr ⟨hc.le,h.ge⟩)),by omega⟩
    obtain ⟨r,hr,lt⟩ := ih (a+b-(c+d)+(d-b)) (by omega) (a+b) b (c+d) d h hb rfl
    exact ⟨r+0+1,.blow hr (.done (.inr ⟨hc.le,h.le⟩)),by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_254476_c2.main := by
  intro K _
  refine ⟨?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨n,hn,h⟩ := descend (a+b) a 0 0 b ha hb (by omega)
    exact ⟨n,hn,by omega⟩
  · intro a b c d x y
    refine ⟨?_,?_,?_⟩
    · simp only [pencil,mul_pow,pow_add,Prod.mk.injEq]
      constructor <;> ring
    · simp only [pencil,mul_pow,pow_add,Prod.mk.injEq]
      constructor <;> ring
    intro hx hy
    refine ⟨⟨y/x,by field_simp,?_⟩,⟨x/y,by field_simp,?_⟩⟩
    · intro v hv
      exact (eq_div_iff hx).mpr ((mul_comm v x).trans hv)
    · intro u hu
      exact (eq_div_iff hy).mpr hu
  intro a b c d h
  rcases h with ⟨hac,hbd⟩ | ⟨hca,hdb⟩
  · refine ⟨a,b,0,0,c-a,d-b,.inl ⟨rfl,rfl⟩,?_⟩
    intro x y
    refine ⟨.inl (by simp [pencil]),?_,fun hx hy => mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)⟩
    simp only [pencil,pow_zero,mul_one,Prod.mk.injEq,true_and]
    conv => lhs; rw [← Nat.add_sub_of_le hac,← Nat.add_sub_of_le hbd]
    rw [pow_add,pow_add]
    ring
  · refine ⟨c,d,a-c,b-d,0,0,.inr ⟨rfl,rfl⟩,?_⟩
    intro x y
    refine ⟨.inr (by simp [pencil]),?_,fun hx hy => mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)⟩
    simp only [pencil,pow_zero,mul_one,Prod.mk.injEq,and_true]
    conv => lhs; rw [← Nat.add_sub_of_le hca,← Nat.add_sub_of_le hdb]
    rw [pow_add,pow_add]
    ring
