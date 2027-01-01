import OMAStatements.S_arxiv_2010_14754_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_arxiv_2010_14754_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14754_c2.main := by
  intro A _ _ X d c P h2 gen leib diff proj
  have one : d 1 = 0 := by simpa only [one_mul,mul_one,h2] using leib 1 1
  have kill : ∀ a, P (d a) = 0 := by
    intro a
    induction gen a with
    | zero => simp
    | one => simp [one]
    | gen x hx =>
      obtain ⟨i,j,hij,rfl⟩ := hx
      rw [diff i j hij, map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨h1,h2'⟩ := Finset.mem_Ioo.mp hk
      rw [map_mul, proj i k h1, proj k j h2']
      cases hc : c k <;> simp
    | add _ _ hx hy => simp [hx,hy]
    | mul _ _ hx hy => simp [leib,hx,hy]
  refine ⟨kill,?_⟩
  have fixed : ∀ x, Build (cut X c) x → d x = 0 ∧ P x = x := by
    intro x hx
    induction hx with
    | zero => simp
    | one => simp [one]
    | gen x hx =>
      obtain ⟨i,j,hij,hi,hj,hx⟩ := hx
      have ex := proj i j hij
      rw [if_pos ⟨hi,hj⟩] at ex
      rcases hx with rfl | ⟨rfl,rfl⟩
      · rw [map_pow P,ex,pow_two,leib,mul_comm (d (X i j)),h2]
        exact ⟨rfl,rfl⟩
      · refine ⟨?_,ex⟩
        rw [diff i _ hij]
        exact Finset.sum_eq_zero (fun k hk => by
          obtain ⟨h1,h2'⟩ := Finset.mem_Ioo.mp hk
          omega)
    | add _ _ hx hy => simp [hx,hy]
    | mul _ _ hx hy => simp [leib,hx,hy]
  intro x hx
  obtain ⟨h1,hp⟩ := fixed x hx
  refine ⟨h1,hp,?_⟩
  intro hn n he
  obtain ⟨a,ha⟩ := he
  have h := kill a
  rw [ha,map_pow,hp] at h
  exact pow_ne_zero n hn h
