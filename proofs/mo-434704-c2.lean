import OMAStatements.S_mo_434704_c2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Module

open OMA.S_mo_434704_c2

namespace HighestString

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {E F H : Module.End K V}

private lemma generates (hs : Simple E F H) (a : ℕ → V) (ha : a 0 ≠ 0)
    (hf : ∀ i, F (a i) = a (i+1))
    (hh : ∀ i, ∃ c : K, H (a i) = c • a i)
    (he : E (a 0) = 0) (hr : ∀ i, ∃ c : K, E (a (i+1)) = c • a i) :
    Submodule.span K (Set.range a) = ⊤ := by
  let W := Submodule.span K (Set.range a)
  have mem (i : ℕ) : a i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have stable (T : Module.End K V) (h : ∀ i, T (a i) ∈ W) : ∀ x ∈ W, T x ∈ W := by
    have le : W ≤ W.comap T := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    exact fun _ hx => le hx
  have e (i : ℕ) : E (a i) ∈ W := by
    cases i with
    | zero => rw [he]; exact W.zero_mem
    | succ i =>
      obtain ⟨c,h⟩ := hr i
      rw [h]
      exact W.smul_mem _ (mem i)
  have f (i : ℕ) : F (a i) ∈ W := by rw [hf]; exact mem _
  have h (i : ℕ) : H (a i) ∈ W := by
    obtain ⟨c,h⟩ := hh i
    rw [h]
    exact W.smul_mem _ (mem i)
  rcases hs W (stable E e) (stable F f) (stable H h) with bot|top
  · exact False.elim (ha (by simpa [bot] using mem 0))
  · exact top

end HighestString

open HighestString

theorem OMA.solution : type_of% @OMA.S_mo_434704_c2.main := by
  intro K V _ _ _ p _ m E F H v hp hm hs nil ef hf hv ev hhv
  let a (i : ℕ) := (F^i) v
  have az : a 0 = v := by simp [a]
  have af (i : ℕ) : F (a i) = a (i+1) := by simp [a,pow_succ']
  have ah (i : ℕ) : H (a i) = ((m : K) - 2 * (i : K)) • a i := by
    induction i with
    | zero => simpa [az] using hhv
    | succ i ih =>
      rw [← af,hf,ih,map_smul,Nat.cast_succ]
      module
  have ae (i : ℕ) : E (a (i+1)) = (((i : K)+1)*((m : K)-i)) • a i := by
    induction i with
    | zero => rw [← af,ef,az,ev,hhv]; simp
    | succ i ih =>
      rw [← af (i+1),ef,ih,map_smul,af,ah,Nat.cast_succ]
      module
  have endstring : a (m+1) = 0 := by
    by_contra nz
    have top : Submodule.span K (Set.range fun i : ℕ => a (m+1+i)) = ⊤ :=
      generates hs _ nz (fun i => af _) (fun i => ⟨_,ah _⟩)
        (by simpa using ae m) (fun i => ⟨_,ae _⟩)
    have le : ⊤ ≤ LinearMap.range F := by
      rw [← top]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨a (m+i),by change F (a (m+i)) = a (m+1+i); rw [af,show m+1+i = m+i+1 by omega]⟩
    have sur (i : ℕ) : ∀ x, ∃ z, (F ^ i) z = x := by
      induction i with
      | zero => exact fun x => ⟨x,by simp⟩
      | succ i ih =>
        intro x
        obtain ⟨y,hy⟩ := le (show x ∈ (⊤ : Submodule K V) from trivial)
        obtain ⟨z,hz⟩ := ih y
        exact ⟨z,by rw [pow_succ',Module.End.mul_apply,hz,hy]⟩
    obtain ⟨z,hz⟩ := sur p v
    exact hv (by rw [← hz,nil]; rfl)
  have injcast : (Set.Iio p).InjOn ((↑) : ℕ → K) := CharP.natCast_injOn_Iio K p
  have nz (k : ℕ) (h : 0 < k) (u : k < p) : (k : K) ≠ 0 := by
    intro hz
    exact h.ne' (injcast u (show 0 < p by omega) (hz.trans Nat.cast_zero.symm))
  have nonzero (i : ℕ) (hi : i ≤ m) : a i ≠ 0 := by
    induction i with
    | zero => rwa [az]
    | succ i ih =>
      intro h
      have ne : (m : K) - i ≠ 0 := sub_ne_zero.mpr fun e =>
        (show m ≠ i by omega) (injcast hm (show i < p by omega) e)
      have nz' : (i : K) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact nz _ (by omega) (by omega)
      exact smul_ne_zero (mul_ne_zero nz' ne) (ih (by omega)) ((ae i).symm.trans (by rw [h,map_zero]))
  let wt (i : Fin (m+1)) := (m : K) - 2 * (i.val : K)
  have inj : Function.Injective wt := by
    intro i j e
    have two : (2 : K) ≠ 0 := by simpa using nz 2 (by decide) hp
    exact Fin.ext (injcast (show i.val < p by omega) (show j.val < p by omega)
      (mul_left_cancel₀ two (sub_right_inj.mp e)))
  let b (i : Fin (m+1)) := a i.val
  have ind : LinearIndependent K b := H.eigenvectors_linearIndependent' wt inj b
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (ah i.val),nonzero _ (Nat.le_of_lt_succ i.isLt)⟩)
  have span : ⊤ ≤ Submodule.span K (Set.range b) := by
    have gen := generates hs a (az.symm ▸ hv) af (fun i => ⟨_,ah i⟩)
      (az.symm ▸ ev) (fun i => ⟨_,ae i⟩)
    rw [← gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i < m+1
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    have h : a i = 0 := by
      change (F^i) v = 0
      rw [hk,Nat.add_comm,pow_add,Module.End.mul_apply,show (F^(m+1)) v = 0 from endstring,map_zero]
    rw [h]
    exact Submodule.zero_mem _
  refine ⟨endstring,inj,Module.Basis.mk ind span,fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact ⟨rfl,ah _⟩
