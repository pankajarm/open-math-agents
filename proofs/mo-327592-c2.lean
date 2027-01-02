import OMAStatements.S_mo_327592_c2
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_327592_c2 Finset

variable {R W : Type} [Ring R] [AddCommGroup W] [Module R W] [DecidableEq W] [Fintype R]

private theorem enlarge_iff (S : Finset W) (x y : W) :
    y ∈ enlarge R S x ↔ ∃ u ∈ S, ∃ a : R, y = u + a • x := by
  unfold enlarge
  rw [mem_image]
  constructor
  · rintro ⟨⟨u,a⟩,hm,rfl⟩
    exact ⟨u,(mem_product.mp hm).1,a,rfl⟩
  · rintro ⟨u,hu,a,rfl⟩
    exact ⟨(u,a),mem_product.mpr ⟨hu,mem_univ _⟩,rfl⟩

private theorem increases (S : Finset W) (x : W) : S ⊆ enlarge R S x := by
  intro y hy
  exact (enlarge_iff _ _ _).mpr ⟨y,hy,0,by simp⟩

private theorem still_closed {S : Finset W} (hs : closed R S) (x : W) :
    closed R (enlarge R S x) := by
  refine ⟨increases S x hs.1,?_,?_⟩
  · intro u hu v hv
    obtain ⟨s,h1,a,rfl⟩ := (enlarge_iff _ _ _).mp hu
    obtain ⟨t,h2,b,rfl⟩ := (enlarge_iff _ _ _).mp hv
    apply (enlarge_iff _ _ _).mpr
    exact ⟨s+t,hs.2.1 _ h1 _ h2,a+b,by rw [add_smul,add_add_add_comm]⟩
  · intro r v hv
    obtain ⟨s,h1,a,rfl⟩ := (enlarge_iff _ _ _).mp hv
    apply (enlarge_iff _ _ _).mpr
    exact ⟨r • s,hs.2.2 _ _ h1,r*a,by rw [smul_add,mul_smul]⟩

private theorem scan (S B : Finset W) (xs : List W) (hs : closed R S)
    (hb : S ∩ B ⊆ {0}) :
    let K := run R B S xs
    closed R K ∧ S ⊆ K ∧ K ∩ B ⊆ {0} ∧
      ∀ T : Finset W, closed R T → K ⊆ T → T ∩ B ⊆ {0} →
        ∀ x ∈ xs, x ∈ T → x ∈ K := by
  induction xs generalizing S with
  | nil => exact ⟨hs,Subset.rfl,hb,by simp⟩
  | cons x xs ih =>
    let D := step R B S x
    have props : closed R D ∧ S ⊆ D ∧ D ∩ B ⊆ {0} := by
      unfold D step
      split
      · exact ⟨still_closed hs x,increases S x,by assumption⟩
      · exact ⟨hs,Subset.rfl,hb⟩
    obtain ⟨h1,h2,h3,h4⟩ := ih D props.1 props.2.2
    refine ⟨h1,Subset.trans props.2.1 h2,h3,?_⟩
    intro T ht hk htB y hy hyT
    rcases List.mem_cons.mp hy with rfl | hy
    · have hsafe : enlarge R S y ∩ B ⊆ {0} := by
        intro z hz
        obtain ⟨hz,hzB⟩ := mem_inter.mp hz
        obtain ⟨u,hu,a,rfl⟩ := (enlarge_iff _ _ _).mp hz
        apply htB
        exact mem_inter.mpr ⟨ht.2.1 _ (hk (h2 (props.2.1 hu))) _ (ht.2.2 _ _ hyT),hzB⟩
      apply h2
      unfold D step
      rw [if_pos hsafe]
      exact (enlarge_iff _ _ _).mpr ⟨0,hs.1,1,by simp⟩
    · exact h4 T ht hk htB y hy hyT

theorem OMA.solution : type_of% @OMA.S_mo_327592_c2.main := by
  intro R W _ _ _ _ _ X B xs hx hb hall
  obtain ⟨h1,h2,h3,h4⟩ := scan X B xs hx hb
  refine ⟨h1,h2,h3,?_⟩
  intro T ht hk htB
  exact Subset.antisymm (fun {y} hy => h4 T ht hk htB y (hall y) hy) hk
