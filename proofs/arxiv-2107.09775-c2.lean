import OMAStatements.S_arxiv_2107_09775_c2
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2107_09775_c2

open Finset

private theorem left (g : G) : ψ (φ g) = g := by
  have h (j) : (ψ.comp φ) (FreeGroup.of j) = FreeGroup.of j := by
    cases j <;> simp [φ,ψ,a,b]
  exact (FreeGroup.lift_unique (ψ.comp φ) h (x := g)).trans (FreeGroup.lift_of_apply g)

private theorem right (g : G) : φ (ψ g) = g := by
  have h (j) : (φ.comp ψ) (FreeGroup.of j) = FreeGroup.of j := by
    cases j <;> simp [φ,ψ,a,b]
  exact (FreeGroup.lift_unique (φ.comp ψ) h (x := g)).trans (FreeGroup.lift_of_apply g)

private theorem transfer (s t : Finset G) (f : G → G) (hinj : Function.Injective f)
    (sub : ∀ x ∈ s, f x ∈ t) (z : Chain) (v : G → ℝ)
    (lo : ∀ g, (z g).1^2+(z g).2^2 ≤ (v (f g))^2) :
    energy z s ≤ ∑ g ∈ t, (v g)^2 := by
  classical
  have incl : s.image f ⊆ t := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact sub g hg
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg incl
    (fun g _ _ => sq_nonneg (v g)))
  rw [sum_image hinj.injOn]
  exact sum_le_sum (fun g _ => lo g)

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09775_c2.main := by
  classical
  refine ⟨fun g => ⟨left g,right g⟩,?_⟩
  intro z pos s
  let f := fun g => φ (φ g)
  let k := fun g => f g * a
  let t := s.image f ∪ s.image k
  let w := push (push z)
  have inj : Function.Injective φ := Function.LeftInverse.injective left
  have fi : Function.Injective f := inj.comp inj
  have ki : Function.Injective k := fun _ _ e => fi (mul_right_cancel e)
  have both (g) : (z g).1^2 + (z g).2^2 ≤ ((z g).1 + (z g).2)^2 := by
    nlinarith only [mul_nonneg (pos g).1 (pos g).2]
  have first : energy z s ≤ ∑ g ∈ t, (w g).1^2 := by
    apply transfer s t f fi (fun x hx => mem_union_left _ (mem_image_of_mem _ hx)) z
      (fun g => (w g).1)
    intro g
    simp only [w,f,push,left]
    apply le_trans (both g)
    rw [sq,sq]
    apply mul_self_le_mul_self (add_nonneg (pos g).1 (pos g).2)
    exact le_add_of_nonneg_right (pos _).1
  have second : energy z s ≤ ∑ g ∈ t, (w g).2^2 := by
    apply transfer s t k ki (fun x hx => mem_union_right _ (mem_image_of_mem _ hx)) z
      (fun g => (w g).2)
    intro g
    simpa only [w,k,f,push,mul_inv_cancel_right,left] using both g
  refine ⟨t,?_⟩
  change 2 * energy z s ≤ energy w t
  unfold energy at *
  rw [sum_add_distrib (s := t)]
  linarith only [first,second]
