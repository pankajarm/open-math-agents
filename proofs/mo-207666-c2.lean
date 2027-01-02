import OMAStatements.S_mo_207666_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_207666_c2

theorem OMA.solution : type_of% @OMA.S_mo_207666_c2.main := by
  intro K _ a b ha hb h5 e
  let enc := fun i : Fin 5 => (e i).val
  have pow : ∀ i, enc i ^ 5 = 1 := fun i => (e i).property
  have inj : Function.Injective enc := fun _ _ h => e.injective (Subtype.ext h)
  have lift : ∀ x c : K, c ≠ 0 → x^5 = c^5 → ∃ i, c * enc i = x := by
    intro x c hc eq
    have er : (x/c)^5 = 1 := by rw [div_pow,eq,div_self (pow_ne_zero _ hc)]
    obtain ⟨i,hi⟩ := e.surjective ⟨_,er⟩
    refine ⟨i,?_⟩
    change c * (e i).val = x
    rw [hi]
    exact mul_div_cancel₀ x hc
  have red : ∀ x : K, x^5 = 0 ↔ x = 0 := by intro x; simp
  let f : (Fin 5 × Fin 5) → fiber (a^5) (b^5) := fun i =>
    ⟨(a*enc i.1,b*enc i.2), by simp [mul_pow,pow]⟩
  let g : Fin 5 → fiber (0:K) (b^5) := fun i =>
    ⟨(0,b*enc i), by simp [mul_pow,pow]⟩
  refine ⟨⟨Equiv.ofBijective f ⟨?_,?_⟩⟩,⟨Equiv.ofBijective g ⟨?_,?_⟩⟩,red,?_⟩
  · intro i j h
    have eq : (a*enc i.1,b*enc i.2) = (a*enc j.1,b*enc j.2) := congrArg Subtype.val h
    exact Prod.ext (inj (mul_left_cancel₀ ha (congrArg Prod.fst eq)))
      (inj (mul_left_cancel₀ hb (congrArg Prod.snd eq)))
  · intro z
    obtain ⟨i,hi⟩ := lift _ _ ha z.property.1
    obtain ⟨j,hj⟩ := lift _ _ hb z.property.2
    exact ⟨(i,j),Subtype.ext (Prod.ext hi hj)⟩
  · intro i j h
    apply inj
    apply mul_left_cancel₀ hb
    exact congrArg (fun z : fiber (0:K) (b^5) => z.val.2) h
  · intro z
    obtain ⟨i,hi⟩ := lift _ _ hb z.property.2
    exact ⟨i,Subtype.ext (Prod.ext ((red _).mp z.property.1).symm hi)⟩
  · intro p q u v
    have nn : ∀ x c : K, c ≠ 0 → x^5 = c^5 → x ≠ 0 :=
      fun x c hc he z => pow_ne_zero 5 hc (he.symm.trans ((red _).mpr z))
    have x := nn _ _ ha p.property.1
    have y := nn _ _ hb p.property.2
    have z := nn _ _ hb q.property.2
    simp [mul_eq_zero,x,y,z,h5]
