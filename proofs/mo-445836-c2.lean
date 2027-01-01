import OMAStatements.S_mo_445836_c2
import Mathlib.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Algebra.Group.Prod

theorem OMA.solution : type_of% @OMA.S_mo_445836_c2.main := by
  constructor
  · intro a b u v ne lo hi
    constructor
    · intro h
      by_contra bad
      have h' : (b : ℚ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
      linarith
    · intro h
      have h' : (a : ℚ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
      linarith
  intro r m F P _ _ q j qs kill js A _ incl p hi hp hex
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := js x
    obtain ⟨w,rfl⟩ := qs y
    have h := kill (fun i k => if k = 0 then w i else 0)
    have eq : q w = 0 := by simpa using h
    rw [eq,map_zero]
  obtain ⟨g,hg⟩ := hp 1
  let sec : ℤ →+ A := {
    toFun := fun n => n • g
    map_zero' := zero_zsmul _
    map_add' := fun a b => add_zsmul g a b }
  have hs (n) : p (sec n) = n := by
    change p (n • g) = _
    rw [map_zsmul,hg]
    simp
  let f := incl.coprod sec
  have proj (a n) : p (f (a,n)) = n := by
    change p (incl a + sec n) = n
    rw [map_add, (hex _).2 ⟨a,rfl⟩, hs, zero_add]
  have fi : Function.Injective f := by
    rintro ⟨a,n⟩ ⟨b,l⟩ h
    have nl := (proj a n).symm.trans ((congrArg p h).trans (proj b l))
    subst l
    exact Prod.ext (hi (add_right_cancel (show incl a + sec n = incl b + sec n from h))) rfl
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨a,ha⟩ := (hex (x - sec (p x))).1 (by rw [map_sub, hs, sub_self])
    exact ⟨(a,p x), show incl a + sec (p x) = x by rw [ha,sub_add_cancel]⟩
  refine ⟨AddEquiv.ofBijective f ⟨fi,fs⟩, ?_, proj⟩
  intro a
  change incl a + sec 0 = incl a
  rw [map_zero,add_zero]
