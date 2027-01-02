import OMAStatements.S_mo_325459_c2
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Data.ZMod.Basic

theorem OMA.solution : type_of% @OMA.S_mo_325459_c2.main := by
  intro b G _ a h euler ha hex hs
  refine ⟨by omega, ?_⟩
  let u : ZMod 5 →+ G := ZMod.lift 5 ⟨a, (ha _).2 (by simp)⟩
  have uc (n : ℤ) : u n = a n := ZMod.lift_coe _ _ _
  have ui : Function.Injective u := by
    apply (ZMod.lift_injective 5).2
    intro n hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).2 ((ha n).1 hn)
  have hu (z : ZMod 5) : h (u z) = 0 := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact (hex _).2 ⟨n, (uc n).symm⟩
  let s := h.splittingOfFunOnFintypeSurjective hs
  have hs' (x) : h (s x) = x := h.leftInverse_splittingOfFunOnFintypeSurjective hs x
  let F : (ZMod 5 × (Fin b → ℤ)) →+ G := u.coprod s.toAddMonoidHom
  have proj (x) : h (F x) = x.2 := by
    change h (u x.1 + s x.2) = _
    rw [map_add, hu, hs', zero_add]
  have inj : Function.Injective F := by
    rintro ⟨z,v⟩ ⟨w,t⟩ he
    have vt : v = t := (proj _).symm.trans ((congrArg h he).trans (proj _))
    subst t
    change u z + s v = u w + s v at he
    exact Prod.ext (ui (add_right_cancel he)) rfl
  have sur : Function.Surjective F := by
    intro x
    obtain ⟨n, hn⟩ := (hex (x - s (h x))).1 (by rw [map_sub, hs', sub_self])
    refine ⟨(n, h x), ?_⟩
    change u (n : ZMod 5) + s (h x) = x
    rw [uc, hn, sub_add_cancel]
  refine ⟨AddEquiv.ofBijective F ⟨inj, sur⟩, ?_, fun z v => proj (z,v)⟩
  intro n
  change u (n : ZMod 5) + s 0 = a n
  rw [uc, map_zero, add_zero]
