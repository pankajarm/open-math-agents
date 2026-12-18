import OMAStatements.S_mo_316305
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H hfin hcl hcurve
    hP hQ hdeg hH hrank
  apply hfin
  have hinj : Function.Injective pull := by
    intro a b hab
    apply hP
    intro t
    rw [← hQ, ← hQ, hab]
  have hsurj : Function.Surjective pull :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
  obtain ⟨a, rfl⟩ := hsurj H
  intro y
  by_contra hy
  obtain ⟨D, hD, hDs⟩ := hcurve _ (hcl y) hy
  have h1 := hdeg a D hD y (fun x hx => hDs hx)
  have h2 := hH D hD
  rw [h1] at h2
  exact lt_irrefl _ h2
