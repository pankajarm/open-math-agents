import OMAStatements.S_mo_212951_c2
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic

open OMA.S_mo_212951_c2

open TrivSqZeroExt

private lemma simplex_eq {R : Type} [Monoid R] {Z : R → Prop} {n : ℕ}
    (s t : Simplex R Z n) (e : s.f = t.f) : s = t := by
  cases s
  cases t
  cases e
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_212951_c2.main := by
  intro R _ _ d hd
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro i j x y hx hy
    constructor
    · intro h
      rw [fst_mul]
      by_cases hi : i = 0
      · rw [hy.1 (by omega), mul_zero]
      · rw [hx.1 hi, zero_mul]
    · intro h
      rw [snd_mul]
      by_cases hi : i = 0
      · rw [hy.2 (by omega), hx.2 (by omega)]
        simp
      by_cases hj : j = 0
      · rw [hx.2 (by omega), hy.2 (by omega)]
        simp
      rw [hx.1 hi, hy.1 hj]
      simp
  · intro i hi x hx
    exact TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2 (by omega))
  · intro h
    let x : {x : A R // degree d (-(d : ℤ)) x} :=
      ⟨inr 1, fun _ => rfl, fun hn => False.elim (hn rfl)⟩
    let z : {x : A R // degree d (-(d : ℤ)) x} :=
      ⟨0, fun _ => rfl, fun _ => rfl⟩
    have eq : (1 : R) = 0 := congrArg (fun t => t.val.snd) (show x = z from h rfl)
    exact one_ne_zero eq
  · intro n
    constructor
    · intro s t h
      apply simplex_eq
      funext i j l
      apply TrivSqZeroExt.ext
      · exact congrArg (fun u : Tgt R n => u.f i j l) h
      · rw [(s.good i j l).2 (by omega), (t.good i j l).2 (by omega)]
    · intro s
      let t : Src R d n :=
        { f := fun i j h => inl (s.f i j h)
          good := fun _ _ _ => ⟨fun hn => False.elim (hn rfl), fun _ => rfl⟩
          unit := fun i => by rw [s.unit, inl_one]
          comp := fun i j k h l => by rw [s.comp i j k h l, inl_mul] }
      exact ⟨t, rfl⟩
