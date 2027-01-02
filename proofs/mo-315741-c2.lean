import OMAStatements.S_mo_315741_c2
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Finsupp

open OMA.S_mo_315741_c2

theorem OMA.solution : type_of% @OMA.S_mo_315741_c2.main := by
  intro plus I Spin ko Pin a M K c twist ha
  have hw (n : ℕ) (q : ℤ) (hq : q - shift plus - n ≤ 7) :
      Function.Bijective (wedges a I (shift plus) n q) :=
    (Finsupp.mapRange.addEquiv (ι := I n) (AddEquiv.ofBijective _ (ha _ hq))).bijective
  have hs (n : ℕ) : ∀ q : ℤ, q - shift plus ≤ 7 → Function.Bijective (c.stage n q) := by
    induction n with
    | zero =>
      intro q hq
      have hb := hw 0 q (by omega)
      constructor
      · intro x y h
        apply (M.bottom q).injective
        apply hb.1
        rw [← c.bot, ← c.bot, h]
      · intro y
        obtain ⟨z,hz⟩ := hb.2 (K.bottom q y)
        refine ⟨(M.bottom q).symm z, (K.bottom q).injective ?_⟩
        rw [c.bot, AddEquiv.apply_symm_apply, hz]
    | succ n ih =>
      intro q hq
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (M.up n q) (M.incl n q) (M.proj n q) (M.down n q)
        (K.up n q) (K.incl n q) (K.proj n q) (K.down n q)
        _ _ _ _ _ (c.u n q) (c.i n q) (c.p n q) (c.d n q)
        (M.left n q) (M.mid n q) (M.right n q) (K.left n q) (K.mid n q) (K.right n q)
        (hw (n+1) (q+1) (by omega)).2 (ih q hq) (hw (n+1) q (by omega))
        (ih (q-1) (by omega)).1
  intro d hd
  let q := d + shift plus
  have hb (n : ℕ) := hs n q (by unfold q; omega)
  have ht : Function.Bijective (c.comp q) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨n,y,rfl⟩ := M.represented q x
      rw [← c.commute] at hx
      obtain ⟨m,h,hm⟩ := K.vanishes n q _ hx
      rw [c.nat] at hm
      have hy := (hb m).1 (hm.trans (map_zero (c.stage m q)).symm)
      rw [← M.stable n m h, hy, map_zero]
    · intro x
      obtain ⟨n,y,rfl⟩ := K.represented q x
      obtain ⟨z,rfl⟩ := (hb n).2 y
      exact ⟨M.toTotal n q z, (c.commute n q z).symm⟩
  let e := (twist d).trans (AddEquiv.ofBijective (c.comp q) ht)
  refine ⟨hb, e, fun _ => rfl, ?_⟩
  intro x
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  · rintro ⟨k,hk⟩
    exact ⟨k, e.injective (by rw [map_nsmul, hk, map_zero])⟩
