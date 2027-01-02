import OMAStatements.S_mo_279391_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_279391_c2

private theorem uniqueH (h : Vec) (e : cartan h = ⟨2,2,2,2,2,2,2⟩) :
    h = ⟨34,49,66,96,75,52,27⟩ := by
  cases h
  simp only [cartan, Vec.mk.injEq] at e ⊢
  obtain ⟨_, _, _, _, _, _, _⟩ := e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem cancel {X Y : Type} [Group X] [Group Y] (j : X →* Y) (x y : X) :
    j x = j y ↔ j (x * y⁻¹) = 1 := by
  rw [map_mul, map_inv, mul_inv_eq_one]

theorem OMA.solution : type_of% @OMA.S_mo_279391_c2.main := by
  intro h e
  have hh := uniqueH h e
  have hN : normSq h = 798 := by rw [hh]; decide
  refine ⟨hh, hN, ?_⟩
  intro U V G H _ _ _ _ _ _ _ _ _ p q F z w hp hc kp kq kF tz tq
  have hn : F z ≠ 1 := by
    intro he
    obtain ⟨v,hv⟩ := tz.mp he
    rw [hh] at hv
    have : (49 : ℤ) = 2 * v.b := congrArg Vec.b hv
    omega
  have hz : q (F z) = 1 := tq.mpr ⟨⟨1,1,1,1,1,1,1⟩, e⟩
  have eq := ((kq _).mp hz).resolve_left hn
  have inj : Function.Injective F := by
    intro x y xy
    have h1 := (cancel F x y).mp xy
    rcases (kp _).mp (kF _ h1) with hk | hk
    · exact mul_inv_eq_one.mp hk
    · rw [hk] at h1
      exact (hn h1).elim
  have kernel (x : U) : q (F x) = 1 ↔ p x = 1 := by
    rw [kq, kp, ← eq, ← map_one F, inj.eq_iff, inj.eq_iff]
  refine ⟨eq, inj, ?_, ?_⟩
  · intro y hy
    rcases (kq _).mp hy with rfl | rfl
    · exact ⟨1, ⟨map_one p, map_one F⟩, fun x hx => inj (hx.2.trans (map_one F).symm)⟩
    · exact ⟨z, ⟨(kernel _).mp hz, eq⟩, fun x hx => inj (hx.2.trans eq.symm)⟩
  let j := q.comp F
  have fibers (x y : U) : j x = j y ↔ p x = p y := by
    rw [cancel j, cancel p]
    exact kernel _
  choose t ht using hp.surjective
  have rule (x : U) : j (t (p x)) = j x := (fibers _ _).mpr (ht _)
  let f : V →* H :=
    { toFun := fun y => j (t y)
      map_one' := by rw [← map_one p, rule, map_one]
      map_mul' := by
        intro x y
        rw [← map_mul]
        exact (fibers _ _).mpr (by rw [map_mul, ht, ht, ht]) }
  have cf : Continuous f := by
    apply hp.continuous_iff.mpr
    have de : (f ∘ p) = fun x => q (F x) := funext rule
    rw [de]
    exact hc
  have fi : Function.Injective f := by
    intro x y xy
    exact (ht x).symm.trans (((fibers (t x) (t y)).mp xy).trans (ht y))
  refine ⟨f, cf.isClosedEmbedding fi, rule, ?_⟩
  intro A B r s pull hpull
  have val (a : A) : s (pull f a) = 399 * r a := by
    have he := hpull f rule a
    rw [hN] at he
    norm_num at he
    linarith
  refine ⟨val, ?_, ?_⟩
  · intro a b hab
    apply r.injective
    have h' := congrArg s hab
    rw [val, val] at h'
    linarith
  · intro b
    refine ⟨r.symm (s b / 399), s.injective ?_⟩
    rw [val, r.apply_symm_apply]
    field_simp
