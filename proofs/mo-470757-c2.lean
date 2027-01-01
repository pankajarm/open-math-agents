import OMAStatements.S_mo_470757_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_470757_c2

private theorem cover (x y P Q R : ℂ) : incidence x y P Q R ↔ charts x y P Q R := by
  constructor
  · rintro ⟨h,hp,e⟩
    rcases h with hx|hy
    · have p : P = -(y/x)*Q := by
        field_simp
        linear_combination e
      refine ⟨x,y/x,Q,hx,?_, Or.inl ⟨rfl,by field_simp,p,rfl⟩⟩
      by_cases hq : Q = 0
      · simp [hq] at p
        simp [p,hq] at hp
        exact Or.inr hp
      exact Or.inl hq
    · have q : Q = x/y*(-P) := by
        field_simp
        linear_combination e
      refine ⟨y,x/y,-P,hy,?_, Or.inr ⟨by field_simp,rfl,by simp,q⟩⟩
      by_cases hz : P = 0
      · simp [hz] at q
        simp [hz,q] at hp
        exact Or.inr hp
      exact Or.inl (neg_ne_zero.mpr hz)
  · rintro ⟨d,s,t,hd,hn,(⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)⟩
    · exact ⟨Or.inl hd, Or.inr hn, by ring⟩
    · exact ⟨Or.inr hd, hn.imp neg_ne_zero.mpr Or.inr, by ring⟩

private theorem hzero (a : ℤ) (b : ℕ) :
    nonzeroH0 a b ↔ 0 ≤ a + b := by
  constructor
  · rintro ⟨f,_,l,r,k,i,hi⟩
    have h1 : ¬i < 0 := fun h => hi (l k i h)
    have h2 : ¬a+k.val < i := fun h => hi (r k i h)
    omega
  · intro h
    let f : Laurent b := fun k i => if k.val = b ∧ i = 0 then 1 else 0
    refine ⟨f,⟨0,?_⟩,?_,?_,⟨b, by omega⟩,0,?_⟩
    · intro k i hi
      exact if_neg (by omega)
    · intro k i hi
      exact if_neg (by omega)
    · intro k i hi
      exact if_neg (by omega)
    · simp [f]

private theorem hone (a : ℤ) (b : ℕ) : zeroH1 a b ↔ -1 ≤ a := by
  constructor
  · intro h
    let f : Laurent b := fun _ i => if i = -1 then 1 else 0
    have hf : finite f := by
      refine ⟨1,?_⟩
      intro k i hi
      exact if_neg (by omega)
    obtain ⟨u,v,_,_,l,r,e⟩ := h f hf
    by_contra hh
    have w := e 0 (-1)
    rw [l 0 (-1) (by decide),r 0 (-1) (by simp; omega)] at w
    simp [f] at w
  · intro ha f hf
    obtain ⟨N,hN⟩ := hf
    refine ⟨(fun k i => if i < 0 then 0 else f k i),
      (fun k i => if i < 0 then -f k i else 0),⟨N,?_⟩,⟨N,?_⟩,?_,?_,?_⟩
    · intro k i hi
      simp [hN k i hi]
    · intro k i hi
      simp [hN k i hi]
    · intro k i hi
      exact if_pos hi
    · intro k i hi
      exact if_neg (by omega)
    · intro k i
      by_cases h : i < 0 <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_470757_c2.main := by
  refine ⟨cover,?_,?_⟩
  · intro s t hs
    exact ⟨neg_mul s t, by field_simp⟩
  · intro a b
    refine ⟨?_, hzero a b, hone a b, ?_⟩
    · intro s t z hs k j
      rw [zpow_sub₀ hs,zpow_add₀ hs,zpow_natCast,zpow_natCast,inv_pow,mul_pow,div_eq_mul_inv]
      ring
    · rw [hzero,hone]
      omega
