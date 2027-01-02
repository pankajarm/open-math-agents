import OMAStatements.S_mo_397104_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.NormNum

open OMA.S_mo_397104_c2
variable {K : Type} [Field K] [CharZero K]

private lemma noPole {f : ℤ → K} (hf : regular (D f)) : regular f := by
  intro i hi
  have h := hf (i-1) (by omega)
  rw [D,sub_add_cancel] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hi.ne)

private lemma integrate {j : ℕ} {v : ℤ → K} (hv : forms j v) (hz : v (-1) = 0) :
    ∃ f : ℤ → K, functions j f ∧ D f = v := by
  let f := fun i : ℤ => v (i-1) / (i:K)
  have hD : D f = v := by
    funext i
    rw [D]
    by_cases hi : i+1 = 0
    · rw [hi, Int.cast_zero,zero_mul, show i = -1 by omega,hz]
    · have h : ((i+1:ℤ):K) ≠ 0 := by exact_mod_cast hi
      unfold f
      rw [add_sub_cancel_right,mul_div_cancel₀ _ h]
  refine ⟨f,⟨?_,fun hj => hD.trans (hv.2 hj)⟩,hD⟩
  obtain ⟨N,hN⟩ := hv.1
  refine ⟨N+1, fun i hi => ?_⟩
  unfold f
  rw [hN (i-1) (by omega),zero_div]

omit [CharZero K] in
private lemma zeroForm (j : ℕ) : forms j (0 : ℤ → K) :=
  ⟨⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_397104_c2.main := by
  intro K _ _ j
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f
    constructor
    · intro h i hi
      have e := congrFun h (i-1)
      rw [D,sub_add_cancel,Pi.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hi)
    · intro h
      funext i
      rw [D,Pi.zero_apply]
      by_cases hi : i+1 = 0
      · rw [hi,Int.cast_zero,zero_mul]
      · rw [h (i+1) hi,mul_zero]
  · intro ω hω hr
    obtain ⟨f,hf,he⟩ := integrate hω (hr (-1) (by decide))
    exact ⟨f,hf,noPole (he.symm ▸ hr),he⟩
  · intro ω h _ hr hh
    constructor
    · intro he
      have hd := sub_eq_zero.mp he
      exact ⟨h,hh,noPole (hd.symm ▸ hr),Prod.ext hd rfl⟩
    · rintro ⟨f,_,_,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact sub_self _
  · intro v hv
    constructor
    · intro hz
      obtain ⟨f,hf,he⟩ := integrate hv hz
      exact ⟨0,f,zeroForm j,fun _ _ => rfl,hf,by rw [he,sub_zero]⟩
    · rintro ⟨ω,h,_,hr,_,rfl⟩
      rw [Pi.sub_apply,hr (-1) (by decide),sub_zero,D,neg_add_cancel,Int.cast_zero,zero_mul]
  · intro c
    constructor
    · rintro ⟨v,hv,rfl⟩
      rcases Nat.eq_zero_or_pos j with h|h
      · exact Or.inr (congrFun (hv.2 h) (-1))
      · exact Or.inl h
    · rintro (h|rfl)
      · refine ⟨fun i => if i = -1 then c else 0,⟨⟨1,?_⟩,fun hj => (h.ne' hj).elim⟩,
          if_pos rfl⟩
        intro i hi
        exact if_neg (by omega)
      · exact ⟨0,zeroForm j,rfl⟩
