import OMAStatements.S_mo_403634_c2
import Mathlib.Algebra.Group.Hom.Basic

theorem OMA.solution : type_of% @OMA.S_mo_403634_c2.main := by
  refine ⟨by decide, ?_⟩
  intro r T Q L S B _ _ _ _ _ q u j p v a b c sq su kq ku kp ne cc compat ha hb
  have pow (n : ℕ) : c ^ n = c ^ (n % 2) := by
    calc
      c ^ n = c ^ (n / 2 * 2 + n % 2) := by congr 1; omega
      _ = c ^ (n % 2) := by
        rw [Nat.mul_comm, pow_add, pow_mul, pow_two, cc, one_pow, one_mul]
  have qab := (kq (a*b)).2 (Or.inr rfl)
  constructor
  · rintro ⟨h,_,fac,_⟩
    have h' := congrArg Prod.snd (fac (a*b))
    change (h (q (a*b))).2 = j (a*b) at h'
    rw [qab, map_one, Prod.snd_one, map_mul, ha, hb, pow] at h'
    by_contra bad
    rw [show Nat.choose r 2 % 2 = 0 by omega, pow_zero, mul_one] at h'
    exact ne h'.symm
  · intro odd
    rw [pow, odd, pow_one] at hb
    let F := u.prod j
    have ker (x : T) : F x = 1 ↔ q x = 1 := by
      change (u x,j x) = ((1 : L), (1 : S)) ↔ _
      rw [Prod.mk.injEq, kq, ku]
      constructor
      · rintro ⟨h,hj⟩
        rcases h with h|h|h|h
        · exact Or.inl h
        · exact (ne (ha.symm.trans (h ▸ hj))).elim
        · exact (ne (hb.symm.trans (h ▸ hj))).elim
        · exact Or.inr h
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl, map_one _⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [map_mul,ha,hb,cc]⟩
    have eq (x y : T) : F x = F y ↔ q x = q y := by
      simpa only [map_mul, map_inv, mul_inv_eq_one] using ker (x * y⁻¹)
    choose s hs using sq
    let h : Q →* L × S := {
      toFun := fun x => F (s x)
      map_one' := ((eq (s 1) 1).2 (by rw [hs,map_one])).trans (map_one _)
      map_mul' := by
        intro x y
        rw [← map_mul,eq,hs,map_mul,hs,hs] }
    have fac (t) : h (q t) = (u t, j t) := (eq _ t).2 (hs _)
    refine ⟨h, ?_, fac, ?_⟩
    · intro x y e
      exact (hs x).symm.trans (((eq _ _).1 e).trans (hs y))
    · rintro ⟨l,z⟩
      change (l,z) ∈ Set.range h ↔ v l = p z
      constructor
      · rintro ⟨w,hw⟩
        rw [← hs w, fac, Prod.mk.injEq] at hw
        rw [← hw.1, ← hw.2, compat]
      · intro h'
        obtain ⟨t,rfl⟩ := su l
        have e : p (z * (j t)⁻¹) = 1 := by
          rw [map_mul,map_inv,compat,h',mul_inv_cancel]
        rcases (kp _).1 e with e|e
        · exact ⟨q t, by rw [fac, mul_inv_eq_one.mp e]⟩
        · have ua := (ku a).2 (Or.inr (Or.inl rfl))
          refine ⟨q (a*t), ?_⟩
          rw [fac, map_mul, map_mul, ua, ha, one_mul, ← e, inv_mul_cancel_right]
