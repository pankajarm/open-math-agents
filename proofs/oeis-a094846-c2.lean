import OMAStatements.S_oeis_a094846_c2
import Mathlib.Init

open OMA.S_oeis_a094846_c2

private theorem small :
    ∀ a b : Fin 8, 0 < a.val → b.val ≤ a.val →
      (163 + b.val * b.val) % (4 * a.val) = 0 →
        a.val = 1 ∧ b.val = 1 := by
  decide +kernel

private def forms : List Form :=
  [(1,1,55661), (43,-21,1297), (43,21,1297), (53,-13,1051), (53,13,1051),
   (67,-47,839), (67,47,839), (127,-49,443), (127,49,443), (137,-121,433),
   (137,121,433), (139,-69,409), (139,69,409), (149,-75,383), (149,75,383),
   (157,-53,359), (157,53,359), (163,-129,367), (163,129,367), (181,-63,313),
   (181,63,313), (197,-19,283), (197,19,283), (211,-157,293), (211,157,293),
   (227,-147,269), (227,147,269), (229,-113,257), (229,113,257),
   (233,-173,271), (233,173,271), (241,-139,251), (241,139,251)]

theorem OMA.solution : type_of% @OMA.S_oeis_a094846_c2.main := by
  constructor
  · rintro ⟨a,b,c⟩
    constructor
    · rintro ⟨ha,hb,hc,hs,_,he⟩
      change 0 < a at ha
      change b.natAbs ≤ a at hb
      change a ≤ c at hc
      change (b.natAbs = a ∨ a = c → 0 ≤ b) at hs
      change 4*a*c = 163 + b.natAbs*b.natAbs at he
      have h1 := Nat.mul_le_mul hb hb
      have h2 := Nat.mul_le_mul_left (4*a) hc
      rw [Nat.mul_assoc,Nat.mul_assoc 4 a c] at h2
      rw [Nat.mul_assoc] at he
      have ht : a < 8 := by
        apply Nat.lt_of_not_ge
        intro h
        have hh : 8 ≤ a := by omega
        have h3 := Nat.mul_le_mul hh hh
        omega
      have hd : (163 + b.natAbs*b.natAbs) % (4*a) = 0 := by
        rw [← he, ← Nat.mul_assoc, Nat.mul_mod_right]
      obtain ⟨ha1,hb1⟩ := small ⟨a,ht⟩ ⟨b.natAbs,by omega⟩ ha hb hd
      change a = 1 at ha1
      change b.natAbs = 1 at hb1
      have hb0 := hs (.inl (by omega))
      have hb2 : b = 1 := by omega
      subst a
      subst b
      change 4 * (1 * c) = 163 + 1 * 1 at he
      have hc1 : c = 41 := by omega
      rw [hc1]
    · intro h
      rw [h]
      decide
  · exact ⟨forms, by decide +kernel⟩
