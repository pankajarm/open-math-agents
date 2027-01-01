import OMAStatements.S_oeis_a080693_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a080693_c2

private def codes : List Nat :=
  [2030207,2030305,3020205,2020307,2020211,3030202,2070202,2020505,2020213,
   2050305,3030303,2030505,2030213,3020307,3020211,2020311,2020217,2020507,
   3020213,2030311,2020219,2020313,2110202,2070307,2030219,2030313,3020217,
   2050311,2020223,2050507,2130202,2020707,2030223,2020317,3030311,2030707,
   2070217,2020511,3020223,2020319,2050223,2030511,0,2030319,2110213,
   2050317,2170202,2020513,2070223,2050511,3030707,2020323,2110217,2070317,
   2190202,2030323,2110219,2070511,3030319,2020711,2130217,2130507,3070505,
   2030711,2110223,2130313,3030513,2020517,2170213,2110317,2230202,2030517,
   2130223,2020713,3050511,2110319,2170217,2020519,3030711,2050517,2170219,
   2030519,3110303,2110513,2190217,2050713,3030517,2070517,2170223,2050519,
   0,2130513,2230213,2070713,3070319,2110711,2190223,2020523,3110505,
   2170319,2230217,2020717,3070513,2021111,2230219,2030717,3070323,2031111,
   3110507,2050523,3050713,2130517,2230223,2050717,3050519,2020719,3030523,
   2070523,5030323,2030719,3030717,2070717,3031111,2071111,3110317,2021113,
   3130507,2050719,3070713,2031113,3110319,2230513,3070519,2110523,3030719,
   2070719,3170303,2051113,3050717,2111111,3051111,2130523,3110323,2020723,
   3031113,2071113,3130511,2030723,3130319,3170211,3110711,2021313,3050719,
   3020723,3190303,2031313,3070717,2170523,3071111,2130719,3130323,2111113,
   3030723,2051313,3110713,2190523,3170313,3190211,3110519,2021117,3031313,
   2071313,7030317,2031117,5070505,2170719,3130517]

private theorem table : ∀ i : Fin 177,
    let n := 26+i.val
    let code := codes.getD i.val 0
    let p := code/1000000
    let q := code/10000%100
    let r := code/100%100
    let s := code%100
    n ≠ 68 → n ≠ 116 →
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ n = p*p*q + r*s := by
  decide +kernel

private def bad (d : Nat) : Bool :=
  decide (d < 4 ∨ d.Prime ∨ (2 ∣ d ∧ ¬(d/2).Prime))

private theorem test : ∀ p : Fin 8, p.val.Prime → ∀ q : Fin 30, q.val.Prime →
    bad (68-p.val*p.val*q.val) = true ∧ bad (116-p.val*p.val*q.val) = true := by
  decide +kernel

private theorem impossible (r s : Nat) (hr : r.Prime) (hs : s.Prime) :
    bad (r*s) ≠ true := by
  unfold bad
  simp only [ne_eq,decide_eq_true_eq]
  rintro (hl|hp|⟨he,h⟩)
  · have := Nat.mul_le_mul hr.two_le hs.two_le
    omega
  · have := hp.eq_one_or_self_of_dvd r (Nat.dvd_mul_right r s)
    have := Nat.mul_le_mul_left r hs.two_le
    have := hr.two_le
    omega
  · rcases Nat.prime_two.dvd_mul.mp he with h₂|h₂
    · have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h₂
      rw [← he',show 2*s/2 = s by omega] at h
      exact h hs
    · have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h₂
      rw [← he',show r*2/2 = r by omega] at h
      exact h hr

theorem OMA.solution : type_of% @OMA.S_oeis_a080693_c2.main := by
  intro n hl hu
  constructor
  · rintro ⟨p,q,r,s,hp,hq,hr,hs,he⟩
    have avoid : ¬(n = 68 ∨ n = 116) := by
      intro hx
      have hb : p < 8 := by
        by_cases h : 8 ≤ p
        · have := Nat.mul_le_mul (Nat.mul_le_mul h h) hq.two_le
          omega
        · omega
      have hc : q < 30 := by
        by_cases h : 30 ≤ q
        · have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hp.two_le) h
          omega
        · omega
      have h := test ⟨p,hb⟩ hp ⟨q,hc⟩ hq
      have hh : bad (n-p*p*q) = true := by
        rcases hx with rfl|rfl
        · exact h.1
        · exact h.2
      rw [show n-p*p*q = r*s by omega] at hh
      exact impossible r s hr hs hh
    omega
  · rintro ⟨h₁,h₂⟩
    have h := table ⟨n-26,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le hl] at h
    exact ⟨_,_,_,_,h h₁ h₂⟩
