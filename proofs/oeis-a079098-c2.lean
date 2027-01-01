import OMAStatements.S_oeis_a079098_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a079098_c2

private def trial (p : Nat) : Bool :=
  (List.range 55).all (fun d => decide (d ∣ p → d = 1))

private theorem trialSpec (p : Nat) (hl : 113 ≤ p) (hu : p ≤ 2999) :
    p.Prime ↔ trial p = true := by
  rw [Nat.prime_def_lt]
  simp only [trial,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h d hd hf
    exact h.2 d (by omega) hf
  · intro h
    refine ⟨by omega,?_⟩
    rintro d hd ⟨e,he⟩
    by_cases hh : d < 55
    · exact h d hh ⟨e,he⟩
    have hse : e < 55 := by
      by_cases hes : 55 ≤ e
      · have := Nat.mul_le_mul (Nat.le_of_not_gt hh) hes
        omega
      · omega
    have he1 := h e hse ⟨d,by rw [he,Nat.mul_comm]⟩
    rw [he1,Nat.mul_one] at he
    omega

private theorem certify (q r : Nat) (hl : 113 ≤ q) (hu : r ≤ 2999)
    (h : q < r) (hq : trial q = true) (hr : trial r = true)
    (hm : ∀ i : Fin (r-q-1), trial (q+i.val+1) = false) : adjacent q r := by
  refine ⟨(trialSpec q hl (by omega)).mpr hq,(trialSpec r (by omega) hu).mpr hr,h,?_⟩
  intro x hx hy hp
  have hc := hm ⟨x-q-1,by omega⟩
  change trial (q+(x-q-1)+1) = false at hc
  rw [show q+(x-q-1)+1 = x by omega,(trialSpec x (by omega) (by omega)).mp hp] at hc
  contradiction

private theorem bound (q r n k m : Nat) (hc : cutoff n k) (ha : adjacent q r)
    (hm : m ≤ n) (h : 2*(q+r) ≤ m*m*((r-q)^2)) : q < k := by
  by_cases hk : k ≤ q
  · have hs := hc q r ha hk
    have h₁ := Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hm))
    have h₂ := Nat.mul_le_mul_left (n*n) h₁
    unfold passes at hs
    omega
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a079098_c2.main := by
  have h₂ : adjacent 113 127 := by apply certify <;> decide +kernel
  have h₃ : adjacent 1327 1361 := by apply certify <;> decide +kernel
  have h₄ : adjacent 2971 2999 := by apply certify <;> decide +kernel
  refine ⟨h₂,h₃,h₄,?_⟩
  intro n k hn hk
  exact ⟨bound _ _ _ _ 2 hk h₂ hn (by decide),
    fun hm => bound _ _ _ _ 3 hk h₃ hm (by decide),
    fun hm => bound _ _ _ _ 4 hk h₄ hm (by decide)⟩
