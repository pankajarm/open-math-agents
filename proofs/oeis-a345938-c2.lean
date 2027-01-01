import OMAStatements.S_oeis_a345938_c2
import Mathlib.Init

open OMA.S_oeis_a345938_c2

private theorem positive (xs : Blocks) (h : ∀ b ∈ xs, 1 < b.1) :
    0 < number xs ∧ 0 < phi xs := by
  induction xs with
  | nil => exact ⟨by decide,by decide⟩
  | cons b xs ih =>
    obtain ⟨p,e⟩ := b
    have hp : 1 < p := h _ (List.mem_cons_self ..)
    obtain ⟨hn,ht⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [number,phi]
    exact ⟨Nat.mul_pos (Nat.pow_pos (by omega)) hn,
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) ht⟩

private theorem witness (p e : Nat) (xs : Blocks) (h : (p,e) ∈ xs) :
    p ∣ number xs ∧ (0 < e → p ∣ phi xs) := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    obtain ⟨q,r⟩ := b
    rw [List.mem_cons] at h
    rw [number,phi]
    rcases h with he|ht
    · cases he
      rw [Nat.pow_succ]
      refine ⟨Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _,?_⟩
      intro hp
      cases e with
      | zero => omega
      | succ e =>
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_right_of_dvd
          (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _
    · exact ⟨Nat.dvd_mul_left_of_dvd (ih ht).1 _,
        fun hp => Nat.dvd_mul_left_of_dvd ((ih ht).2 hp) _⟩

private theorem equalProducts (xs : Blocks) (h : ∀ b ∈ xs, b.2 = 0) :
    uphi xs = phi xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨p,e⟩ := b
    have he : e = 0 := h _ (List.mem_cons_self ..)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [uphi,phi,he,ht]

theorem OMA.solution : type_of% @OMA.S_oeis_a345938_c2.main := by
  intro xs h
  refine ⟨equalProducts xs,?_⟩
  intro hd
  obtain ⟨hn,ht⟩ := positive xs h
  have simple : ∀ b ∈ xs, b.2 = 0 := by
    rintro ⟨p,e⟩ he
    have hp : 1 < p := h _ he
    obtain ⟨hp1,hp2⟩ := witness p e xs he
    by_cases hz : 0 < e
    · have h1 := (Nat.dvd_sub_iff_right hn hp1).mp (Nat.dvd_trans (hp2 hz) hd)
      have := Nat.le_of_dvd (by decide : 0 < 1) h1
      omega
    · exact Nat.eq_zero_of_not_pos hz
  refine ⟨simple,?_⟩
  rw [quotient,equalProducts xs simple,Nat.gcd_eq_right hd,Nat.div_self ht]
