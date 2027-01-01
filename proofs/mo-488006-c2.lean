import OMAStatements.S_mo_488006_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_488006_c2

private theorem survField (R : Type) [Field R] (k q : ℕ) :
    survives R k q ↔ q = 0 ∨ (k:R) = 0 := by
  by_cases hq : q = 0
  · subst q
    exact iff_of_true ⟨1, by simp [d], by simp [d]⟩ (Or.inl rfl)
  by_cases hk : (k:R) = 0
  · exact iff_of_true ⟨1, by simp [d,hk], by simp [d,hk]⟩ (Or.inr hk)
  apply iff_of_false _ (by simp [hq,hk])
  rintro ⟨a,ha,hn⟩
  apply hn
  by_cases h : q % 2 = 1
  · have h' : (q+1) % 2 ≠ 1 := by omega
    exact ⟨a/(k:R),by simp [d,h',mul_div_cancel₀ _ hk]⟩
  · have hz : a = 0 := by simpa [d,hq,h,hk] using ha
    exact ⟨0,by simp [d,hz]⟩

private theorem survInt (k : ℕ) (hk : 2 ≤ k) (q : ℕ) :
    survives ℤ k q ↔ q = 0 ∨ q % 2 = 1 := by
  constructor
  · rintro ⟨a,ha,hn⟩
    apply Classical.byContradiction
    intro h
    rw [d,if_neg h] at ha
    have hz := (mul_eq_zero.mp ha).resolve_left (show (k:ℤ) ≠ 0 by omega)
    exact hn ⟨0,by simp [d,hz]⟩
  · intro h
    refine ⟨1,by rw [d,if_pos h],?_⟩
    rintro ⟨b,hb⟩
    unfold d at hb
    split at hb
    · omega
    · have hd : (k:ℤ) ∣ (↑(1:ℕ):ℤ) := ⟨b, by simpa using hb.symm⟩
      have := Nat.le_of_dvd (show (1:ℕ) > 0 by decide) (Int.natCast_dvd_natCast.mp hd)
      omega

theorem OMA.solution : type_of% @OMA.S_mo_488006_c2.main := by
  intro k hk
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    constructor
    · intro h
      refine ⟨aug v,?_⟩
      intro i hi
      unfold diff
      split
      · rename_i he
        rw [← he,aug] at h
        rw [aug]
        omega
      · rw [aug]
        omega
    · rintro ⟨w,hw⟩
      have tel (n : ℕ) (hn : n ≤ k) :
          aug v n = w (if n=k then 0 else n) - w 0 := by
        induction n with
        | zero => simp [aug]
        | succ n ih =>
          have hnk : n < k := by omega
          rw [aug,ih hnk.le,if_neg hnk.ne,hw n hnk,diff]
          omega
      simpa using tel k (le_refl k)
  · intro v
    constructor
    · intro h
      let w : ℕ → ℤ := fun i => if i=0 then v 0 else 0
      have norm (n : ℕ) : aug w (n+1) = v 0 := by
        induction n with
        | zero => simp [aug,w]
        | succ n ih => rw [aug,ih]; simp [w]
      have norm' : aug w k = v 0 := by
        simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using norm (k-1)
      refine ⟨w,?_⟩
      intro i hi
      rw [norm']
      induction i with
      | zero => rfl
      | succ i ih =>
        have he := h i (by omega)
        rw [diff,if_neg (show i+1 ≠ k by omega)] at he
        exact (sub_eq_zero.mp he).trans (ih (by omega))
    · rintro ⟨w,hw⟩ i hi
      have hn : (if i+1=k then 0 else i+1) < k := by split <;> omega
      rw [diff,hw _ hn,hw i hi,sub_self]
  · intro R inst μ j
    rw [contributes,survField]
    constructor
    · rintro ⟨hle,he|he⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨he,hle⟩
    · rintro (rfl|⟨h,hj⟩)
      · exact ⟨le_refl _,Or.inl (by simp)⟩
      · exact ⟨hj,Or.inr h⟩
  · intro μ j
    rw [contributes,survInt k hk]
    omega
