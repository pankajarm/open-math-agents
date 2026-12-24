import OMAStatements.S_mo_139292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139292.main := by
  intro K M _ _ _ E L d n r hr h0 hL hd hc hinj hsurj
  have hcomm : ∀ (k : ℕ) (z : M), d ((L ^ k) z) = (L ^ k) (d z) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      have := LinearMap.congr_fun hc z
      simp only [LinearMap.comp_apply] at this
      rw [this]
  have low : ∀ (m : ℕ) p q, q < (m:ℤ) → q ≤ (n:ℤ) → ∀ x ∈ E p q, d x = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p q hqm hqn x hx
      by_cases hq : q < 0
      · rw [h0 p q hq, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (i:ℤ) = n - q := ⟨((n:ℤ) - q).toNat, by omega⟩
      have h1 : (L ^ (i+1)) x ∈ E p (q + 2 * ((i+1 : ℕ) : ℤ)) := by
        have : ∀ (k : ℕ), (L ^ k) x ∈ E p (q + 2 * (k:ℤ)) := by
          intro k
          induction k with
          | zero => simpa using hx
          | succ k ihk =>
            rw [pow_succ', Module.End.mul_apply]
            have := hL _ _ _ ihk
            have e : q + 2 * ((k+1 : ℕ) : ℤ) = q + 2 * (k:ℤ) + 2 := by push_cast; ring
            rw [e]; exact this
        exact this _
      have e1 : q + 2 * ((i+1 : ℕ) : ℤ) = (n:ℤ) + ((i+2 : ℕ) : ℤ) := by push_cast; omega
      rw [e1] at h1
      obtain ⟨y, hy, hyx⟩ := hsurj p (i+2) _ h1
      have e2 : (n:ℤ) - ((i+2 : ℕ) : ℤ) = q - 2 := by push_cast; omega
      rw [e2] at hy
      have hdy : d y = 0 := by
        by_cases hq2 : q - 2 < 0
        · rw [h0 p _ hq2, Submodule.mem_bot] at hy
          rw [hy, map_zero]
        · exact ih (q-1).toNat (by omega) p (q-2) (by omega) (by omega) y hy
      have hx0 : x - L y ∈ E p q := by
        have := hL _ _ _ hy
        rw [show q - 2 + 2 = q by ring] at this
        exact sub_mem hx this
      have hprim : (L ^ (i+1)) (x - L y) = 0 := by
        rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hyx, sub_self]
      have hdx0 := hd _ _ _ hx0
      have e3 : q + 1 - (r:ℤ) = (n:ℤ) - ((i + r - 1 : ℕ) : ℤ) := by omega
      rw [e3] at hdx0
      have hz : d (x - L y) = 0 := by
        apply hinj _ _ _ hdx0
        have e4 : i + r - 1 = (r - 2) + (i+1) := by omega
        rw [e4, pow_add, Module.End.mul_apply, ← hcomm (i+1), hprim, map_zero, map_zero]
      have hLy : d (L y) = 0 := by
        have := hcomm 1 y
        rw [pow_one] at this
        rw [this, hdy, map_zero]
      rw [map_sub, hLy, sub_zero] at hz
      exact hz
  intro p q x hx
  by_cases hqn : q ≤ (n:ℤ)
  · exact low (q.toNat + 1) p q (by omega) hqn x hx
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i:ℤ) = q - n := ⟨(q - (n:ℤ)).toNat, by omega⟩
    have e : q = (n:ℤ) + i := by omega
    rw [e] at hx
    obtain ⟨y, hy, hyx⟩ := hsurj p i x hx
    have : d y = 0 := low (n+1) p _ (by omega) (by omega) y hy
    rw [← hyx, hcomm, this, map_zero]
