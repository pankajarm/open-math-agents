import OMAStatements.S_mo_285042
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q hev hPQ hP hQ hL hq hE0 hE hEi hδ
  obtain ⟨u, w, huw⟩ := hPQ
  have hPV : ∀ v : V, P • v = 0 := by
    intro v; apply hev; rw [map_smul, map_zero]; exact hP _
  have hd : ∀ n < i, d n = 0 := by
    intro n hn
    ext x
    have h1 : P • d n x = 0 := by
      rw [← map_smul]
      have : P • x = 0 := Subtype.ext (by simpa using hPV (x : V))
      rw [this, map_zero]
    have h2 : Q • d n x = 0 := by
      obtain ⟨y, hy⟩ := hq n hn (d n x)
      rw [← hy, ← map_smul]
      have : Q • y = 0 := Subtype.ext (by simpa using hL n hn (y : L n))
      rw [this, map_zero]
    have : d n x = (u * P + w * Q) • d n x := by rw [huw, one_smul]
    rw [this, add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]
    rfl
  have htop : ∀ n ≤ i, E n = ⊤ := by
    intro n
    induction n with
    | zero => intro _; exact hE0
    | succ n ih =>
      intro hn
      rw [eq_top_iff]
      intro v _
      rw [hE n (by omega)]
      have hv : v ∈ E n := by rw [ih (by omega)]; trivial
      refine ⟨hv, ?_⟩
      rw [hd n (by omega)]; rfl
  have hsurj : Function.Surjective edge := by
    intro v
    exact (hEi v).1 (by rw [htop i le_rfl]; trivial)
  refine ⟨hd, hsurj, ?_⟩
  intro v
  obtain ⟨y, rfl⟩ := hsurj v
  have h0 : δ ((w * Q) • y) = 0 := by
    rw [map_smul, mul_smul, hQ, smul_zero]
  obtain ⟨a, ha⟩ := (hδ _).1 h0
  refine ⟨a, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, ha]
  have : edge y = (u * P + w * Q) • edge y := by rw [huw, one_smul]
  rw [this, add_smul, mul_smul u P, hPV, smul_zero, zero_add, map_smul]
