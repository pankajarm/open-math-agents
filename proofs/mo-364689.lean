import OMAStatements.S_mo_364689
import Mathlib

theorem OMA.S_mo_364689.key_aux {G : Type*} [Group G] (x y c : G) (hcx : Commute c x) :
    Commute (c * y⁻¹) (x * y) ↔ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
  have h1 : c * x * c⁻¹ = x := by rw [hcx.eq]; group
  have h2 : c * x⁻¹ * c⁻¹ = x⁻¹ := by
    have := congrArg (fun g => g⁻¹) h1
    simpa [mul_assoc] using this
  constructor
  · intro h
    have h' : c * y⁻¹ * (x * y) = x * y * (c * y⁻¹) := h.eq
    calc c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹
        = (c * x⁻¹ * c⁻¹) * (c * y⁻¹ * (x * y)) * y * c⁻¹ := by simp only [pow_two, mul_assoc, inv_mul_cancel_left]
      _ = x⁻¹ * (x * y * (c * y⁻¹)) * y * c⁻¹ := by rw [h2, h']
      _ = y := by group
  · intro h
    show c * y⁻¹ * (x * y) = x * y * (c * y⁻¹)
    calc c * y⁻¹ * (x * y)
        = (c * x * c⁻¹) * (c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹) * (c * y⁻¹) := by group
      _ = x * y * (c * y⁻¹) := by rw [h1, h]

theorem OMA.S_mo_364689.mem_cut {G : Type*} [Group G] [Fintype G] (x y c : G) :
    c ∈ OMA.S_mo_364689.cosetCut x y ↔
      Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
  classical
  unfold OMA.S_mo_364689.cosetCut
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (OMA.S_mo_364689.key_aux x y c h1).1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (OMA.S_mo_364689.key_aux x y c h1).2 h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ x y
  classical
  split_ifs with hex
  · obtain ⟨c0, hc0x, hc0⟩ := hex
    symm
    apply Finset.card_nbij' (fun d => d * c0) (fun c => c * c0⁻¹)
    · intro d hd
      have hd' := Finset.mem_coe.1 hd
      unfold OMA.S_mo_364689.common at hd'
      rw [Finset.mem_filter] at hd'
      obtain ⟨_, hdx, hdy⟩ := hd'
      rw [Finset.mem_coe, OMA.S_mo_364689.mem_cut]
      refine ⟨hdx.mul_left hc0x, ?_⟩
      calc d * c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * (d * c0)⁻¹
          = d * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) * d⁻¹ := by group
        _ = y := by rw [hc0, hdy.eq]; group
    · intro c hc
      rw [Finset.mem_coe, OMA.S_mo_364689.mem_cut] at hc
      obtain ⟨hcx, hcy⟩ := hc
      rw [Finset.mem_coe]
      unfold OMA.S_mo_364689.common
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hcx.mul_left hc0x.inv_left, ?_⟩
      have e : c * c0⁻¹ * y * (c * c0⁻¹)⁻¹ = y := by
        calc c * c0⁻¹ * y * (c * c0⁻¹)⁻¹
            = c * c0⁻¹ * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) * (c * c0⁻¹)⁻¹ := by rw [hc0]
          _ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by group
          _ = y := hcy
      show c * c0⁻¹ * y = y * (c * c0⁻¹)
      calc c * c0⁻¹ * y = c * c0⁻¹ * y * (c * c0⁻¹)⁻¹ * (c * c0⁻¹) := by group
        _ = y * (c * c0⁻¹) := by rw [e]
    · intro d _; simp
    · intro c _; simp
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [OMA.S_mo_364689.mem_cut] at hc
    exact hex ⟨c, hc⟩
