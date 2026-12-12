import OMAStatements.S_mo_243658
import Mathlib
-- Credit: @pankajarm

lemma OMA.S_mo_243658.listBound {G V : Type} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (ε c : ℝ)
    (L : List G) (hL : ∀ x ∈ L, ε * ‖π x v - v‖ ≤ c) (hε : 0 ≤ ε) :
    ε * ‖π L.prod v - v‖ ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := hL x List.mem_cons_self
    have h2 := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
    have heq : π (x :: L).prod v - v = π x (π L.prod v - v) + (π x v - v) := by
      simp [map_mul, LinearIsometryEquiv.coe_mul, map_sub]
    rw [heq]
    have := norm_add_le (π x (π L.prod v - v)) (π x v - v)
    rw [LinearIsometryEquiv.norm_map] at this
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  intro G _ _ n hn H S ε hε hK hprod V _ _ π v
  classical
  haveI := Fintype.ofFinite G
  set N : ℕ := Fintype.card G with hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  let w : V := ((N : ℂ)⁻¹) • ∑ g, π g v
  refine ⟨w, ?_, ?_⟩
  · intro k
    simp only [w, map_smul, map_sum]
    congr 1
    have : ∀ g, π k (π g v) = π (k * g) v := by
      intro g; simp [map_mul]
    simp only [this]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => π g v)
  · intro δ hδ
    -- each factor moves v by at most 2 δ / ε
    have hfac : ∀ i, ∀ h : H i, ε * ‖π (h : G) v - v‖ ≤ 2 * δ := by
      intro i h
      obtain ⟨wi, hfix, hprop⟩ := hK i V (π.comp (H i).subtype) v
      have hb := hprop δ (fun s hs => hδ (s : G) (Set.mem_iUnion.2 ⟨i, s, hs, rfl⟩))
      have hfix' : π (h : G) wi = wi := hfix h
      have heq : π (h : G) v - v = π (h : G) (v - wi) + (wi - v) := by
        rw [map_sub, hfix']; abel
      have := norm_add_le (π (h : G) (v - wi)) (wi - v)
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev wi v] at this
      rw [heq]
      nlinarith
    have hall : ∀ g : G, ε * ‖π g v - v‖ ≤ n * (2 * δ) := by
      intro g
      obtain ⟨h, rfl⟩ := hprod g
      have := OMA.S_mo_243658.listBound π v ε (2 * δ) (List.ofFn fun i => (h i : G))
        (by
          intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          exact hfac i (h i)) hε.le
      simpa using this
    have hvw : v - w = ((N : ℂ)⁻¹) • ∑ g, (v - π g v) := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← hN, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hNpos.ne')]
      simp
    have hnorm : ‖v - w‖ ≤ (N : ℝ)⁻¹ * ∑ g : G, ‖v - π g v‖ := by
      rw [hvw, norm_smul]
      have : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by simp
      rw [this]
      gcongr
      exact norm_sum_le _ _
    have hsum : ε * ∑ g : G, ‖v - π g v‖ ≤ N * (n * (2 * δ)) := by
      rw [Finset.mul_sum]
      have : ∀ g ∈ (Finset.univ : Finset G), ε * ‖v - π g v‖ ≤ n * (2 * δ) := by
        intro g _; rw [norm_sub_rev]; exact hall g
      have := Finset.sum_le_sum this
      simpa [Finset.card_univ, ← hN, nsmul_eq_mul] using this
    have hfin : ε * ‖v - w‖ ≤ n * (2 * δ) := by
      calc ε * ‖v - w‖ ≤ ε * ((N : ℝ)⁻¹ * ∑ g : G, ‖v - π g v‖) := by gcongr
        _ = (N : ℝ)⁻¹ * (ε * ∑ g : G, ‖v - π g v‖) := by ring
        _ ≤ (N : ℝ)⁻¹ * (N * (n * (2 * δ))) := by gcongr
        _ = n * (2 * δ) := by field_simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
