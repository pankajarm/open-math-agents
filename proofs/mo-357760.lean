import OMAStatements.S_mo_357760
import Mathlib

namespace OMA.P249b

open Bornology Filter Topology

theorem bdd {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (q : Seminorm ℝ E) (hq : Continuous q) (s : Set E) (hs : IsVonNBounded ℝ s) :
    ∃ C, ∀ x ∈ s, q x ≤ C := by
  have hV : {x | q x < 1} ∈ 𝓝 (0 : E) :=
    (isOpen_lt hq continuous_const).mem_nhds (by simp)
  obtain ⟨r, hr, h⟩ := (hs hV).exists_pos
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := h r (by simp [abs_of_pos hr]) hx
  change q v < 1 at hv
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
  nlinarith [apply_nonneg q v]

end OMA.P249b

open Bornology Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_357760.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ U f hc s hsU hs
    rw [(PolynormableSpace.withSeminorms ℝ F).isVonNBounded_iff_seminorm_bounded]
    rintro ⟨p, hp⟩
    obtain ⟨q, ω, hq, hω, hω0, h⟩ := hc p hp
    obtain ⟨C, hC⟩ := OMA.P249b.bdd q hq s hs
    refine ⟨ω C + 1, by linarith [hω0 C], ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt ((h x (hsU hx)).trans (hω (hC x hx))) (by linarith)
  · intro E F _ _ _ _ _ U f hb p hp
    have key : ∀ r : ℝ, BddAbove (insert 0 ((fun x => p (f x)) '' {x | x ∈ U ∧ ‖x‖ ≤ r})) := by
      intro r
      have hs : IsVonNBounded ℝ {x | x ∈ U ∧ ‖x‖ ≤ r} :=
        (NormedSpace.isVonNBounded_closedBall ℝ E r).subset (fun x hx => by simpa using hx.2)
      obtain ⟨C, hC⟩ := OMA.P249b.bdd p hp _ (hb _ (fun x hx => hx.1) hs)
      refine ⟨max C 0, ?_⟩
      rintro y (rfl | ⟨x, hx, rfl⟩)
      · exact le_max_right _ _
      · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    refine ⟨normSeminorm ℝ E,
      fun r => sSup (insert 0 ((fun x => p (f x)) '' {x | x ∈ U ∧ ‖x‖ ≤ r})),
      continuous_norm, ?_, ?_, ?_⟩
    · intro a b hab
      exact csSup_le_csSup (key b) (Set.insert_nonempty _ _)
        (Set.insert_subset_insert (Set.image_mono (fun x hx => ⟨hx.1, hx.2.trans hab⟩)))
    · intro r
      exact le_csSup (key r) (Set.mem_insert _ _)
    · intro x hx
      refine le_csSup (key _) (Set.mem_insert_of_mem _ ⟨x, ⟨hx, ?_⟩, rfl⟩)
      simp
  · refine ⟨fun x => |x (⌊|x 0|⌋₊)|, ?_, ?_⟩
    · intro s _ hs
      have hb : ∀ n, ∃ B : ℝ, ∀ x ∈ s, |x n| ≤ B := by
        intro n
        have h1 := isVonNBounded_pi_iff.1 hs n
        obtain ⟨B, hB⟩ := (NormedSpace.image_isVonNBounded_iff ℝ).1 h1
        exact ⟨B, fun x hx => by simpa using hB x hx⟩
      choose B hB using hb
      rw [NormedSpace.image_isVonNBounded_iff]
      refine ⟨∑ n ∈ Finset.range (⌊B 0⌋₊ + 1), |B n|, fun x hx => ?_⟩
      have hm : ⌊|x 0|⌋₊ ∈ Finset.range (⌊B 0⌋₊ + 1) := by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.floor_mono (hB 0 x hx))
      rw [Real.norm_eq_abs, abs_abs]
      calc |x ⌊|x 0|⌋₊| ≤ B ⌊|x 0|⌋₊ := hB _ x hx
        _ ≤ |B ⌊|x 0|⌋₊| := le_abs_self _
        _ ≤ _ := Finset.single_le_sum (f := fun n => |B n|) (fun n _ => abs_nonneg _) hm
    · intro h
      obtain ⟨q, ω, hq, hω, hω0, hc⟩ := h (normSeminorm ℝ ℝ) continuous_norm
      have hex : ∃ M : ℕ, 1 ≤ M ∧ q (Pi.single M 1) = 0 := by
        by_contra hne
        push Not at hne
        let y : ℕ → (ℕ → ℝ) := fun M => (q (Pi.single (M + 1) 1))⁻¹ • Pi.single (M + 1) 1
        have ht : Tendsto y atTop (𝓝 0) := by
          refine tendsto_pi_nhds.2 fun n => ?_
          refine tendsto_atTop_of_eventually_const (i₀ := n) fun M hM => ?_
          simp [y, Pi.single_eq_of_ne (show n ≠ M + 1 by omega)]
        have h2 := (hq.tendsto 0).comp ht
        have h3 : (q ∘ y) = fun _ => (1 : ℝ) := by
          funext M
          have hpos : 0 < q (Pi.single (M + 1) 1) :=
            lt_of_le_of_ne (apply_nonneg _ _) (hne (M + 1) (by omega)).symm
          simp only [Function.comp_apply, y, map_smul_eq_mul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hpos]
          exact inv_mul_cancel₀ hpos.ne'
        rw [h3, map_zero] at h2
        exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
      obtain ⟨M, hM1, hM⟩ := hex
      set R := q ((M : ℝ) • (Pi.single 0 1 : ℕ → ℝ))
      set k : ℝ := |ω R| + 1 with hk
      have hk0 : 0 < k := by positivity
      let z : ℕ → ℝ := (M : ℝ) • (Pi.single 0 1 : ℕ → ℝ) + k • (Pi.single M 1 : ℕ → ℝ)
      have hz0 : z 0 = M := by
        simp [z, Pi.single_eq_of_ne (show (0 : ℕ) ≠ M by omega)]
      have hzM : z M = k := by
        simp [z, Pi.single_eq_of_ne (show M ≠ 0 by omega)]
      have hqz : q z ≤ R := by
        calc q z ≤ R + q (k • (Pi.single M 1 : ℕ → ℝ)) := map_add_le_add q _ _
          _ = R := by rw [map_smul_eq_mul, hM, mul_zero, add_zero]
      have h1 := hc z trivial
      simp only [hz0, hzM, coe_normSeminorm, Real.norm_eq_abs,
        Nat.abs_cast, Nat.floor_natCast, abs_of_pos hk0] at h1
      have h4 := h1.trans (hω hqz)
      have h5 := le_abs_self (ω R)
      linarith
