import OMAStatements.S_mo_302702
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_302702

theorem x302_part1 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
      (pathComponentSubgroup G).Normal ∧
      ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
        (∀ g h : G, Joined g h →
          ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h)) ∧
        (∀ (M : Type) (ρ : C(X, X) → M → M),
          (∀ f₁ f₂ : C(X, X), ContinuousMap.Homotopic f₁ f₂ → ρ f₁ = ρ f₂) →
          (∀ g h : G, g⁻¹ * h ∈ pathComponentSubgroup G →
            ρ (leftActionMap (X := X) g) = ρ (leftActionMap (X := X) h)) ∧
          (PathConnectedSpace G →
            ∀ g : G, ρ (leftActionMap (X := X) g) = ρ (ContinuousMap.id X))) := by
  refine ⟨⟨fun n hn g => ?_⟩, ?_⟩
  · have hn' : Joined (1 : G) n := hn
    have := hn'.map (f := fun x => g * x * g⁻¹) (by fun_prop)
    simp only [mul_one, mul_inv_cancel] at this
    exact this
  intro X _ _ _
  have hhom : ∀ g h : G, Joined g h →
      ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h) := by
    intro g h hgh
    obtain ⟨γ⟩ := hgh
    exact ⟨{ toFun := fun p => γ p.1 • p.2
             continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
             map_zero_left := fun x => by simp [leftActionMap]
             map_one_left := fun x => by simp [leftActionMap] }⟩
  refine ⟨hhom, ?_⟩
  intro M ρ hρ
  refine ⟨?_, ?_⟩
  · intro g h hgh
    have h1 : Joined (1 : G) (g⁻¹ * h) := hgh
    have h2 := h1.map (f := fun x => g * x) (by fun_prop)
    simp only [mul_one, mul_inv_cancel_left] at h2
    exact hρ _ _ (hhom g h h2)
  · intro hpc g
    have h1 := hρ _ _ (hhom g 1 (PathConnectedSpace.joined g 1))
    rw [h1]
    congr 1
    ext x
    simp [leftActionMap]

theorem x302_rel {x : ℕ → AddCircle (1 : ℝ)} (hx : x ∈ dyadicSolenoid) (k n : ℕ) :
    x n = (2 ^ k : ℕ) • x (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ← hx (n + k), ← two_nsmul, ← mul_nsmul, ← pow_succ']
    rfl

noncomputable def x302φ (t : ℝ) : ℕ → AddCircle (1 : ℝ) := fun n => ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ))

theorem x302φ_cont : Continuous x302φ := by
  apply continuous_pi
  intro n
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const _)

theorem x302φ_mem (t : ℝ) : x302φ t ∈ dyadicSolenoid := by
  intro n
  simp only [x302φ]
  rw [← AddCircle.coe_add]
  congr 1
  rw [pow_succ]
  field_simp
  ring

theorem x302_closure : (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) =
    closure (Set.range x302φ) := by
  apply le_antisymm
  · intro x hx
    choose r hr using fun n => QuotientAddGroup.mk_surjective (x n)
    have hlim : Filter.Tendsto (fun N : ℕ => x302φ (2 ^ N * r N)) Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
      simp only [x302φ]
      rw [x302_rel hx k n, ← hr (n + k)]
      rw [show (2 : ℝ) ^ (n + k) * r (n + k) / 2 ^ n = ((2 ^ k : ℕ) : ℝ) * r (n + k) by
        push_cast; rw [pow_add]; field_simp]
      rw [← nsmul_eq_mul]
      rfl
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall (fun N => ⟨_, rfl⟩))
  · apply closure_minimal
    · rintro _ ⟨t, rfl⟩; exact x302φ_mem t
    · have : (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) =
          ⋂ n : ℕ, {x | x (n + 1) + x (n + 1) = x n} := by
        ext x; simp [dyadicSolenoid]
      rw [this]
      exact isClosed_iInter (fun n => isClosed_eq (by fun_prop) (by fun_prop))

theorem x302_lift (b : dyadicSolenoid) (γ : Path (0 : dyadicSolenoid) b) :
    ∃ T : ℝ, ∀ n, (b : ℕ → AddCircle (1 : ℝ)) n = ((T / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let γn : ℕ → C(unitInterval, AddCircle (1 : ℝ)) := fun n =>
    ⟨fun t => (γ t : ℕ → AddCircle (1 : ℝ)) n,
      (continuous_apply n).comp (continuous_subtype_val.comp γ.continuous)⟩
  have h0 : ∀ n, γn n 0 = QuotientAddGroup.mk (0 : ℝ) := by
    intro n
    simp [γn]
  let Γ : ℕ → C(unitInterval, ℝ) := fun n => cov.liftPath (γn n) 0 (h0 n)
  have hlift : ∀ n t, ((Γ n t : ℝ) : AddCircle (1 : ℝ)) = γn n t := by
    intro n t
    exact congrFun (cov.liftPath_lifts (γn n) 0 (h0 n)) t
  have hrel : ∀ n t, Γ n t = 2 * Γ (n + 1) t := by
    intro n t
    have key : (⟨fun t => 2 * Γ (n + 1) t, continuous_const.mul (Γ (n + 1)).continuous⟩ :
        C(unitInterval, ℝ)) = Γ n := by
      refine (cov.eq_liftPath_iff' (h0 n)).2 ⟨?_, ?_⟩
      · funext t
        simp only [Function.comp_apply, ContinuousMap.coe_mk]
        change ((2 * Γ (n + 1) t : ℝ) : AddCircle (1 : ℝ)) = γn n t
        rw [two_mul, AddCircle.coe_add, hlift]
        exact (γ t).2 n
      · simp only [ContinuousMap.coe_mk]
        rw [show Γ (n + 1) 0 = 0 from cov.liftPath_zero (γn (n + 1)) 0 (h0 (n + 1)), mul_zero]
    exact (congrFun (congrArg DFunLike.coe key) t).symm
  refine ⟨Γ 0 1, fun n => ?_⟩
  have hc : ∀ n, Γ n 1 = Γ 0 1 / 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← div_div, ← ih, hrel n 1]
      ring
  rw [← hc n, hlift]
  simp [γn]

noncomputable def x302a : dyadicSolenoid :=
  ⟨fun n => (((2 : ℝ) ^ n - (1 / 2) ^ n) / 3 : ℝ), by
    intro n
    show ((((2 : ℝ) ^ (n + 1) - (1 / 2) ^ (n + 1)) / 3 : ℝ) : AddCircle (1 : ℝ)) +
      ((((2 : ℝ) ^ (n + 1) - (1 / 2) ^ (n + 1)) / 3 : ℝ) : AddCircle (1 : ℝ)) =
      ((((2 : ℝ) ^ n - (1 / 2) ^ n) / 3 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨2 ^ n, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    rw [pow_succ, pow_succ]
    ring⟩

theorem x302_not (T : ℝ) :
    ¬ ∀ n, (x302a : ℕ → AddCircle (1 : ℝ)) n = ((T / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have h0 := h 0
  simp only [x302a, pow_zero, sub_self, zero_div, div_one] at h0
  have h0' : ((T : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [← h0]; rfl
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0'
  simp only [zsmul_eq_mul, mul_one] at hm
  have hdvd : ∀ n : ℕ, (2 : ℤ) ^ n ∣ 3 * m + 1 := by
    intro n
    have hn := h n
    simp only [x302a] at hn
    have hn' : (((((2 : ℝ) ^ n - (1 / 2) ^ n) / 3) - T / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact hn
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hn'
    simp only [zsmul_eq_mul, mul_one] at hj
    refine ⟨-(3 * j) + 2 ^ n, ?_⟩
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have hhalf : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have key : ((3 * m + 1 : ℤ) : ℝ) = (((2 : ℤ) ^ n * (-(3 * j) + 2 ^ n) : ℤ) : ℝ) := by
      push_cast
      rw [hm]
      have e : (j : ℝ) * 2 ^ n * 3 = (2 ^ n - (1 / 2) ^ n) * 2 ^ n - T * 3 := by
        rw [hj]; field_simp
      linear_combination e - hhalf
    exact_mod_cast key
  have hz : 3 * m + 1 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (3 * m + 1).natAbs)
    rw [Int.natAbs_pow]
    simpa using Nat.lt_two_pow_self
  omega

theorem x302_notjoined : ¬ Joined (0 : dyadicSolenoid) x302a := by
  rintro ⟨γ⟩
  obtain ⟨T, hT⟩ := x302_lift x302a γ
  exact x302_not T hT

theorem x302_part2 :
    (CompactSpace dyadicSolenoid ∧
     T2Space dyadicSolenoid ∧
     ConnectedSpace dyadicSolenoid ∧
     ¬ PathConnectedSpace dyadicSolenoid ∧
     ∃ a : dyadicSolenoid,
       ¬ Joined (0 : dyadicSolenoid) a ∧
       ¬ ContinuousMap.Homotopic
           (⟨fun x : dyadicSolenoid => a + x, continuous_const.add continuous_id⟩ :
             C(dyadicSolenoid, dyadicSolenoid))
           (ContinuousMap.id dyadicSolenoid) ∧
       ∃ f : dyadicSolenoid → ℚ,
         (∀ x y : dyadicSolenoid, Joined x y → f x = f y) ∧
         f (a + 0) ≠ f 0) := by
  have hcl : IsClosed (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) := by
    rw [x302_closure]; exact isClosed_closure
  refine ⟨isCompact_iff_compactSpace.mp hcl.isCompact, inferInstance, ?_, ?_, x302a,
    x302_notjoined, ?_, ?_⟩
  · apply Subtype.connectedSpace
    rw [x302_closure]
    exact (isConnected_range x302φ_cont).closure
  · intro h
    exact x302_notjoined (PathConnectedSpace.joined _ _)
  · rintro ⟨H⟩
    apply x302_notjoined
    have hj : Joined (x302a + 0) 0 :=
      ⟨{ toFun := fun t => H (t, 0)
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := by simp
         target' := by simp }⟩
    rw [add_zero] at hj
    exact hj.symm
  · classical
    refine ⟨fun x => if Joined (0 : dyadicSolenoid) x then 0 else 1, ?_, ?_⟩
    · intro x y hxy
      have : Joined (0 : dyadicSolenoid) x ↔ Joined (0 : dyadicSolenoid) y :=
        ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
      simp only [this]
    · simp only [add_zero, x302_notjoined, if_false, Joined.refl, if_true]
      norm_num

theorem x302_all : type_of% @OMA.S_mo_302702.main :=
  ⟨fun G _ _ _ => x302_part1 G, x302_part2⟩

end OMA.S_mo_302702

theorem OMA.solution : type_of% @OMA.S_mo_302702.main := OMA.S_mo_302702.x302_all
