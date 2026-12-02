import OMAStatements.S_mo_466121
import Mathlib

open OMA.S_mo_466121 Filter

private lemma freeGroup_ball_finite (k R : ℕ) :
    ({w : FreeGroup (Fin k) | w.norm ≤ R} : Set (FreeGroup (Fin k))).Finite := by
  let φ : {w : FreeGroup (Fin k) // w.norm ≤ R} → (Fin R → Option (Fin k × Bool)) :=
    fun w i => w.1.toWord[i.1]?
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    apply Subtype.ext
    have hword : u.1.toWord = v.1.toWord := by
      refine List.ext_getElem? fun n => ?_
      by_cases hn : n < R
      · exact congrFun huv ⟨n, hn⟩
      · have hu : u.1.toWord.length ≤ n := le_trans u.2 (not_lt.mp hn)
        have hv : v.1.toWord.length ≤ n := le_trans v.2 (not_lt.mp hn)
        rw [List.getElem?_eq_none hu, List.getElem?_eq_none hv]
    rw [← FreeGroup.mk_toWord (x := u.1), ← FreeGroup.mk_toWord (x := v.1), hword]
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

private lemma freeGroup_countable (k : ℕ) : Countable (FreeGroup (Fin k)) := by
  have hinj : Function.Injective (FreeGroup.toWord (α := Fin k)) := fun x y h => by
    rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y), h]
  exact hinj.countable

private lemma lift_surjective_of_closure_top {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    Function.Surjective (FreeGroup.lift s) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hs, Subgroup.closure_le]
  rintro g ⟨a, rfl⟩
  exact ⟨FreeGroup.of a, by simp⟩

private lemma exists_min_word {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  obtain ⟨w0, hw0⟩ := lift_surjective_of_closure_top s hs g
  have hne : ({n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n} : Set ℕ).Nonempty :=
    ⟨w0.norm, w0, hw0, rfl⟩
  exact Nat.sInf_mem hne

private lemma wordNorm_le_of_lift {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    {w : FreeGroup (Fin k)} {g : G} (hw : FreeGroup.lift s w = g) :
    wordNorm s g ≤ w.norm :=
  Nat.sInf_le ⟨w, hw, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  intro k Γ _ s hs
  classical
  have : Countable (FreeGroup (Fin k)) := freeGroup_countable k
  let x : ℕ → (FreeGroup (Fin k) → Bool) := fun i w => decide (FreeGroup.lift (s i) w = 1)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := x) (fun _ => Set.mem_univ _)
  have hlim_pt : ∀ w : FreeGroup (Fin k), ∀ᶠ j in atTop, x (φ j) w = L w := by
    intro w
    have h1 := (tendsto_pi_nhds.mp hφ_lim) w
    rw [nhds_discrete, tendsto_pure] at h1
    exact h1
  let N : Subgroup (FreeGroup (Fin k)) :=
    { carrier := {w | L w = true}
      one_mem' := by
        change L 1 = true
        obtain ⟨j, hj⟩ := (hlim_pt 1).exists
        rw [← hj]
        simp [x]
      mul_mem' := by
        intro u v hu hv
        change L (u * v) = true
        have hev := ((hlim_pt u).and (hlim_pt v)).and (hlim_pt (u * v))
        obtain ⟨j, ⟨hju, hjv⟩, hjuv⟩ := hev.exists
        have hu' : FreeGroup.lift (s (φ j)) u = 1 := by
          have : x (φ j) u = true := hju.trans hu
          simpa [x] using this
        have hv' : FreeGroup.lift (s (φ j)) v = 1 := by
          have : x (φ j) v = true := hjv.trans hv
          simpa [x] using this
        rw [← hjuv]
        simp [x, map_mul, hu', hv']
      inv_mem' := by
        intro u hu
        change L u⁻¹ = true
        have hev := (hlim_pt u).and (hlim_pt u⁻¹)
        obtain ⟨j, hju, hjui⟩ := hev.exists
        have hu' : FreeGroup.lift (s (φ j)) u = 1 := by
          have : x (φ j) u = true := hju.trans hu
          simpa [x] using this
        rw [← hjui]
        simp [x, map_inv, hu'] }
  have hN_norm : N.Normal := by
    constructor
    intro n hn g
    have hev := (hlim_pt n).and (hlim_pt (g * n * g⁻¹))
    obtain ⟨j, hjn, hjc⟩ := hev.exists
    have hn' : FreeGroup.lift (s (φ j)) n = 1 := by
      have : x (φ j) n = true := hjn.trans hn
      simpa [x] using this
    change L (g * n * g⁻¹) = true
    rw [← hjc]
    simp [x, map_mul, map_inv, hn']
  let Δ : Type := FreeGroup (Fin k) ⧸ N
  let t : Fin k → Δ := fun a => QuotientGroup.mk (FreeGroup.of a)
  have hlift_t : FreeGroup.lift t = QuotientGroup.mk' N := by
    ext a
    simp [t]
    rfl
  have ht_gen : Subgroup.closure (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro δ _
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N δ
    rw [← hlift_t]
    refine FreeGroup.induction_on (C := fun u => FreeGroup.lift t u ∈ Subgroup.closure (Set.range t))
      w ?_ ?_ ?_ ?_
    · rw [map_one]; exact one_mem _
    · intro a
      have hof : FreeGroup.lift t (FreeGroup.of a) = t a := by simp
      rw [hof]
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · intro a ha; rw [map_inv]; exact inv_mem ha
    · intro u v hu hv; rw [map_mul]; exact mul_mem hu hv
  have hwait_ex : ∀ R : ℕ, ∃ M : ℕ, ∀ j ≥ M, ∀ w : FreeGroup (Fin k),
      w.norm ≤ 2 * R → x (φ j) w = L w := by
    intro R
    have hfin := freeGroup_ball_finite k (2 * R)
    have hall : ∀ᶠ j in atTop, ∀ w ∈ hfin.toFinset, x (φ j) w = L w := by
      induction hfin.toFinset using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ hw => absurd hw (Finset.notMem_empty _)
      | insert a s _ ih =>
        filter_upwards [hlim_pt a, ih] with j hja hjs w hw
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact hja
        · exact hjs w hws
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hall
    refine ⟨M, fun j hj w hw => hM j hj w ?_⟩
    exact hfin.mem_toFinset.mpr hw
  choose Nwait hNwait using hwait_ex
  let J : ℕ → ℕ := Nat.rec 0 (fun R prev => max (prev + 1) (Nwait (R + 1)))
  have hJ0 : J 0 = 0 := rfl
  have hJ_succ : ∀ R, J (R + 1) = max (J R + 1) (Nwait (R + 1)) := fun _ => rfl
  have hJ_mono : StrictMono J := strictMono_nat_of_lt_succ fun R => by
    rw [hJ_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self (J R)) (le_max_left _ _)
  have hJ_ge : ∀ R, R ≤ J R := hJ_mono.id_le
  have hJ_agree : ∀ R j, J R ≤ j → ∀ w : FreeGroup (Fin k),
      w.norm ≤ 2 * R → (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1) := by
    intro R j hj w hw
    have hxL : x (φ j) w = L w := by
      cases R with
      | zero =>
        have hw0 : w.norm = 0 := Nat.eq_zero_of_le_zero hw
        have hw1 : w = 1 := FreeGroup.norm_eq_zero.mp hw0
        subst hw1
        have h1 : L 1 = true := N.one_mem'
        simp [x, h1]
      | succ R =>
        have hj' : Nwait (R + 1) ≤ j := le_trans (le_max_right _ _) hj
        exact hNwait (R + 1) j hj' w hw
    have hL_iff : L w = true ↔ FreeGroup.lift t w = 1 := by
      rw [hlift_t]
      change w ∈ N ↔ (QuotientGroup.mk w : Δ) = 1
      exact (QuotientGroup.eq_one_iff w).symm
    have hx_iff : x (φ j) w = true ↔ FreeGroup.lift (s (φ j)) w = 1 := by
      simp [x]
    rw [← hx_iff, hxL, hL_iff]
  have hr_ex : ∀ j, ∃ R, j < J (R + 1) := fun j =>
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hJ_ge (j + 1))⟩
  let r : ℕ → ℕ := fun j => Nat.find (hr_ex j)
  have hr_le : ∀ j, J (r j) ≤ j := by
    intro j
    cases h : r j with
    | zero => rw [hJ0]; exact Nat.zero_le j
    | succ m =>
      have hmin : ¬ j < J (m + 1) := Nat.find_min (hr_ex j) (by
        change m < r j; rw [h]; exact Nat.lt_succ_self m)
      exact Nat.le_of_not_lt hmin
  have hr_tend : Tendsto r atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨J R, fun j hj => ?_⟩
    have hlt : J R < J (r j + 1) := lt_of_le_of_lt hj (Nat.find_spec (hr_ex j))
    have hRlt : R < r j + 1 := hJ_mono.lt_iff_lt.mp hlt
    omega
  choose rep hrep_lift hrep_norm using fun δ : Δ => exists_min_word t ht_gen δ
  refine ⟨φ, hφ_mono, Δ, inferInstance, t, ht_gen, r, hr_tend, fun j => ?_⟩
  let f : Δ → Γ (φ j) := fun δ => FreeGroup.lift (s (φ j)) (rep δ)
  have hagree := hJ_agree (r j) j (hr_le j)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro δ hδ
    have hnorm : (rep δ).norm ≤ r j := by rw [hrep_norm δ]; exact hδ
    exact le_trans (wordNorm_le_of_lift (s (φ j)) rfl) hnorm
  · intro δ₁ hδ₁ δ₂ hδ₂ hf
    have hnorm12 : (rep δ₁ * (rep δ₂)⁻¹).norm ≤ 2 * r j := by
      calc (rep δ₁ * (rep δ₂)⁻¹).norm
          ≤ (rep δ₁).norm + (rep δ₂)⁻¹.norm := FreeGroup.norm_mul_le _ _
        _ = (rep δ₁).norm + (rep δ₂).norm := by rw [FreeGroup.norm_inv_eq]
        _ ≤ r j + r j := add_le_add (by rw [hrep_norm]; exact hδ₁) (by rw [hrep_norm]; exact hδ₂)
        _ = 2 * r j := (two_mul (r j)).symm
    have hker_j : FreeGroup.lift (s (φ j)) (rep δ₁ * (rep δ₂)⁻¹) = 1 := by
      rw [map_mul, map_inv]
      exact mul_inv_eq_one.mpr hf
    have hker_t : FreeGroup.lift t (rep δ₁ * (rep δ₂)⁻¹) = 1 := (hagree _ hnorm12).mp hker_j
    rw [map_mul, map_inv, hrep_lift δ₁, hrep_lift δ₂] at hker_t
    exact mul_inv_eq_one.mp hker_t
  · intro g hg
    obtain ⟨u, hu_lift, hu_norm⟩ := exists_min_word (s (φ j)) (hs (φ j)) g
    let δ : Δ := FreeGroup.lift t u
    have hδ_ball : δ ∈ ball t (r j) := by
      have h1 : wordNorm t δ ≤ u.norm := wordNorm_le_of_lift t rfl
      have h2 : u.norm ≤ r j := by rw [hu_norm]; exact hg
      exact le_trans h1 h2
    refine ⟨δ, hδ_ball, ?_⟩
    have hnorm_wu : (rep δ * u⁻¹).norm ≤ 2 * r j := by
      calc (rep δ * u⁻¹).norm
          ≤ (rep δ).norm + u⁻¹.norm := FreeGroup.norm_mul_le _ _
        _ = (rep δ).norm + u.norm := by rw [FreeGroup.norm_inv_eq]
        _ ≤ r j + r j := add_le_add (by rw [hrep_norm]; exact hδ_ball) (by rw [hu_norm]; exact hg)
        _ = 2 * r j := (two_mul (r j)).symm
    have hker_t : FreeGroup.lift t (rep δ * u⁻¹) = 1 := by
      rw [map_mul, map_inv, hrep_lift δ]
      exact mul_inv_cancel δ
    have hker_j : FreeGroup.lift (s (φ j)) (rep δ * u⁻¹) = 1 := (hagree _ hnorm_wu).mpr hker_t
    rw [map_mul, map_inv, hu_lift] at hker_j
    exact mul_inv_eq_one.mp hker_j
  · intro δ₁ δ₂ h12
    have hprod_le : wordNorm t (δ₁ * δ₂⁻¹) ≤ r j := by
      have hl : FreeGroup.lift t (rep δ₁ * (rep δ₂)⁻¹) = δ₁ * δ₂⁻¹ := by
        rw [map_mul, map_inv, hrep_lift δ₁, hrep_lift δ₂]
      calc wordNorm t (δ₁ * δ₂⁻¹)
          ≤ (rep δ₁ * (rep δ₂)⁻¹).norm := wordNorm_le_of_lift t hl
        _ ≤ (rep δ₁).norm + (rep δ₂)⁻¹.norm := FreeGroup.norm_mul_le _ _
        _ = wordNorm t δ₁ + wordNorm t δ₂ := by
              rw [FreeGroup.norm_inv_eq, hrep_norm δ₁, hrep_norm δ₂]
        _ ≤ r j := h12
    have hnorm3 : (rep (δ₁ * δ₂⁻¹) * (rep δ₁ * (rep δ₂)⁻¹)⁻¹).norm ≤ 2 * r j := by
      calc (rep (δ₁ * δ₂⁻¹) * (rep δ₁ * (rep δ₂)⁻¹)⁻¹).norm
          ≤ (rep (δ₁ * δ₂⁻¹)).norm + (rep δ₁ * (rep δ₂)⁻¹)⁻¹.norm := FreeGroup.norm_mul_le _ _
        _ = wordNorm t (δ₁ * δ₂⁻¹) + (rep δ₁ * (rep δ₂)⁻¹).norm := by
              rw [hrep_norm, FreeGroup.norm_inv_eq]
        _ ≤ r j + (wordNorm t δ₁ + wordNorm t δ₂) := by
              refine add_le_add hprod_le ?_
              calc (rep δ₁ * (rep δ₂)⁻¹).norm
                  ≤ (rep δ₁).norm + (rep δ₂)⁻¹.norm := FreeGroup.norm_mul_le _ _
                _ = wordNorm t δ₁ + wordNorm t δ₂ := by
                      rw [FreeGroup.norm_inv_eq, hrep_norm δ₁, hrep_norm δ₂]
        _ ≤ r j + r j := add_le_add le_rfl h12
        _ = 2 * r j := (two_mul (r j)).symm
    have hker_t : FreeGroup.lift t (rep (δ₁ * δ₂⁻¹) * (rep δ₁ * (rep δ₂)⁻¹)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, hrep_lift, hrep_lift, hrep_lift]
      exact mul_inv_cancel (δ₁ * δ₂⁻¹)
    have hker_j : FreeGroup.lift (s (φ j)) (rep (δ₁ * δ₂⁻¹) * (rep δ₁ * (rep δ₂)⁻¹)⁻¹) = 1 :=
      (hagree _ hnorm3).mpr hker_t
    rw [map_mul, map_inv, map_mul, map_inv] at hker_j
    exact mul_inv_eq_one.mp hker_j
