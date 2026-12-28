import OMAStatements.S_mo_267920_c2
import Mathlib

/-!
DISPROOF of `OMA.S_mo_267920_c2.main` (MathOverflow 267920, Q1, continuous case).

Counterexample (real scalars, `d = 1`, `X` = the real line):
* `E = ℓ^∞` (`FS`), `F = E*`, and `i = J ∘ aMap` where `J : E → E** = F*` is the canonical isometry and
  `aMap t = rho t • δ₀ + (rho t * t) • δ₁ + ∑ₖ 2⁻ᵏ Gₖ(t) • δₖ₊₂` is a wild arc: `rho` is the distance to
  the Cantor set `C`, and on `C` the functions `Gₖ` are the coordinates of a homeomorphism of `C`
  onto a countable product of Cantor sets (extended to the line by Tietze).
* `aMap` is continuous, injective and proper, hence a closed embedding; so `i` is a norm embedding.
* The difference set of the Cantor set is `[-1, 1]`.  Hence, near the point `phi⁻¹(0)`, the chords
  `aMap y - aMap y'` fill a box in `span (δ_{N+2}, …, δ_{N+n+2})` for every `n` and all large `N`,
  and any `n` functionals have a common non-zero kernel vector in that box: no finite family of
  evaluations is injective on any neighbourhood of that point.
The same arc lives in `ℓ²` as well, so nothing depends on the particular Banach space chosen here.
-/

namespace MO267920
open Set Topology

/-- A kernel vector of an `n × (n+1)` real matrix, normalised to sup-norm at most 1. -/
theorem ker_vec (n : ℕ) (M : Fin n → Fin (n + 1) → ℝ) :
    ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ (∀ k, |v k| ≤ 1) ∧ ∀ j, ∑ k, M j k * v k = 0 := by
  have hlt : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Fin (n + 1) → ℝ) := by simp
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of M)) hlt
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · exact smul_ne_zero (inv_ne_zero hnw.ne') hw0
  · intro k
    have h1 : |w k| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w k
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    rw [inv_mul_le_iff₀ hnw]; simpa using h1
  · intro j
    have h2 : ∑ k, M j k * w k = 0 := by
      have := congrFun (LinearMap.mem_ker.1 hw) j
      simpa [Matrix.mulVec, dotProduct] using this
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ k, M j k * (‖w‖⁻¹ * w k) = ‖w‖⁻¹ * ∑ k, M j k * w k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = 0 := by rw [h2, mul_zero]

/-- The point of the middle-thirds Cantor set with prescribed binary digits. -/
noncomputable def xd (b : ℕ → Bool) : ℝ := Real.ofDigits (fun j => cond (b j) (2 : Fin 3) 0)

theorem xd_continuous : Continuous xd :=
  Continuous.comp Real.continuous_ofDigits (by fun_prop)

theorem xd_injective : Function.Injective xd := by
  intro b b' h
  have key := ofDigits_zero_two_sequence_unique
    (a := fun j => cond (b j) (2 : Fin 3) 0) (b := fun j => cond (b' j) (2 : Fin 3) 0)
    (by intro n; show cond (b n) (2 : Fin 3) 0 ≠ 1; generalize b n = c; cases c <;> decide)
    (by intro n; show cond (b' n) (2 : Fin 3) 0 ≠ 1; generalize b' n = c; cases c <;> decide) h
  funext j
  have hj : cond (b j) (2 : Fin 3) 0 = cond (b' j) (2 : Fin 3) 0 := congrFun key j
  revert hj
  generalize b j = c
  generalize b' j = c'
  cases c <;> cases c' <;> decide

theorem xd_mem (b : ℕ → Bool) : xd b ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- Thickness: the difference set of the Cantor set is all of `[-1, 1]`. -/
theorem xd_thick (y : ℝ) (hy : |y| ≤ 1) : ∃ b b' : ℕ → Bool, xd b - xd b' = y := by
  have hz : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    rw [abs_le] at hy; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num) hz
  refine ⟨fun j => decide (d j = 2), fun j => decide (d j = 0), ?_⟩
  have h1 : Real.ofDigits (fun _ : ℕ => Fin.last 2) = 1 := Real.ofDigits_const_last_eq_one 2
  have hterm : ∀ j, Real.ofDigitsTerm (fun j => cond (decide (d j = 2)) (2 : Fin 3) 0) j
      - Real.ofDigitsTerm (fun j => cond (decide (d j = 0)) (2 : Fin 3) 0) j
      = 2 * Real.ofDigitsTerm d j - Real.ofDigitsTerm (fun _ : ℕ => Fin.last 2) j := by
    intro j
    have hc : d j = 0 ∨ d j = 1 ∨ d j = 2 := by
      generalize d j = e; revert e; decide
    simp only [Real.ofDigitsTerm]
    rcases hc with h | h | h <;> simp [h, Fin.last] <;> ring
  have e1 := Summable.tsum_sub
    (Real.summable_ofDigitsTerm (digits := fun j => cond (decide (d j = 2)) (2 : Fin 3) 0))
    (Real.summable_ofDigitsTerm (digits := fun j => cond (decide (d j = 0)) (2 : Fin 3) 0))
  have e2 := Summable.tsum_sub ((Real.summable_ofDigitsTerm (digits := d)).mul_left 2)
    (Real.summable_ofDigitsTerm (digits := fun _ : ℕ => Fin.last 2))
  have e3 : ∑' j, 2 * Real.ofDigitsTerm d j = 2 * ∑' j, Real.ofDigitsTerm d j := tsum_mul_left
  have e4 : ∑' j, (Real.ofDigitsTerm (fun j => cond (decide (d j = 2)) (2 : Fin 3) 0) j
      - Real.ofDigitsTerm (fun j => cond (decide (d j = 0)) (2 : Fin 3) 0) j)
      = ∑' j, (2 * Real.ofDigitsTerm d j - Real.ofDigitsTerm (fun _ : ℕ => Fin.last 2) j) :=
    tsum_congr hterm
  have hd' : ∑' j, Real.ofDigitsTerm d j = (y + 1) / 2 := hd
  have h1' : ∑' j, Real.ofDigitsTerm (fun _ : ℕ => Fin.last 2) j = 1 := h1
  show (∑' j, Real.ofDigitsTerm (fun j => cond (decide (d j = 2)) (2 : Fin 3) 0) j)
      - ∑' j, Real.ofDigitsTerm (fun j => cond (decide (d j = 0)) (2 : Fin 3) 0) j = y
  linarith [e1, e2, e3, e4, hd', h1']

/-- The homeomorphism between the Cantor set and the space of bit matrices. -/
noncomputable def phi : cantorSet ≃ₜ (ℕ → ℕ → Bool) :=
  cantorSetHomeomorphNatToBool.trans cantorSpaceHomeomorphNatToCantorSpace

/-- Tietze: the coordinate functions of the Cantor set extend to the whole line with values in
`[0, 1]`. -/
theorem exists_G : ∃ G : ℕ → C(ℝ, ℝ), (∀ k t, G k t ∈ Icc (0 : ℝ) 1) ∧
    ∀ k (s : cantorSet), G k s = xd (phi s k) := by
  have h : ∀ k : ℕ, ∃ g : C(ℝ, ℝ), (∀ t, g t ∈ Icc (0 : ℝ) 1) ∧
      ∀ s : cantorSet, g s = xd (phi s k) := by
    intro k
    let f : C(cantorSet, ℝ) :=
      ⟨fun s => xd (phi s k), xd_continuous.comp ((continuous_apply k).comp phi.continuous)⟩
    obtain ⟨g, hg, hgf⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed f
      (t := Icc (0 : ℝ) 1) (fun s => xd_mem _) ⟨0, by simp⟩ isClosed_cantorSet
    exact ⟨g, hg, fun s => by
      have := congrArg (fun q : C(cantorSet, ℝ) => q s) hgf
      simpa [f] using this⟩
  choose G hG1 hG2 using h
  exact ⟨G, hG1, hG2⟩

/-- Basic neighbourhoods of the zero matrix of bits: only finitely many rows are constrained. -/
theorem nbhd_zero_pi (V : Set (ℕ → ℕ → Bool)) (hV : IsOpen V) (h0 : (fun _ _ => false) ∈ V) :
    ∃ N : ℕ, ∀ w : ℕ → ℕ → Bool, (∀ k < N, w k = fun _ => false) → w ∈ V := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hV _ h0
  refine ⟨I.sup id + 1, fun w hw => hsub ?_⟩
  intro k hk
  have hk' : k < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.1 hk))
  rw [hw k hk']
  exact (hu k (Finset.mem_coe.1 hk)).2

/-- The Banach space of bounded real sequences (sup norm). -/
abbrev FS : Type := BoundedContinuousFunction ℕ ℝ

/-- Coordinate functionals on `FS`. -/
noncomputable def ev (k : ℕ) : FS →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ k

theorem norm_ev_le (k : ℕ) : ‖ev k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by
    simpa [ev] using f.norm_coe_le_norm k)

/-- Unit sequences in `FS`. -/
noncomputable def dl (k : ℕ) : FS :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Pi.single k (1 : ℝ)) 1 (fun l => by
    by_cases h : l = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h])

theorem ev_dl (k l : ℕ) : ev k (dl l) = if k = l then 1 else 0 := by
  simp [ev, dl, Pi.single_apply]

theorem ev_apply (k : ℕ) (f : FS) : ev k f = f k := rfl

theorem dl_apply (l k : ℕ) : dl l k = if k = l then 1 else 0 := by
  simpa [ev] using ev_dl k l

theorem norm_dl_le (k : ℕ) : ‖dl k‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro l
  rw [dl_apply]; split_ifs <;> simp

/-- Tietze extensions of the Cantor coordinates. -/
noncomputable def G : ℕ → C(ℝ, ℝ) := Classical.choose exists_G

theorem G_mem (k : ℕ) (t : ℝ) : G k t ∈ Icc (0 : ℝ) 1 := (Classical.choose_spec exists_G).1 k t

theorem G_cantor (k : ℕ) (s : cantorSet) : G k s = xd (phi s k) :=
  (Classical.choose_spec exists_G).2 k s

/-- Distance to the Cantor set. -/
noncomputable def rho (t : ℝ) : ℝ := Metric.infDist t cantorSet

theorem rho_continuous : Continuous rho := Metric.continuous_infDist_pt _

theorem rho_eq_zero_iff (t : ℝ) : rho t = 0 ↔ t ∈ cantorSet :=
  (isClosed_cantorSet.mem_iff_infDist_zero ⟨0, zero_mem_cantorSet⟩).symm

theorem rho_ge (t : ℝ) : |t| - 1 ≤ rho t := by
  rw [rho, Metric.le_infDist ⟨0, zero_mem_cantorSet⟩]
  intro c hc
  have hc' := cantorSet_subset_unitInterval hc
  rw [Real.dist_eq]
  have := abs_sub_abs_le_abs_sub t c
  rw [abs_of_nonneg hc'.1] at this
  linarith [hc'.2]

/-- The terms of the series. -/
noncomputable def term (k : ℕ) (t : ℝ) : FS := ((1 / 2 : ℝ) ^ k * G k t) • dl (k + 2)

theorem term_norm_le (k : ℕ) (t : ℝ) : ‖term k t‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hG := G_mem k t
  rw [term, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k), abs_of_nonneg hG.1]
  calc (1 / 2 : ℝ) ^ k * G k t * ‖dl (k + 2)‖ ≤ (1 / 2 : ℝ) ^ k * 1 * 1 := by
        gcongr
        · exact hG.2
        · exact norm_dl_le _
    _ = (1 / 2 : ℝ) ^ k := by ring

theorem summable_term (t : ℝ) : Summable (fun k : ℕ => term k t) :=
  Summable.of_norm_bounded summable_geometric_two (fun k => term_norm_le k t)

/-- The wild arc in the Banach space `FS`: off the Cantor set it is a graph over the line, on the
Cantor set it runs through an infinite product of Cantor sets. -/
noncomputable def aMap (t : ℝ) : FS := rho t • dl 0 + (rho t * t) • dl 1 + ∑' k : ℕ, term k t

theorem aMap_continuous : Continuous aMap :=
  show Continuous (fun t : ℝ => rho t • dl 0 + (rho t * t) • dl 1 + ∑' k : ℕ, term k t) from
  ((rho_continuous.smul continuous_const).add
    ((rho_continuous.mul continuous_id).smul continuous_const)).add
    (continuous_tsum (f := term)
      (fun k => show Continuous (fun t : ℝ => ((1 / 2 : ℝ) ^ k * G k t) • dl (k + 2)) from
        (continuous_const.mul (G k).continuous).smul continuous_const)
      summable_geometric_two (fun k t => term_norm_le k t))

theorem apply_aMap (f : FS →L[ℝ] ℝ) (t : ℝ) :
    f (aMap t) = rho t * f (dl 0) + rho t * t * f (dl 1)
      + ∑' k : ℕ, (1 / 2 : ℝ) ^ k * G k t * f (dl (k + 2)) := by
  rw [aMap, map_add, map_add, map_smul, map_smul, f.map_tsum (summable_term t)]
  simp only [term, map_smul, smul_eq_mul]

theorem aMap_coords (t : ℝ) : aMap t 0 = rho t ∧ aMap t 1 = rho t * t ∧
    ∀ k, aMap t (k + 2) = (1 / 2 : ℝ) ^ k * G k t := by
  have h0 : ∀ k : ℕ, ¬ (0 = k + 2) := fun k => by omega
  have h1 : ∀ k : ℕ, ¬ (1 = k + 2) := fun k => by omega
  refine ⟨?_, ?_, fun k => ?_⟩
  · have h := apply_aMap (ev 0) t
    simpa [ev_apply, dl_apply, h0] using h
  · have h := apply_aMap (ev 1) t
    simpa [ev_apply, dl_apply, h1] using h
  · have h := apply_aMap (ev (k + 2)) t
    have e0 : ¬ (k + 2 = 0) := by omega
    have e1 : ¬ (k + 2 = 1) := by omega
    rw [tsum_eq_single k (fun k' hk' => by simp [ev_apply, dl_apply, Ne.symm hk'])] at h
    simpa [ev_apply, dl_apply, e0, e1] using h

theorem aMap_injective : Function.Injective aMap := by
  intro t t' h
  obtain ⟨a0, a1, a2⟩ := aMap_coords t
  obtain ⟨b0, b1, b2⟩ := aMap_coords t'
  have e0 : rho t = rho t' := by rw [← a0, ← b0, h]
  have e1 : rho t * t = rho t' * t' := by rw [← a1, ← b1, h]
  have e2 : ∀ k, G k t = G k t' := by
    intro k
    have h3 : aMap t (k + 2) = aMap t' (k + 2) := by rw [h]
    rw [a2 k, b2 k] at h3
    exact mul_left_cancel₀ (by positivity) h3
  by_cases hz : rho t = 0
  · have ht : t ∈ cantorSet := (rho_eq_zero_iff t).1 hz
    have ht' : t' ∈ cantorSet := (rho_eq_zero_iff t').1 (e0 ▸ hz)
    have h2 : phi ⟨t, ht⟩ = phi ⟨t', ht'⟩ := by
      funext k
      apply xd_injective
      rw [← G_cantor k ⟨t, ht⟩, ← G_cantor k ⟨t', ht'⟩]
      exact e2 k
    exact congrArg Subtype.val (phi.injective h2)
  · rw [← e0] at e1
    exact mul_left_cancel₀ hz e1

/-- The arc is a closed embedding of the line (it is proper: its norm dominates `|t| - 1`). -/
theorem aMap_isClosedEmbedding : Topology.IsClosedEmbedding aMap := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap aMap_continuous
    aMap_injective ?_
  refine IsProperMap.isClosedMap ?_
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨aMap_continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : FS)).1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage aMap_continuous) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨R + 1, fun t ht => ?_⟩
  have h1 : ‖aMap t‖ ≤ R := by simpa using hR ht
  have h2 : |rho t| ≤ ‖aMap t‖ := by
    have := (aMap t).norm_coe_le_norm 0
    rwa [(aMap_coords t).1, Real.norm_eq_abs] at this
  have h3 := rho_ge t
  have h4 := le_abs_self (rho t)
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  linarith

/-- The chord between two Cantor points whose bit matrices differ only in a window of rows. -/
theorem diff_formula (s s' : cantorSet) (N n : ℕ) (v : Fin (n + 1) → ℝ)
    (hout : ∀ k, ¬ (N ≤ k ∧ k < N + (n + 1)) → phi s k = phi s' k)
    (hwin : ∀ l : Fin (n + 1), xd (phi s (N + l)) - xd (phi s' (N + l)) = v l) :
    aMap s - aMap s' = ∑ l : Fin (n + 1), ((1 / 2 : ℝ) ^ (N + (l : ℕ)) * v l) • dl (N + l + 2) := by
  have hr : rho s = 0 := (rho_eq_zero_iff _).2 s.2
  have hr' : rho s' = 0 := (rho_eq_zero_iff _).2 s'.2
  have hterm : ∀ k, term k s - term k s'
      = ((1 / 2 : ℝ) ^ k * (xd (phi s k) - xd (phi s' k))) • dl (k + 2) := fun k => by
    rw [term, term, G_cantor, G_cantor, mul_sub]
    exact (sub_smul _ _ _).symm
  have e1 : aMap s - aMap s' = ∑' k : ℕ, (term k s - term k s') := by
    rw [Summable.tsum_sub (summable_term s) (summable_term s'), aMap, aMap, hr, hr']
    simp only [zero_smul, zero_mul, zero_add]
  rw [e1, tsum_eq_sum (s := Finset.Ico N (N + (n + 1))) (fun k hk => by
    rw [hterm, hout k (fun h => hk (Finset.mem_Ico.2 h)), sub_self, mul_zero, zero_smul])]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [hterm, hwin l]

/-- The bad point: near `phi⁻¹(0)` every finite family of functionals identifies two points. -/
theorem bad (U : Set ℝ) (hU : IsOpen U)
    (h0 : ((phi.symm (fun _ _ => false) : cantorSet) : ℝ) ∈ U)
    (n : ℕ) (f : Fin n → (FS →L[ℝ] ℝ)) :
    ∃ y ∈ U, ∃ y' ∈ U, y ≠ y' ∧ ∀ j, f j (aMap y) = f j (aMap y') := by
  have hV : IsOpen {w : ℕ → ℕ → Bool | ((phi.symm w : cantorSet) : ℝ) ∈ U} :=
    hU.preimage (continuous_subtype_val.comp phi.symm.continuous)
  obtain ⟨N, hN⟩ := nbhd_zero_pi _ hV h0
  obtain ⟨v, hv0, hv1, hv⟩ :=
    ker_vec n (fun j l => (1 / 2 : ℝ) ^ (N + (l : ℕ)) * f j (dl (N + l + 2)))
  choose b b' hb using fun l : Fin (n + 1) => xd_thick (v l) (hv1 l)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → Bool, ∀ k, w k =
      if h : N ≤ k ∧ k < N + (n + 1) then b ⟨k - N, by omega⟩ else fun _ => false :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → ℕ → Bool, ∀ k, w' k =
      if h : N ≤ k ∧ k < N + (n + 1) then b' ⟨k - N, by omega⟩ else fun _ => false :=
    ⟨_, fun _ => rfl⟩
  have hwin : ∀ l : Fin (n + 1), xd (w (N + l)) - xd (w' (N + l)) = v l := by
    intro l
    have hl' := l.isLt
    have hl : N ≤ N + (l : ℕ) ∧ N + (l : ℕ) < N + (n + 1) := ⟨by omega, by omega⟩
    have e : (⟨N + (l : ℕ) - N, by omega⟩ : Fin (n + 1)) = l := Fin.ext (by simp)
    rw [hw, hw', dif_pos hl, dif_pos hl, e]
    exact hb l
  have hout : ∀ k, ¬ (N ≤ k ∧ k < N + (n + 1)) → w k = w' k := by
    intro k hk
    rw [hw, hw', dif_neg hk, dif_neg hk]
  have hwU : ∀ w0 : ℕ → ℕ → Bool, (∀ k, k < N → w0 k = fun _ => false) →
      ((phi.symm w0 : cantorSet) : ℝ) ∈ U := fun w0 h => hN w0 h
  have hdiff := diff_formula (phi.symm w) (phi.symm w') N n v
    (fun k hk => by rw [phi.apply_symm_apply, phi.apply_symm_apply]; exact hout k hk)
    (fun l => by rw [phi.apply_symm_apply, phi.apply_symm_apply]; exact hwin l)
  refine ⟨(phi.symm w : cantorSet), hwU w (fun k hk => ?_), (phi.symm w' : cantorSet),
    hwU w' (fun k hk => ?_), ?_, fun j => ?_⟩
  · have hk' : ¬ (N ≤ k ∧ k < N + (n + 1)) := by omega
    rw [hw, dif_neg hk']
  · have hk' : ¬ (N ≤ k ∧ k < N + (n + 1)) := by omega
    rw [hw', dif_neg hk']
  · intro heq
    have hww : w = w' := phi.symm.injective (Subtype.ext heq)
    apply hv0
    funext l
    have h5 := hwin l
    rw [hww, sub_self] at h5
    simpa using h5.symm
  · have hvj := hv j
    beta_reduce at hvj
    have h1 : f j (aMap (phi.symm w : cantorSet)) - f j (aMap (phi.symm w' : cantorSet)) = 0 := by
      rw [← map_sub, hdiff, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← hvj]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    linarith

end MO267920

/-- **Disproof.**  Take `X` the line, `F` the dual of `ℓ^∞` and `i` the canonical isometric embedding
into the bidual composed with the wild arc `aMap`.  Then `i` is a (closed) topological embedding
for the norm topology, but near the bad point no finite family of evaluations is injective. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267920_c2.main) := by
  intro h
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have key : ∀ (x : MO267920.FS) (g : StrongDual ℝ MO267920.FS),
      NormedSpace.inclusionInDoubleDualLi ℝ x g = g x := fun x g => rfl
  have hi : Topology.IsEmbedding (fun x : EuclideanSpace ℝ (Fin 1) =>
      (NormedSpace.inclusionInDoubleDualLi ℝ (MO267920.aMap (e x)) :
        StrongDual ℝ MO267920.FS →L[ℝ] ℝ)) :=
    (NormedSpace.inclusionInDoubleDualLi (E := MO267920.FS) ℝ).isometry.isEmbedding.comp
      (MO267920.aMap_isClosedEmbedding.isEmbedding.comp e.isEmbedding)
  obtain ⟨U, hU, hxU, n, f, hemb⟩ := h ℝ 1 (EuclideanSpace ℝ (Fin 1)) (StrongDual ℝ MO267920.FS) _ hi
    (e.symm ((MO267920.phi.symm (fun _ _ => false) : cantorSet) : ℝ))
  obtain ⟨y, hy, y', hy', hne, heq⟩ := MO267920.bad (e.symm ⁻¹' U)
    (hU.preimage e.symm.continuous) hxU n f
  have hinj := hemb.injective (a₁ := ⟨e.symm y, hy⟩) (a₂ := ⟨e.symm y', hy'⟩)
    (funext fun j => by
      show NormedSpace.inclusionInDoubleDualLi ℝ (MO267920.aMap (e (e.symm y))) (f j)
        = NormedSpace.inclusionInDoubleDualLi ℝ (MO267920.aMap (e (e.symm y'))) (f j)
      rw [e.apply_symm_apply, e.apply_symm_apply, key, key]
      exact heq j)
  exact hne (e.symm.injective (congrArg Subtype.val hinj))
