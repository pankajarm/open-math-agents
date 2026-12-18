import OMAStatements.S_mo_491347
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_491347

open OMA.S_mo_491347 Filter Topology

/-! ### Part 1: `SchwartzPairingConverges H c ↔ IsTemperedCoeff H c` -/

lemma part1_mpr {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ)
    (hc : IsTemperedCoeff H c) : SchwartzPairingConverges H c := by
  rcases hc with ⟨C, D, hC, hc_bound⟩
  rcases H.xi_sq_summable with ⟨d₀, hsum⟩
  intro f hf
  rcases hf (d₀ + D) with ⟨Cf, hCf, hf_bound⟩
  refine Summable.of_norm_bounded (g := fun x => (Cf * C) * (H.vol x * (H.xi x) ^ 2 / (1 + H.sigma x) ^ d₀))
    (hsum.mul_left (Cf * C)) ?_
  intro x
  have h1s : 0 < 1 + H.sigma x := by linarith [H.sigma_nonneg x]
  have hvol : 0 < H.vol x := H.vol_pos x
  have hxi : 0 < H.xi x := H.xi_pos x
  calc ‖(H.vol x : ℂ) * f x * c x‖
      = ‖(H.vol x : ℂ)‖ * ‖f x‖ * ‖c x‖ := by rw [norm_mul, norm_mul]
    _ = H.vol x * ‖f x‖ * ‖c x‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hvol)]
    _ ≤ H.vol x * (Cf * H.xi x / (1 + H.sigma x) ^ (d₀ + D)) * (C * H.xi x * (1 + H.sigma x) ^ D) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hf_bound x) (le_of_lt hvol)
        · exact hc_bound x
        · exact norm_nonneg _
        · positivity
    _ = Cf * C * (H.vol x * (H.xi x) ^ 2 / (1 + H.sigma x) ^ d₀) := by
        rw [pow_add]
        field_simp [ne_of_gt h1s]

lemma part1_mp {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ)
    (hconv : SchwartzPairingConverges H c) : IsTemperedCoeff H c := by
  classical
  by_contra hnot
  rcases H.vol_xi_sq_lower with ⟨c₀, d₁, hc₀, hlow⟩
  -- Build an injective sequence `seq : ℕ → X` witnessing failure of temperedness.
  have hstep : ∀ (k : ℕ) (S : Finset X),
      ∃ x : X, x ∉ S ∧
        ((k + 1 : ℝ) / c₀) * H.xi x * (1 + H.sigma x) ^ (k + d₁) < ‖c x‖ := by
    intro k S
    let M : ℝ := max ((k + 1 : ℝ) / c₀) (∑ y ∈ S, ‖c y‖ / H.xi y)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have hnotM : ¬ ∀ x : X, ‖c x‖ ≤ M * H.xi x * (1 + H.sigma x) ^ (k + d₁) :=
      fun hall => hnot ⟨M, k + d₁, hM_nn, hall⟩
    push Not at hnotM
    rcases hnotM with ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · intro hxS
      have h1s : 1 ≤ (1 + H.sigma x) ^ (k + d₁) :=
        one_le_pow₀ (by linarith [H.sigma_nonneg x])
      have hle_sum : ‖c x‖ / H.xi x ≤ ∑ y ∈ S, ‖c y‖ / H.xi y :=
        Finset.single_le_sum (fun y _ => div_nonneg (norm_nonneg _) (le_of_lt (H.xi_pos y))) hxS
      have hle_M : ‖c x‖ / H.xi x ≤ M := hle_sum.trans (le_max_right _ _)
      have hcx : ‖c x‖ ≤ M * H.xi x := (div_le_iff₀ (H.xi_pos x)).mp hle_M
      have hcx2 : M * H.xi x ≤ M * H.xi x * (1 + H.sigma x) ^ (k + d₁) :=
        le_mul_of_one_le_right (mul_nonneg hM_nn (le_of_lt (H.xi_pos x))) h1s
      linarith
    · have hle : ((k + 1 : ℝ) / c₀) ≤ M := le_max_left _ _
      have h1s : 0 < (1 + H.sigma x) ^ (k + d₁) := by
        have : 0 < 1 + H.sigma x := by linarith [H.sigma_nonneg x]
        positivity
      have hmul : ((k + 1 : ℝ) / c₀) * H.xi x * (1 + H.sigma x) ^ (k + d₁) ≤
          M * H.xi x * (1 + H.sigma x) ^ (k + d₁) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (le_of_lt (H.xi_pos x))) (le_of_lt h1s)
      linarith
  -- Construct `seq : ℕ → X` by recursion on `k`.
  let build : (k : ℕ) → { l : List X // ∃ hl : l.length = k, l.Nodup ∧
      ∀ (i : ℕ) (hi : i < k),
        ((i + 1 : ℝ) / c₀) * H.xi (l.get ⟨i, hl.symm ▸ hi⟩) *
          (1 + H.sigma (l.get ⟨i, hl.symm ▸ hi⟩)) ^ (i + d₁) <
        ‖c (l.get ⟨i, hl.symm ▸ hi⟩)‖ } :=
    Nat.rec
      ⟨[], rfl, List.nodup_nil, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      (fun k prev => by
        let l := prev.1
        have hl : l.length = k := prev.2.choose
        have hnd : l.Nodup := prev.2.choose_spec.1
        have hspec := prev.2.choose_spec.2
        let S : Finset X := l.toFinset
        let x := Classical.choose (hstep k S)
        have hx := Classical.choose_spec (hstep k S)
        have hx_not_mem : x ∉ l := fun h => hx.1 (List.mem_toFinset.mpr h)
        refine ⟨l ++ [x], by simp [hl], ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton x, fun y hy z hz => ?_⟩
          rw [List.mem_singleton.mp hz]
          exact fun h => hx_not_mem (h ▸ hy)
        · intro i hi
          by_cases hik : i < k
          · have hget : (l ++ [x]).get ⟨i, by simp [hl]; omega⟩ =
                l.get ⟨i, hl.symm ▸ hik⟩ := by
              simp [List.getElem_append_left (hl.symm ▸ hik)]
            rw [hget]
            exact hspec i hik
          · have hik_eq : i = k := by omega
            subst i
            have hget : (l ++ [x]).get ⟨k, by simp [hl]⟩ = x := by
              simp [hl]
            rw [hget]
            exact hx.2)
  have hbuild_len : ∀ k, (build k).1.length = k := fun k => (build k).2.choose
  have hbuild_init : ∀ (k m : ℕ) (hkm : k ≤ m) (i : ℕ) (hi : i < k),
      (build m).1.get ⟨i, by rw [hbuild_len m]; omega⟩ =
        (build k).1.get ⟨i, by rw [hbuild_len k]; omega⟩ := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m hkm' ih =>
      have hkm'' : k ≤ m := hkm'
      intro i hi
      have hget : (build (m + 1)).1.get ⟨i, by rw [hbuild_len (m + 1)]; omega⟩ =
          (build m).1.get ⟨i, by rw [hbuild_len m]; omega⟩ := by
        change ((build m).1 ++ [_]).get ⟨i, _⟩ = (build m).1.get ⟨i, _⟩
        simp [List.getElem_append_left (by rw [hbuild_len m]; omega : i < (build m).1.length)]
      rw [hget]
      exact ih i hi
  let seq : ℕ → X := fun k => (build (k + 1)).1.get ⟨k, by rw [hbuild_len (k + 1)]; omega⟩
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : seq i = (build (j + 1)).1.get ⟨i, by rw [hbuild_len (j + 1)]; omega⟩ :=
        (hbuild_init (i + 1) (j + 1) (by omega) i (by omega)).symm
      rw [hi] at hij
      have hnd := (build (j + 1)).2.choose_spec.1
      have heq := (List.nodup_iff_injective_get.mp hnd) hij
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · have hj : seq j = (build (i + 1)).1.get ⟨j, by rw [hbuild_len (i + 1)]; omega⟩ :=
        (hbuild_init (j + 1) (i + 1) (by omega) j (by omega)).symm
      rw [hj] at hij
      have hnd := (build (i + 1)).2.choose_spec.1
      have heq := (List.nodup_iff_injective_get.mp hnd) hij
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
  have hseq_spec : ∀ k : ℕ,
      ((k + 1 : ℝ) / c₀) * H.xi (seq k) * (1 + H.sigma (seq k)) ^ (k + d₁) < ‖c (seq k)‖ :=
    fun k => (build (k + 1)).2.choose_spec.2 k (Nat.lt_succ_self k)
  -- Define `f : X → ℂ` supported on `range seq`.
  let f : X → ℂ := fun y =>
    if h : ∃ k : ℕ, seq k = y then
      let k := Classical.choose h
      ((H.xi (seq k) / (1 + H.sigma (seq k)) ^ k : ℝ) : ℂ)
    else 0
  have hf_seq : ∀ k : ℕ, f (seq k) = ((H.xi (seq k) / (1 + H.sigma (seq k)) ^ k : ℝ) : ℂ) := by
    intro k
    have hex : ∃ m : ℕ, seq m = seq k := ⟨k, rfl⟩
    simp only [f, dif_pos hex]
    have hch : Classical.choose hex = k := hseq_inj (Classical.choose_spec hex)
    rw [hch]
  have hf_schwartz : IsHCSchwartz H f := by
    intro d
    let C : ℝ := 1 + ∑ k ∈ Finset.range d, (1 + H.sigma (seq k)) ^ d
    have hC_nn : 0 ≤ C := by
      have : ∀ k ∈ Finset.range d, 0 ≤ (1 + H.sigma (seq k)) ^ d := fun k _ => by
        have : 0 ≤ 1 + H.sigma (seq k) := by linarith [H.sigma_nonneg (seq k)]
        positivity
      have := Finset.sum_nonneg this
      linarith
    refine ⟨C, hC_nn, fun y => ?_⟩
    by_cases hy : ∃ k : ℕ, seq k = y
    · rcases hy with ⟨k, rfl⟩
      rw [hf_seq k, Complex.norm_real]
      have h1s : 1 ≤ 1 + H.sigma (seq k) := by linarith [H.sigma_nonneg (seq k)]
      have hpos : 0 ≤ H.xi (seq k) / (1 + H.sigma (seq k)) ^ k := by
        have := H.xi_pos (seq k); positivity
      rw [Real.norm_of_nonneg hpos]
      by_cases hkd : d ≤ k
      · have hpow : (1 + H.sigma (seq k)) ^ d ≤ (1 + H.sigma (seq k)) ^ k :=
          pow_le_pow_right₀ h1s hkd
        have h1 : H.xi (seq k) / (1 + H.sigma (seq k)) ^ k ≤
            H.xi (seq k) / (1 + H.sigma (seq k)) ^ d :=
          div_le_div_of_nonneg_left (le_of_lt (H.xi_pos _)) (by positivity) hpow
        have hC1 : 1 ≤ C := by
          have : 0 ≤ ∑ j ∈ Finset.range d, (1 + H.sigma (seq j)) ^ d :=
            Finset.sum_nonneg fun j _ => by
              have : 0 ≤ 1 + H.sigma (seq j) := by linarith [H.sigma_nonneg (seq j)]
              positivity
          linarith
        calc H.xi (seq k) / (1 + H.sigma (seq k)) ^ k
            ≤ 1 * H.xi (seq k) / (1 + H.sigma (seq k)) ^ d := by simpa using h1
          _ ≤ C * H.xi (seq k) / (1 + H.sigma (seq k)) ^ d :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC1 (le_of_lt (H.xi_pos _))) (by positivity)
      · have hlt : k < d := Nat.lt_of_not_ge hkd
        have hle_C : (1 + H.sigma (seq k)) ^ d ≤ C := by
          have hmem : k ∈ Finset.range d := Finset.mem_range.mpr hlt
          have hsum_ge : (1 + H.sigma (seq k)) ^ d ≤ ∑ j ∈ Finset.range d, (1 + H.sigma (seq j)) ^ d :=
            Finset.single_le_sum (f := fun j => (1 + H.sigma (seq j)) ^ d) (fun j _ => by
              have : 0 ≤ 1 + H.sigma (seq j) := by linarith [H.sigma_nonneg (seq j)]
              positivity) hmem
          linarith
        have h1pow : 1 ≤ (1 + H.sigma (seq k)) ^ k := one_le_pow₀ h1s
        calc H.xi (seq k) / (1 + H.sigma (seq k)) ^ k
            ≤ H.xi (seq k) := div_le_self (le_of_lt (H.xi_pos _)) h1pow
          _ = (1 + H.sigma (seq k)) ^ d * H.xi (seq k) / (1 + H.sigma (seq k)) ^ d := by
              field_simp [ne_of_gt (show 0 < 1 + H.sigma (seq k) by linarith)]
          _ ≤ C * H.xi (seq k) / (1 + H.sigma (seq k)) ^ d :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle_C (le_of_lt (H.xi_pos _))) (by positivity)
    · simp only [f, dif_neg hy, norm_zero]
      have : 0 ≤ 1 + H.sigma y := by linarith [H.sigma_nonneg y]
      have := H.xi_pos y
      positivity
  -- Now `hconv f hf_schwartz` implies `fun y => (H.vol y : ℂ) * f y * c y` is summable,
  -- so its norm along `seq` must tend to 0, contradicting `≥ 1` for all `k`!
  have hsum := hconv f hf_schwartz
  have hsum_seq : Summable (fun k : ℕ => (H.vol (seq k) : ℂ) * f (seq k) * c (seq k)) :=
    hsum.comp_injective hseq_inj
  have htend : Tendsto (fun k : ℕ => ‖(H.vol (seq k) : ℂ) * f (seq k) * c (seq k)‖) atTop (𝓝 0) := by
    simpa using hsum_seq.tendsto_atTop_zero.norm
  have hge1 : ∀ k : ℕ, 1 ≤ ‖(H.vol (seq k) : ℂ) * f (seq k) * c (seq k)‖ := by
    intro k
    have h1s : 0 < 1 + H.sigma (seq k) := by linarith [H.sigma_nonneg (seq k)]
    have hvol : 0 < H.vol (seq k) := H.vol_pos (seq k)
    have hxi : 0 < H.xi (seq k) := H.xi_pos (seq k)
    rw [hf_seq k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hvol),
      Real.norm_of_nonneg (div_nonneg (le_of_lt hxi) (by positivity))]
    have hspec := le_of_lt (hseq_spec k)
    have hlowk := hlow (seq k)
    have h1 : H.vol (seq k) * (H.xi (seq k) / (1 + H.sigma (seq k)) ^ k) *
        (((k + 1 : ℝ) / c₀) * H.xi (seq k) * (1 + H.sigma (seq k)) ^ (k + d₁)) ≤
        H.vol (seq k) * (H.xi (seq k) / (1 + H.sigma (seq k)) ^ k) * ‖c (seq k)‖ :=
      mul_le_mul_of_nonneg_left hspec (by positivity)
    have h2 : H.vol (seq k) * (H.xi (seq k) / (1 + H.sigma (seq k)) ^ k) *
        (((k + 1 : ℝ) / c₀) * H.xi (seq k) * (1 + H.sigma (seq k)) ^ (k + d₁)) =
        (H.vol (seq k) * (H.xi (seq k)) ^ 2) * (((k + 1 : ℝ) / c₀) * (1 + H.sigma (seq k)) ^ d₁) := by
      rw [pow_add]
      field_simp [ne_of_gt h1s, ne_of_gt hc₀]
    have h3 : (c₀ / (1 + H.sigma (seq k)) ^ d₁) * (((k + 1 : ℝ) / c₀) * (1 + H.sigma (seq k)) ^ d₁) ≤
        (H.vol (seq k) * (H.xi (seq k)) ^ 2) * (((k + 1 : ℝ) / c₀) * (1 + H.sigma (seq k)) ^ d₁) :=
      mul_le_mul_of_nonneg_right hlowk (by positivity)
    have h4 : (c₀ / (1 + H.sigma (seq k)) ^ d₁) * (((k + 1 : ℝ) / c₀) * (1 + H.sigma (seq k)) ^ d₁) =
        (k + 1 : ℝ) := by
      field_simp [ne_of_gt h1s, ne_of_gt hc₀]
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge1)
  linarith

/-! ### Part 2: Rank-1 `p`-adic split torus `ℤ` -/

noncomputable def intHCSpace : HarishChandraSpace ℤ where
  vol := fun _ => 1
  sigma := fun n => |(n : ℝ)|
  xi := fun _ => 1
  vol_pos := fun _ => zero_lt_one
  sigma_nonneg := fun _ => abs_nonneg _
  xi_pos := fun _ => zero_lt_one
  xi_sq_summable := by
    refine ⟨2, ?_⟩
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr h2
      refine hshift.congr fun n => ?_
      push_cast
      rw [one_div, add_comm]
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hnat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine hnat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  vol_xi_sq_lower := ⟨1, 0, zero_lt_one, fun _ => by simp⟩

lemma exp_not_poly_bounded {r : ℝ} (hr : 1 < r) (C : ℝ) (D : ℕ) :
    ∃ n : ℕ, C * (1 + (n : ℝ)) ^ D < r ^ n := by
  have htend : Tendsto (fun n : ℕ => (1 + (n : ℝ)) ^ D / r ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ D / r ^ n)) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt D hr
    have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ D / r ^ (n + 1))) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n : ℕ => r * (((n + 1 : ℕ) : ℝ) ^ D / r ^ (n + 1))) atTop (𝓝 (r * 0)) :=
      h2.const_mul r
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    push_cast
    rw [pow_succ, add_comm (1 : ℝ) (n : ℝ)]
    have hr0 : r ≠ 0 := by linarith
    field_simp [hr0]
  have hpos : 0 < (max C 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  have hev := (Metric.tendsto_atTop.mp htend) (max C 1)⁻¹ hpos
  rcases hev with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h1 : (max C 1) * ((1 + (N : ℝ)) ^ D / r ^ N) < (max C 1) * (max C 1)⁻¹ :=
    mul_lt_mul_of_pos_left hlt hmax_pos
  rw [mul_inv_cancel₀ (ne_of_gt hmax_pos)] at h1
  have hrN : 0 < r ^ N := by positivity
  have h2 : (max C 1) * (1 + (N : ℝ)) ^ D < r ^ N := by
    have := (div_lt_iff₀ hrN).mp (by rwa [← mul_div_assoc] at h1)
    linarith
  have h3 : C * (1 + (N : ℝ)) ^ D ≤ (max C 1) * (1 + (N : ℝ)) ^ D :=
    mul_le_mul_of_nonneg_right hC_le (by positivity)
  linarith

lemma part2 (z : ℂ) (hz : z ≠ 0) :
    ((∀ f : ℤ → ℂ,
        (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f n‖ ≤ C / (1 + |(n : ℝ)|) ^ d) →
        Summable (fun n : ℤ => f n * z ^ n)) ↔ ‖z‖ = 1) := by
  have h1 := Iff.intro (part1_mp intHCSpace (fun n : ℤ => z ^ n))
    (part1_mpr intHCSpace (fun n : ℤ => z ^ n))
  have hconv_iff :
      (∀ f : ℤ → ℂ,
        (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f n‖ ≤ C / (1 + |(n : ℝ)|) ^ d) →
        Summable (fun n : ℤ => f n * z ^ n)) ↔
      SchwartzPairingConverges intHCSpace (fun n : ℤ => z ^ n) := by
    simp [SchwartzPairingConverges, IsHCSchwartz, intHCSpace]
  rw [hconv_iff, h1]
  simp only [IsTemperedCoeff, intHCSpace, mul_one]
  constructor
  · rintro ⟨C, D, _, hbound⟩
    by_contra hne
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hnorm_pos).mpr hlt
      rcases exp_not_poly_bounded hinv C D with ⟨n, hn⟩
      have hb := hbound (-(n : ℤ))
      rw [norm_zpow, zpow_neg, zpow_natCast, ← inv_pow] at hb
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hb
      linarith
    · rcases exp_not_poly_bounded hgt C D with ⟨n, hn⟩
      have hb := hbound (n : ℤ)
      rw [norm_zpow, zpow_natCast] at hb
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hb
      linarith
  · intro h1norm
    refine ⟨1, 0, zero_le_one, fun n => ?_⟩
    rw [norm_zpow, h1norm, one_zpow, pow_zero, mul_one]

end OMA.P_mo_491347

theorem OMA.solution : type_of% @OMA.S_mo_491347.main :=
  ⟨fun H c => ⟨OMA.P_mo_491347.part1_mp H c, OMA.P_mo_491347.part1_mpr H c⟩,
   OMA.P_mo_491347.part2⟩
