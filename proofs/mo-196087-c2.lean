import OMAStatements.S_mo_196087_c2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open OMA.S_mo_196087_c2 Filter Topology

private lemma idx : Function.Injective (fun i : ℕ => (2:ℕ)^i) :=
  (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective

private lemma summ (z : ℂ) (h : ‖z‖ < 1) : Summable (fun i : ℕ => z ^ (2 ^ i : ℕ)) :=
  (summable_geometric_of_norm_lt_one h).comp_injective idx

private lemma recur (z : ℂ) (h : ‖z‖ < 1) : F z = z + F (z^2) := by
  rw [F, (summ z h).tsum_eq_zero_add]
  simp only [pow_zero, pow_one, F, pow_succ', pow_mul]

private lemma posNear : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
  have h : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := Ioi_mem_nhds zero_lt_one
  exact (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

private lemma unbounded (n : ℕ) (w : ℂ) (hw : ‖w‖ = 1)
    (h : w ^ (2 ^ n : ℕ) = 1) (B : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, B < ‖F (r * w)‖ := by
  induction n generalizing w B with
  | zero =>
    simp only [pow_zero, pow_one] at h
    subst w
    obtain ⟨m,hm⟩ := exists_nat_gt B
    let P := fun r : ℝ => ∑ i ∈ Finset.range m, r ^ (2 ^ i : ℕ)
    have c : Continuous P := continuous_finsetSum _ fun i _ => continuous_id.pow _
    have large : ∀ᶠ r : ℝ in 𝓝 1, B < P r :=
      (c.tendsto 1).eventually (show ∀ᶠ t in 𝓝 (P 1), B < t from
        Ioi_mem_nhds (by simpa [P] using hm))
    filter_upwards [posNear, large.filter_mono nhdsWithin_le_nhds] with r hr hP
    rw [mul_one]
    have sr : Summable (fun i : ℕ => r ^ (2 ^ i : ℕ)) :=
      (summable_geometric_of_lt_one hr.1.le hr.2).comp_injective idx
    have hf : F r = ↑(∑' i : ℕ, r ^ (2 ^ i : ℕ)) := by
      simp only [Complex.ofReal_tsum, Complex.ofReal_pow, F]
    apply hP.trans_le
    rw [hf, Complex.norm_real, Real.norm_eq_abs]
    exact (sr.sum_le_tsum (Finset.range m) (fun i _ => pow_nonneg hr.1.le _)).trans
      (le_abs_self _)
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    have large := ih (w^2) (by simp [hw]) h (B+1)
    have lim : Tendsto (fun r : ℝ => r^2) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.pow 2).tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [posNear] with r hr
        exact pow_lt_one₀ hr.1.le hr.2 (by decide : 2 ≠ 0)
    filter_upwards [posNear, lim.eventually large] with r hr hB
    have hz : ‖(r : ℂ) * w‖ < 1 := by
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2
    have eq : F ((r:ℂ) * w) - (r:ℂ) * w = F (↑(r^2) * w^2) := by
      rw [recur _ hz, add_sub_cancel_left, mul_pow, Complex.ofReal_pow]
    have hN := norm_sub_le (F ((r:ℂ) * w)) ((r:ℂ) * w)
    rw [eq] at hN
    change B+1 < ‖F (↑(r^2) * w^2)‖ at hB
    linarith

private lemma nearby (w : ℂ) (hw : ‖w‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (u : ℂ), ‖u‖ = 1 ∧ u^(2^n : ℕ) = 1 ∧ dist u w < ε := by
  let E := fun x : ℝ => Complex.exp ((x:ℂ) * Complex.I)
  have c : Continuous E := Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)
  have arg : E w.arg = w := by
    simpa only [hw, Complex.ofReal_one, one_mul, E] using Complex.norm_mul_exp_arg_mul_I w
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := w.arg)) ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 * Real.pi / δ) (by norm_num : (1:ℝ) < 2)
  let d : ℝ := 2 * Real.pi / (2:ℝ)^n
  have dp : 0 < d := by unfold d; positivity
  have dl : d < δ := by
    rw [div_lt_iff₀ hδ] at hn
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by rwa [mul_comm δ])
  let k := ⌊w.arg / d⌋
  have lo : (k:ℝ) * d ≤ w.arg := (le_div_iff₀ dp).mp (Int.floor_le _)
  have hi : w.arg < ((k:ℝ)+1)*d := (div_lt_iff₀ dp).mp (Int.lt_floor_add_one _)
  refine ⟨n,E (k*d),Complex.norm_exp_ofReal_mul_I _,?_,?_⟩
  · unfold E d
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I k]
    congr 1
    push_cast
    field_simp
  · have close : dist ((k:ℝ)*d) w.arg < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    simpa only [arg] using hd close

private lemma inside (z : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ F z := by
  obtain ⟨r,hr,h1⟩ := exists_between hz
  let U := {w : ℂ | ‖w‖ < r}
  have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hs : Summable (fun i : ℕ => r ^ (2 ^ i : ℕ)) :=
    (summable_geometric_of_lt_one ((norm_nonneg z).trans hr.le) h1).comp_injective idx
  have dif : DifferentiableOn ℂ F U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i : ℕ => fun w : ℂ => w^(2^i : ℕ)) hs _ ho
    · intro i w hw
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hw) _
    · exact fun i => (differentiable_id.pow _).differentiableOn
  exact dif.differentiableAt (ho.mem_nhds hr)

theorem OMA.solution : type_of% @OMA.S_mo_196087_c2.main := by
  refine ⟨fun z h => ⟨summ z h, inside z h⟩, ?_⟩
  intro w hw
  have big (ε : ℝ) (hε : 0 < ε) (B : ℝ) :
      ∃ z : ℂ, ‖z‖ < 1 ∧ dist z w < ε ∧ B < ‖F z‖ := by
    obtain ⟨n,u,hu,hn,hd⟩ := nearby w hw ε hε
    have c : Continuous (fun r : ℝ => dist ((r:ℂ)*u) w) :=
      (Complex.continuous_ofReal.mul continuous_const).dist continuous_const
    have close : ∀ᶠ r : ℝ in 𝓝 1, dist ((r:ℂ)*u) w < ε :=
      (c.tendsto 1).eventually (show ∀ᶠ d in 𝓝 (dist ((↑(1:ℝ):ℂ)*u) w), d < ε from
        Iio_mem_nhds (by simpa using hd))
    obtain ⟨r,hr,hrd,hB⟩ := (posNear.and ((close.filter_mono
      nhdsWithin_le_nhds).and (unbounded n u hu hn B))).exists
    refine ⟨r*u,?_,hrd,hB⟩
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  refine ⟨big, ?_⟩
  rintro ⟨g,δ,hδ,hg,eq⟩
  obtain ⟨t,ht,hs⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
  obtain ⟨z,hz,hd,hB⟩ := big (min t δ) (lt_min ht hδ) (‖g w‖+1)
  rw [← eq z hz (lt_min_iff.mp hd).2] at hB
  have h := hs (lt_min_iff.mp hd).1
  rw [dist_eq_norm] at h
  linarith [norm_sub_norm_le (g z) (g w)]
