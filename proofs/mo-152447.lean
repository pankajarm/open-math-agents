import OMAStatements.S_mo_152447
import Mathlib
-- Credit: @pankajarm

open Topology Filter

namespace OMA.X152447

open OMA.S_mo_152447

theorem compat_of {G : Type} [MetricSpace G] (d : G → G → ℝ)
    (h0 : ∀ x y, 0 ≤ d x y) (h1 : ∀ x y, d x y = 0 ↔ x = y) (h2 : ∀ x y, d x y = d y x)
    (h3 : ∀ x y z, d x z ≤ d x y + d y z)
    (hA : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → d x y < ε)
    (hB : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d x y < δ → dist x y < ε) : Compatible d := by
  refine ⟨h0, h1, h2, h3, fun s => ?_⟩
  rw [Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨δ, hδ, hd⟩ := hB x ε hε
    refine ⟨δ, hδ, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact hd y hy
  · intro hs x hx
    obtain ⟨ε, hε, hd⟩ := hs x hx
    obtain ⟨δ, hδ, hA'⟩ := hA x ε hε
    refine ⟨δ, hδ, fun y hy => hd y (hA' y ?_)⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact hy

theorem bounded_part {G : Type} [Group G] [MetricSpace G] :
    ∃ d : G → G → ℝ, Compatible d ∧ ∀ x, d x 1 ≤ 1 := by
  refine ⟨fun x y => min (dist x y) 1, compat_of _ ?_ ?_ ?_ ?_ ?_ ?_, fun x => min_le_right _ _⟩
  · intro x y
    exact le_min dist_nonneg zero_le_one
  · intro x y
    constructor
    · intro h
      rcases min_cases (dist x y) 1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact dist_eq_zero.1 (h1 ▸ h)
      · rw [h1] at h
        exact absurd h one_ne_zero
    · intro h
      simp [h]
  · intro x y
    rw [dist_comm]
  · intro x y z
    have := dist_triangle x y z
    have := dist_nonneg (x := x) (y := y)
    have := dist_nonneg (x := y) (y := z)
    simp only [min_def]
    split_ifs <;> linarith
  · intro x ε hε
    exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (min_le_left _ _) hy⟩
  · intro x ε hε
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
    rcases min_lt_iff.1 hy with h | h
    · exact lt_of_lt_of_le h (min_le_left _ _)
    · exact absurd (lt_of_lt_of_le h (min_le_right _ _)) (lt_irrefl 1)

theorem part_two (X : Type) [MetricSpace X] [Nontrivial X] (u : ℕ → X) :
    ¬ ∀ U : Set X, IsOpen U → U ≠ Set.univ → ∀ᶠ n in atTop, u n ∉ U := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have ha := h {a}ᶜ isOpen_compl_singleton (fun e => by
    have : a ∈ ({a}ᶜ : Set X) := e ▸ Set.mem_univ a
    simp at this)
  have hb := h {b}ᶜ isOpen_compl_singleton (fun e => by
    have : b ∈ ({b}ᶜ : Set X) := e ▸ Set.mem_univ b
    simp at this)
  obtain ⟨n, hn⟩ := (ha.and hb).exists
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hn
  exact hab (hn.1.symm.trans hn.2)

variable {p : ℕ} [Fact p.Prime]

theorem norm_nat (m : ℕ) (hpm : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) m]
  erw [PadicComplex.norm_extends']
  rw [Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpm

theorem KL (ζ : ℂ_[p]) (m : ℕ) (hm : 0 < m) (hpm : ¬ p ∣ m) (hζ : ζ ^ m = 1)
    (h : ‖ζ - 1‖ < 1) : ζ = 1 := by
  by_contra hne
  have hn1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
  have hj : ∀ j : ℕ, ‖ζ ^ j - 1‖ < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : ζ ^ (j + 1) - 1 = ζ ^ j * (ζ - 1) + (ζ ^ j - 1) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ih)
      rw [norm_mul, norm_pow, hn1, one_pow, one_mul]
      exact h
  have hs : ∀ n : ℕ, ‖∑ j ∈ Finset.range n, (ζ ^ j - 1)‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (hj n))
  have hgeom : ∑ j ∈ Finset.range m, ζ ^ j = 0 := by
    have := geom_sum_mul ζ m
    rw [hζ, sub_self] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hne
  have e2 : ∑ j ∈ Finset.range m, ζ ^ j = (m : ℂ_[p]) + ∑ j ∈ Finset.range m, (ζ ^ j - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hnm := norm_nat (p := p) m hpm
  have key : ‖(m : ℂ_[p]) + ∑ j ∈ Finset.range m, (ζ ^ j - 1)‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnm]; exact (hs m).ne')]
    rw [hnm]
    exact max_eq_left (hs m).le
  rw [← e2, hgeom, norm_zero] at key
  exact zero_ne_one key

def R (p : ℕ) [Fact p.Prime] : Set ℂ_[p] := {s | ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ s ^ m = 1}

theorem norm_R {s : ℂ_[p]} (hs : s ∈ R p) : ‖s‖ = 1 := by
  obtain ⟨m, hm, _, h⟩ := hs
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

theorem uniq {s s' : ℂ_[p]} (hs : s ∈ R p) (hs' : s' ∈ R p) (h : ‖s - s'‖ < 1) : s = s' := by
  obtain ⟨m, hm, hpm, e⟩ := hs
  obtain ⟨m', hm', hpm', e'⟩ := hs'
  have n1 : ‖s'‖ = 1 := norm_R ⟨m', hm', hpm', e'⟩
  have ne0 : s' ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at n1
    exact zero_ne_one n1
  have hk := KL (s * s'⁻¹) (m * m') (Nat.mul_pos hm hm') (by
      intro hd
      rcases (Nat.Prime.dvd_mul Fact.out).1 hd with h1 | h1
      · exact hpm h1
      · exact hpm' h1) (by
      rw [mul_pow, inv_pow, pow_mul, e, one_pow, mul_comm m m', pow_mul, e', one_pow, inv_one,
        mul_one]) (by
      have : s * s'⁻¹ - 1 = (s - s') * s'⁻¹ := by field_simp
      rw [this, norm_mul, norm_inv, n1, inv_one, mul_one]
      exact h)
  have := congrArg (· * s') hk
  simp only [one_mul] at this
  rw [mul_assoc, inv_mul_cancel₀ ne0, mul_one] at this
  exact this

open Classical in
noncomputable def phi (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) : ℝ :=
  if h : ∃ s ∈ R p, ‖z - s‖ < 1 then (orderOf h.choose : ℝ) else 0

theorem phi_eq {z s : ℂ_[p]} (hs : s ∈ R p) (hz : ‖z - s‖ < 1) : phi p z = orderOf s := by
  have h : ∃ s ∈ R p, ‖z - s‖ < 1 := ⟨s, hs, hz⟩
  unfold phi
  rw [dif_pos h]
  have hc := h.choose_spec
  have : h.choose = s := uniq hc.1 hs (by
    have e : h.choose - s = -(z - h.choose) + (z - s) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hz)
    rw [norm_neg]
    exact hc.2)
  rw [this]

theorem phi_loc {v z : ℂ_[p]} (hv : ‖v - z‖ < 1) : phi p v = phi p z := by
  by_cases h : ∃ s ∈ R p, ‖z - s‖ < 1
  · obtain ⟨s, hs, hz⟩ := h
    rw [phi_eq hs hz, phi_eq hs]
    have e : v - s = (v - z) + (z - s) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hv hz)
  · have h' : ¬ ∃ s ∈ R p, ‖v - s‖ < 1 := by
      rintro ⟨s, hs, hvs⟩
      apply h
      refine ⟨s, hs, ?_⟩
      have e : z - s = -(v - z) + (v - s) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hvs)
      rw [norm_neg]
      exact hv
    unfold phi
    rw [dif_neg h, dif_neg h']

theorem phi_cont : Continuous (phi p) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine (continuousAt_const (y := phi p z)).congr ?_
  filter_upwards [Metric.ball_mem_nhds z one_pos] with v hv
  rw [Metric.mem_ball, dist_eq_norm] at hv
  exact (phi_loc hv).symm

theorem unbounded_part (G : Type) [Group G] [MetricSpace G]
    (i : (PadicComplex p)ˣ →* G) (hi : IsClosedEmbedding i) :
    ∃ d : G → G → ℝ, Compatible d ∧ ∀ B : ℝ, ∃ x : G,
      (∃ k : ℕ, 0 < k ∧ x ^ k = 1) ∧ B < d x 1 := by
  let f : C((PadicComplex p)ˣ, ℝ) := ⟨fun u => phi p (u : ℂ_[p]), phi_cont.comp Units.continuous_val⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' hi f
  refine ⟨fun x y => dist x y + |F x - F y|, compat_of _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro x y
    exact add_nonneg dist_nonneg (abs_nonneg _)
  · intro x y
    constructor
    · intro h
      have h1 := dist_nonneg (x := x) (y := y)
      have h2 := abs_nonneg (F x - F y)
      exact dist_eq_zero.1 (by linarith)
    · intro h
      simp [h]
  · intro x y
    rw [dist_comm, abs_sub_comm]
  · intro x y z
    have := dist_triangle x y z
    have := abs_sub_le (F x) (F y) (F z)
    linarith
  · intro x ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 F.continuous x (ε / 2) (by linarith)
    refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun y hy => ?_⟩
    have h1 := hd y (by rw [dist_comm]; exact lt_of_lt_of_le hy (min_le_left _ _))
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 := lt_of_lt_of_le hy (min_le_right _ _)
    linarith
  · intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    have := abs_nonneg (F x - F y)
    linarith
  · intro B
    set N := ⌈B + |F 1|⌉₊ with hN
    have hp := (Fact.out : p.Prime)
    set m := p * N + 1 with hmdef
    have hm : 0 < m := by omega
    have hpm : ¬ p ∣ m := by
      intro h
      have := (Nat.dvd_add_right (dvd_mul_right p N)).1 h
      exact hp.not_dvd_one this
    have : NeZero (m : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicComplex p) m
    have hz0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
    let u : (PadicComplex p)ˣ := Units.mk0 ζ hz0
    have hu : u ^ m = 1 := Units.ext (by simp [u, hζ.pow_eq_one])
    refine ⟨i u, ⟨m, hm, by rw [← map_pow, hu, map_one]⟩, ?_⟩
    have hFx : F (i u) = m := by
      have := congrFun hF u
      simp only [Function.comp_apply] at this
      rw [this]
      show phi p ζ = m
      rw [phi_eq (z := ζ) ⟨m, hm, hpm, hζ.pow_eq_one⟩ (by simp), ← hζ.eq_orderOf]
    have hNm : N + 1 ≤ m := by
      have := hp.one_le
      nlinarith
    have hNm' : ((N : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hNm
    have hceil := Nat.le_ceil (B + |F 1|)
    rw [← hN] at hceil
    have h1 := dist_nonneg (x := i u) (y := 1)
    have h2 := le_abs_self (F (i u) - F 1)
    have h3 := le_abs_self (F 1)
    show B < dist (i u) 1 + |F (i u) - F 1|
    rw [hFx] at h2 ⊢
    linarith

end OMA.X152447

theorem OMA.solution : type_of% @OMA.S_mo_152447.main :=
  ⟨fun _ _ G _ _ i hi => ⟨OMA.X152447.bounded_part, OMA.X152447.unbounded_part G i hi⟩,
    fun X _ _ u => OMA.X152447.part_two X u⟩
