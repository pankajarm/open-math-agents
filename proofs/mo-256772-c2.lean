import OMAStatements.S_mo_256772_c2
import Mathlib

namespace Sol256772
open OMA.S_mo_256772_c2

theorem mem_nrd {K : Type} [Field K] (c : Kˣ) (a b d e : K) (h : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = c) :
    c ∈ nrd K := by
  let r : Quaternion K := ⟨a, b, d, e⟩
  have hr : Quaternion.normSq r = (c : K) := by rw [Quaternion.normSq_def']; exact h
  have h1 : r * star r = ((c : K) : Quaternion K) := by rw [Quaternion.self_mul_star, hr]
  have h2 : star r * r = ((c : K) : Quaternion K) := by rw [Quaternion.star_mul_self, hr]
  refine ⟨⟨r, star r * (((c : K)⁻¹ : K) : Quaternion K), ?_, ?_⟩, ?_⟩
  · rw [← mul_assoc, h1, ← Quaternion.coe_mul, mul_inv_cancel₀ c.ne_zero, Quaternion.coe_one]
  · rw [mul_assoc, Quaternion.coe_commutes, ← mul_assoc, h2, ← Quaternion.coe_mul,
      mul_inv_cancel₀ c.ne_zero, Quaternion.coe_one]
  · ext
    exact hr

theorem rat_mem (c : ℚˣ) (h : 0 < (c : ℚ)) : c ∈ nrd ℚ := by
  obtain ⟨a, b, d, e, he⟩ := Nat.sum_four_squares ((c : ℚ).num.toNat * (c : ℚ).den)
  have hd : ((c : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (c : ℚ).den_ne_zero
  have hn : (((c : ℚ).num.toNat : ℕ) : ℚ) = (c : ℚ).num := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 h.le)
    exact_mod_cast this
  have he' : (a : ℚ) ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = (c : ℚ).num * (c : ℚ).den := by
    rw [← hn]; exact_mod_cast he
  refine mem_nrd c (a / (c : ℚ).den) (b / (c : ℚ).den) (d / (c : ℚ).den) (e / (c : ℚ).den) ?_
  have hc : (c : ℚ) = (c : ℚ).num / (c : ℚ).den := (Rat.num_div_den _).symm
  have hc' : (c : ℚ) * (c : ℚ).den = (c : ℚ).num := by rw [eq_div_iff hd] at hc; exact hc
  rw [← hc'] at he'
  field_simp
  linear_combination he'

theorem real_mem (c : ℝˣ) : c ∈ nrd ℝ ↔ 0 < (c : ℝ) := by
  constructor
  · rintro ⟨q, rfl⟩
    have h0 := (Units.map ((Quaternion.normSq : Quaternion ℝ →*₀ ℝ) : Quaternion ℝ →* ℝ) q).ne_zero
    exact lt_of_le_of_ne (Quaternion.normSq_nonneg (a := q.1)) h0.symm
  · intro h
    exact mem_nrd c (Real.sqrt c) 0 0 0 (by simp [Real.sq_sqrt h.le])

theorem padic_int (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (hc : c ≠ 0) :
    ∃ a b d e : ℤ_[p], a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = c := by
  have h2 : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  have hδ : 0 < ‖(2 : ℤ_[p])‖ ^ 2 * ‖c‖ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := PadicInt.denseRange_natCast.exists_dist_lt c hδ
  rw [dist_eq_norm] at hN
  have h21 : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hc1 : ‖c‖ ≤ 1 := PadicInt.norm_le_one _
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hlt : ‖c - N‖ < ‖c‖ := by
    refine hN.trans_le ?_
    have : ‖(2 : ℤ_[p])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h21
    nlinarith
  have hNc : ‖(N : ℤ_[p])‖ = ‖c‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := c) (y := -(c - N))
      (by rw [norm_neg]; exact hlt.ne')
    rw [norm_neg, max_eq_left hlt.le] at h
    rw [← h]; congr 1; ring
  let F : Polynomial ℤ_[p] := Polynomial.C (N : ℤ_[p]) * Polynomial.X ^ 2 - Polynomial.C c
  have hF : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    have e1 : F.aeval (1 : ℤ_[p]) = -(c - N) := by simp [F]
    have e2 : F.derivative.aeval (1 : ℤ_[p]) = N * 2 := by
      simp [F]
      exact Or.inl one_add_one_eq_two
    rw [e1, e2, norm_neg, norm_mul, hNc, mul_pow, mul_comm]
    exact hN
  obtain ⟨z, hz, _⟩ := hensels_lemma hF
  have hz' : (N : ℤ_[p]) * z ^ 2 = c := by
    have : (N : ℤ_[p]) * z ^ 2 - c = 0 := by simpa [F] using hz
    exact sub_eq_zero.1 this
  obtain ⟨a, b, d, e, he⟩ := Nat.sum_four_squares N
  refine ⟨a * z, b * z, d * z, e * z, ?_⟩
  rw [← hz', ← he]
  push_cast
  ring

theorem padic_mem (p : ℕ) [Fact p.Prime] (c : ℚ_[p]ˣ) : c ∈ nrd ℚ_[p] := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(c : ℚ_[p]) * (p ^ k) ^ 2‖ ≤ 1 := by
    have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
    have ht : Filter.Tendsto (fun k : ℕ => ‖(c : ℚ_[p])‖ * (‖(p : ℚ_[p])‖ ^ k) ^ 2) Filter.atTop (nhds (‖(c : ℚ_[p])‖ * 0 ^ 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1).pow 2).const_mul _
    have := (ht.eventually (gt_mem_nhds (show ‖(c : ℚ_[p])‖ * 0 ^ 2 < 1 by simp))).exists
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [norm_mul, norm_pow, norm_pow]; exact hk.le⟩
  obtain ⟨a, b, d, e, he⟩ := padic_int p ⟨(c : ℚ_[p]) * (p ^ k) ^ 2, hk⟩ (by
    intro h
    have := congrArg (Subtype.val) h
    simp [hp] at this)
  have he' : (a : ℚ_[p]) ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = (c : ℚ_[p]) * (p ^ k) ^ 2 := by
    have := congrArg (Subtype.val) he
    simpa using this
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ hp
  refine mem_nrd c (a / p ^ k) (b / p ^ k) (d / p ^ k) (e / p ^ k) ?_
  field_simp
  linear_combination he'

theorem loc_mk (c : ℚˣ) : loc ℝ (c : H1 ℚ) = ((Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) c : ℝˣ) : H1 ℝ) := rfl

theorem inj : Function.Injective (loc ℝ) := by
  rw [injective_iff_map_eq_one]
  intro x
  induction x using QuotientGroup.induction_on with
  | H c =>
    intro h
    rw [loc_mk, QuotientGroup.eq_one_iff, real_mem] at h
    rw [QuotientGroup.eq_one_iff]
    exact rat_mem c (by simpa using h)

theorem surj : Function.Surjective (loc ℝ) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H c =>
    rcases lt_or_gt_of_ne c.ne_zero with h | h
    · refine ⟨((-1 : ℚˣ) : H1 ℚ), ?_⟩
      rw [loc_mk, QuotientGroup.eq, real_mem]
      simpa using h
    · refine ⟨1, ?_⟩
      rw [map_one, eq_comm, QuotientGroup.eq_one_iff, real_mem]
      exact h

theorem card : Nat.card (H1 ℚ) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ((-1 : ℚˣ) : H1 ℚ), ?_, ?_⟩
  · intro h
    have h' := congrArg (loc ℝ) h
    rw [map_one, loc_mk, eq_comm, QuotientGroup.eq_one_iff, real_mem] at h'
    simp at h'
    linarith
  · rw [Set.eq_univ_iff_forall]
    intro x
    induction x using QuotientGroup.induction_on with
    | H c =>
      rcases lt_or_gt_of_ne c.ne_zero with h | h
      · right
        rw [Set.mem_singleton_iff, eq_comm, QuotientGroup.eq]
        exact rat_mem _ (by simpa using h)
      · left
        exact (QuotientGroup.eq_one_iff _).2 (rat_mem c h)

end Sol256772

theorem OMA.solution : type_of% @OMA.S_mo_256772_c2.main := by
  refine ⟨⟨Sol256772.inj, Sol256772.surj⟩, ?_, Sol256772.card, fun x y h _ => Sol256772.inj h⟩
  intro p _
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H c =>
    induction y using QuotientGroup.induction_on with
    | H d => exact QuotientGroup.eq.2 (Sol256772.padic_mem p _)
