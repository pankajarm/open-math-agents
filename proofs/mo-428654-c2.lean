import OMAStatements.S_mo_428654_c2
import Mathlib


namespace OMA.W428

open OMA.S_mo_428654_c2 Real

lemma t_bound (p : Sph) : -1 ≤ p.1.2 ∧ p.1.2 ≤ 1 := by
  have h := p.2
  have h0 := Complex.normSq_nonneg p.1.1
  constructor <;> nlinarith

lemma norm_eq (p : Sph) : ‖p.1.1‖ = √(1 - p.1.2 ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  have h := p.2
  linarith

lemma cos_sub_arccos (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    cos (arccos a - arccos b) = a * b + √(1 - a ^ 2) * √(1 - b ^ 2) := by
  rw [cos_sub, cos_arccos ha.1 ha.2, cos_arccos hb.1 hb.2, sin_arccos, sin_arccos]

lemma arccos_cos_abs (x : ℝ) (h1 : -π ≤ x) (h2 : x ≤ π) : arccos (cos x) = |x| := by
  rw [← cos_abs]
  exact arccos_cos (abs_nonneg x) (abs_le.2 ⟨h1, h2⟩)

lemma ip_le (p q : Sph) (u : Rot) :
    ip p (act u q) ≤ p.1.2 * q.1.2 + √(1 - p.1.2 ^ 2) * √(1 - q.1.2 ^ 2) := by
  unfold ip act
  simp only
  have h1 := Complex.re_le_norm (p.1.1 * (starRingEnd ℂ) (u.1 * q.1.1))
  have hu : ‖u.1‖ = 1 := by
    rw [Complex.norm_def, u.2, Real.sqrt_one]
  rw [norm_mul, Complex.norm_conj, norm_mul, hu, one_mul, norm_eq, norm_eq] at h1
  linarith

lemma exists_rot (p q : Sph) :
    ∃ u : Rot, ip p (act u q) = p.1.2 * q.1.2 + √(1 - p.1.2 ^ 2) * √(1 - q.1.2 ^ 2) := by
  rw [← norm_eq, ← norm_eq]
  by_cases hp : p.1.1 = 0
  · refine ⟨⟨1, by simp⟩, ?_⟩
    simp [ip, act, hp]
  by_cases hq : q.1.1 = 0
  · refine ⟨⟨1, by simp⟩, ?_⟩
    simp [ip, act, hq]
  have hpn : (‖p.1.1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
  have hqn : (‖q.1.1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hq
  refine ⟨⟨p.1.1 * (starRingEnd ℂ) q.1.1 / ((‖p.1.1‖ * ‖q.1.1‖ : ℝ) : ℂ), ?_⟩, ?_⟩
  · rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    field_simp
  · unfold ip act
    simp only
    have e1 : p.1.1 * (starRingEnd ℂ) (p.1.1 * (starRingEnd ℂ) q.1.1 /
        ((‖p.1.1‖ * ‖q.1.1‖ : ℝ) : ℂ) * q.1.1)
        = ((‖p.1.1‖ * ‖q.1.1‖ : ℝ) : ℂ) := by
      rw [map_mul, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      have hp2 : p.1.1 * (starRingEnd ℂ) p.1.1 = ((‖p.1.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hq2 : q.1.1 * (starRingEnd ℂ) q.1.1 = ((‖q.1.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hpc : ((‖p.1.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpn
      have hqc : ((‖q.1.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hqn
      calc p.1.1 * ((starRingEnd ℂ) p.1.1 * q.1.1 /
            ((‖p.1.1‖ * ‖q.1.1‖ : ℝ) : ℂ) * (starRingEnd ℂ) q.1.1)
          = (p.1.1 * (starRingEnd ℂ) p.1.1) * (q.1.1 * (starRingEnd ℂ) q.1.1) /
            ((‖p.1.1‖ * ‖q.1.1‖ : ℝ) : ℂ) := by ring
        _ = _ := by
          rw [hp2, hq2]
          push_cast
          field_simp
    rw [e1, Complex.ofReal_re]
    ring

lemma odist_eq (p q : Sph) : odist p q = |arccos p.1.2 - arccos q.1.2| := by
  have hp := t_bound p
  have hq := t_bound q
  have key : arccos (p.1.2 * q.1.2 + √(1 - p.1.2 ^ 2) * √(1 - q.1.2 ^ 2)) =
      |arccos p.1.2 - arccos q.1.2| := by
    rw [← cos_sub_arccos _ _ hp hq]
    apply arccos_cos_abs
    · linarith [arccos_nonneg p.1.2, arccos_le_pi q.1.2]
    · linarith [arccos_nonneg q.1.2, arccos_le_pi p.1.2]
  have : Nonempty Rot := ⟨⟨1, by simp⟩⟩
  apply le_antisymm
  · obtain ⟨u, hu⟩ := exists_rot p q
    rw [← key, ← hu]
    exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact arccos_nonneg _⟩ u
  · apply le_ciInf
    intro u
    rw [← key]
    exact arccos_le_arccos (ip_le p q u)

lemma odist_zero_iff (p q : Sph) : odist p q = 0 ↔ ∃ u : Rot, act u q = p := by
  rw [odist_eq, abs_eq_zero, sub_eq_zero]
  have hp := t_bound p
  have hq := t_bound q
  constructor
  · intro h
    have ht : p.1.2 = q.1.2 := arccos_inj hp.1 hp.2 hq.1 hq.2 |>.1 h
    have hn : Complex.normSq p.1.1 = Complex.normSq q.1.1 := by
      have := p.2
      have := q.2
      rw [ht] at *
      linarith
    by_cases hq0 : q.1.1 = 0
    · have hp0 : p.1.1 = 0 := by
        rw [hq0, map_zero] at hn
        exact Complex.normSq_eq_zero.1 hn
      refine ⟨⟨1, by simp⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext (by simp [act, hp0, hq0]) (by simp [act, ht])
    · refine ⟨⟨p.1.1 / q.1.1, ?_⟩, ?_⟩
      · rw [Complex.normSq_div, hn, div_self]
        exact (Complex.normSq_pos.2 hq0).ne'
      · apply Subtype.ext
        simp only [act]
        ext1
        · simp only
          field_simp
        · exact ht.symm
  · rintro ⟨u, rfl⟩
    rfl

lemma interval_key (x y b1 b2 : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ π) (hy0 : 0 ≤ y) (hy1 : y ≤ π)
    (hb10 : 0 ≤ b1) (hb11 : b1 ≤ π) (hb20 : 0 ≤ b2) (hb21 : b2 ≤ π) :
    (b1 - b2) ^ 2 / π ^ 2 * (x - y) ^ 2 ≤
      (|x - b1| - |y - b1|) ^ 2 + (|x - b2| - |y - b2|) ^ 2 := by
  have hpi := pi_pos
  set k := (b1 - b2) ^ 2 / π ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hkpi : k * π ^ 2 = (b1 - b2) ^ 2 := by
    rw [hk]; field_simp
  have hxy : (x - y) ^ 2 ≤ π ^ 2 := by nlinarith
  have hbb : (b1 - b2) ^ 2 ≤ π ^ 2 := by nlinarith
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one (by positivity)]; exact hbb
  have hA : k * (x - y) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  have hB : k * (x - y) ^ 2 ≤ (b1 - b2) ^ 2 := by nlinarith
  have gen : ∀ u v : ℝ, (|u| - |v|) ^ 2 = u ^ 2 + v ^ 2 - 2 * |u * v| := by
    intro u v
    rw [abs_mul]
    nlinarith [sq_abs u, sq_abs v]
  rw [gen, gen]
  rcases le_total 0 ((x - b1) * (y - b1)) with h1 | h1 <;>
    rcases le_total 0 ((x - b2) * (y - b2)) with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]; nlinarith [sq_nonneg (x + y - 2 * b2)]
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]; nlinarith [sq_nonneg (x + y - 2 * b1)]
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    nlinarith [sq_nonneg (b1 + b2 - x - y)]

/-- The circle point at polar angle θ. -/
noncomputable def pt (θ : ℝ) : Sph :=
  ⟨((sin θ : ℝ) , cos θ), by
    rw [Complex.normSq_ofReal]
    nlinarith [sin_sq_add_cos_sq θ]⟩

lemma pt_t (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : arccos (pt θ).1.2 = θ := by
  simp only [pt]
  exact arccos_cos h0 h1

lemma landmark_cases {n : ℕ} (z : Fin n → Sph) (hz : IsLandmark z) :
    (∃ i, arccos (z i).1.2 = 0 ∨ arccos (z i).1.2 = π) ∨
    (∃ i j, arccos (z i).1.2 ≠ arccos (z j).1.2) := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 < a ∧ a < π ∧ ∀ i, arccos (z i).1.2 = a := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨π / 2, by linarith [pi_pos], by linarith [pi_pos], fun i => i.elim0⟩
    · refine ⟨arccos (z ⟨0, hn⟩).1.2, ?_, ?_, fun i => hc2 i _⟩
      · exact lt_of_le_of_ne (arccos_nonneg _) (hc1 ⟨0, hn⟩).1.symm
      · exact lt_of_le_of_ne (arccos_le_pi _) (hc1 ⟨0, hn⟩).2
  set e := min a (π - a) with he
  have he0 : 0 < e := lt_min ha0 (by linarith)
  have he1 : e ≤ a := min_le_left _ _
  have he2 : e ≤ π - a := min_le_right _ _
  have h := hz (pt (a - e)) (pt (a + e)) (fun i => by
    rw [odist_eq, odist_eq, pt_t _ (by linarith) (by linarith),
      pt_t _ (by linarith) (by linarith), ha i]
    rw [show a - e - a = -e by ring, show a + e - a = e by ring, abs_neg])
  rw [odist_eq, pt_t _ (by linarith) (by linarith),
    pt_t _ (by linarith) (by linarith)] at h
  rw [show a - e - (a + e) = -(2 * e) by ring, abs_neg, abs_of_pos (by linarith)] at h
  linarith

theorem stable {n : ℕ} (z : Fin n → Sph) (hz : IsLandmark z) : IsStable z := by
  have hb : ∀ p : Sph, 0 ≤ arccos p.1.2 ∧ arccos p.1.2 ≤ π :=
    fun p => ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hnn : ∀ p q : Sph, ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (odist p (z i) - odist q (z i)) ^ 2 := fun _ _ _ _ => sq_nonneg _
  rcases landmark_cases z hz with ⟨i, hi⟩ | ⟨i, j, hij⟩
  · refine ⟨1, one_pos, fun p q => ?_⟩
    have hle := Finset.single_le_sum (hnn p q) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) hle
    rw [odist_eq, odist_eq, odist_eq, one_mul]
    have := hb p
    have := hb q
    rcases hi with hi | hi
    · rw [hi, sub_zero, sub_zero, abs_of_nonneg (hb p).1, abs_of_nonneg (hb q).1,
        sq_abs]
    · rw [hi, sq_abs, abs_of_nonpos (show arccos (p.1.2) - π ≤ 0 by linarith),
        abs_of_nonpos (show arccos (q.1.2) - π ≤ 0 by linarith)]
      ring
  · have hne : i ≠ j := fun h => hij (h ▸ rfl)
    refine ⟨(arccos (z i).1.2 - arccos (z j).1.2) ^ 2 / π ^ 2, ?_, fun p q => ?_⟩
    · have : arccos (z i).1.2 - arccos (z j).1.2 ≠ 0 := sub_ne_zero.2 hij
      have := pi_pos
      positivity
    have hle : ∑ k ∈ ({i, j} : Finset (Fin n)), (odist p (z k) - odist q (z k)) ^ 2 ≤
        ∑ k, (odist p (z k) - odist q (z k)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => sq_nonneg _)
    rw [Finset.sum_pair hne] at hle
    refine le_trans ?_ hle
    rw [odist_eq, odist_eq, odist_eq, odist_eq, odist_eq, sq_abs]
    exact interval_key _ _ _ _ (hb p).1 (hb p).2 (hb q).1 (hb q).2
      (hb _).1 (hb _).2 (hb _).1 (hb _).2

end OMA.W428

theorem OMA.solution : type_of% @OMA.S_mo_428654_c2.main := by
  refine ⟨OMA.W428.odist_eq, OMA.W428.odist_zero_iff, ?_, fun _ z hz => OMA.W428.stable z hz⟩
  refine ⟨fun _ => OMA.W428.pt 0, fun p q h => ?_⟩
  have h0 := h 0
  rw [OMA.W428.odist_eq, OMA.W428.odist_eq, OMA.W428.pt_t 0 le_rfl Real.pi_pos.le,
    sub_zero, sub_zero, abs_of_nonneg (Real.arccos_nonneg _),
    abs_of_nonneg (Real.arccos_nonneg _)] at h0
  rw [OMA.W428.odist_eq, h0, sub_self, abs_zero]
