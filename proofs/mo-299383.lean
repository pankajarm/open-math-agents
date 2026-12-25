import OMAStatements.S_mo_299383
import Mathlib

namespace OMA_H_S

lemma expmem {A : Type} [CStarAlgebra A] (I : Ideal A) [I.IsTwoSided] (hI : IsClosed (I : Set A))
    (x : A) (hx : x * x - 1 ∈ I) : NormedSpace.exp (Complex.I • (Real.pi • x)) + 1 ∈ I := by
  set z : ℂ := Complex.I * (Real.pi : ℂ) with hz
  have e1 : Complex.I • (Real.pi • x) = z • x := by
    rw [hz, mul_smul, Complex.coe_smul]
  rw [e1]
  have hs : ∀ w : ℂ, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * w ^ n) (Complex.exp w) := by
    intro w
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
    rw [← Complex.exp_eq_exp_ℂ] at this
    simpa [smul_eq_mul] using this
  have h1 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z • x) ^ n) (NormedSpace.exp (z • x)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • x)
  set p : A := (2⁻¹ : ℂ) • (1 + x) with hp
  set q : A := (2⁻¹ : ℂ) • (1 - x) with hq
  have ha := (hs z).smul_const p
  have hb := (hs (-z)).smul_const q
  have h2 := ha.add hb
  have ez : Complex.exp z = -1 := by
    rw [hz, mul_comm]; exact Complex.exp_pi_mul_I
  have ez' : Complex.exp (-z) = -1 := by
    rw [Complex.exp_neg, ez]; norm_num
  have pq : p + q = 1 := by
    rw [hp, hq, ← smul_add]
    have : (1 + x) + (1 - x) = (2 : ℂ) • (1 : A) := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have pq' : p - q = x := by
    rw [hp, hq, ← smul_sub]
    have : (1 + x) - (1 - x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  rw [ez, ez', ← smul_add, pq, neg_one_smul] at h2
  have h3 := h1.sub h2
  rw [sub_neg_eq_add] at h3
  refine hI.mem_of_tendsto h3 (Filter.Eventually.of_forall fun s => ?_)
  refine I.sum_mem fun n _ => ?_
  have e2 : (n.factorial : ℂ)⁻¹ • (z • x) ^ n -
      (((n.factorial : ℂ)⁻¹ * z ^ n) • p + ((n.factorial : ℂ)⁻¹ * (-z) ^ n) • q)
      = ((n.factorial : ℂ)⁻¹ * z ^ n) • (x ^ n - x ^ (n % 2)) := by
    rw [smul_pow, smul_smul, smul_sub]
    congr 1
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_pow, ← smul_add, pq, Nat.even_iff.1 h, pow_zero]
    · rw [h.neg_pow, mul_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, pq', Nat.odd_iff.1 h, pow_one]
  rw [e2, Algebra.smul_def]
  refine I.mul_mem_left _ ?_
  have e3 : x ^ n - x ^ (n % 2) = ((x * x) ^ (n / 2) - 1) * x ^ (n % 2) := by
    rw [sub_mul, one_mul, ← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e3, ← geom_sum_mul]
  exact I.mul_mem_right _ (I.mul_mem_left _ hx)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_299383.main := by
  intro A _ _ _ J _ hJ
  have key : ∀ F : A, IsSelfAdjoint F → F * F - 1 ∈ J → ∀ c : ℝ, 0 < c → algebraMap ℝ A c ≤ F * F →
      ∃ Φ : ℝ → A, Continuous Φ ∧ Φ 0 = F ∧ Φ 1 * Φ 1 = 1 ∧
        (∀ t, IsSelfAdjoint (Φ t) ∧ IsUnit (Φ t) ∧ Φ t - F ∈ J ∧ Φ t * Φ t - 1 ∈ J) ∧
        (∀ a : A, Commute a F → ∀ t, Commute a (Φ t)) ∧
        (∀ a : A, a * F = -(F * a) → ∀ t, a * Φ t = -(Φ t * a)) := by
    intro F hF hm c hc hle
    set k : ℝ → ℝ := fun y => (Real.sqrt (max y c))⁻¹ with hk
    set m : ℝ → ℝ := fun y => -(Real.sqrt (max y c) * (Real.sqrt (max y c) + 1))⁻¹ with hmm
    have hpos : ∀ y, 0 < Real.sqrt (max y c) := fun y =>
      Real.sqrt_pos.2 (lt_of_lt_of_le hc (le_max_right _ _))
    have kc : Continuous k := by
      rw [hk]
      exact (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ fun y => (hpos y).ne'
    have mc : Continuous m := by
      rw [hmm]
      refine Continuous.neg (Continuous.inv₀ ?_ fun y => (mul_pos (hpos y) (by linarith [hpos y])).ne')
      exact (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).mul
        ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).add continuous_const)
    have hFF : F * F = cfc (fun x : ℝ => x * x) F := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) F, cfc_id' ℝ F]
    have hsp : ∀ x ∈ spectrum ℝ F, c ≤ x * x := by
      rw [hFF] at hle
      exact (algebraMap_le_cfc_iff (fun x : ℝ => x * x) c F).1 hle
    have hsa : IsSelfAdjoint (F * F) := by
      rw [hFF]; exact cfc_predicate _ _
    have hsp2 : ∀ y ∈ spectrum ℝ (F * F), c ≤ y := by
      exact (algebraMap_le_iff_le_spectrum (a := F * F) hsa).1 hle
    set K : A := cfc k (F * F) with hK
    set s : ℝ → ℝ := fun t => max 0 (min t 1) with hsd
    have s01 : ∀ t, 0 ≤ s t ∧ s t ≤ 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    set Φ : ℝ → A := fun t => (1 - s t) • F + s t • (F * K) with hΦ
    have hKc : K = cfc (fun x => k (x * x)) F := by
      rw [hK, hFF]
      exact (cfc_comp' k (fun x : ℝ => x * x) F kc.continuousOn (continuous_id.mul continuous_id).continuousOn hF).symm
    have kcc : Continuous fun x : ℝ => k (x * x) := kc.comp (continuous_id.mul continuous_id)
    have hFK : F * K = cfc (fun x => x * k (x * x)) F := by
      rw [cfc_mul (fun x : ℝ => x) (fun x => k (x * x)) F continuousOn_id kcc.continuousOn,
        cfc_id' ℝ F, hKc]
    have hcf : ∀ t, Φ t = cfc (fun x => (1 - s t) * x + s t * (x * k (x * x))) F := by
      intro t
      have c2 : Continuous fun x : ℝ => x * k (x * x) := continuous_id.mul kcc
      rw [cfc_add (a := F) (fun x => (1 - s t) * x) (fun x => s t * (x * k (x * x)))
        (by fun_prop) (continuous_const.mul c2).continuousOn,
        cfc_const_mul (1 - s t) (fun x : ℝ => x) F continuousOn_id,
        cfc_const_mul (s t) (fun x => x * k (x * x)) F c2.continuousOn, cfc_id' ℝ F, ← hFK]
    have hKJ : K - 1 ∈ J := by
      have e : K - 1 = (F * F - 1) * cfc m (F * F) := by
        have l : K - 1 = cfc (fun y => k y - 1) (F * F) := by
          rw [cfc_sub k (fun _ => (1:ℝ)) (F * F) kc.continuousOn continuousOn_const,
            cfc_const_one ℝ (F * F)]
        have r : F * F - 1 = cfc (fun y : ℝ => y - 1) (F * F) := by
          rw [cfc_sub (fun y : ℝ => y) (fun _ => (1:ℝ)) (F * F) continuousOn_id continuousOn_const,
            cfc_const_one ℝ (F * F), cfc_id' ℝ (F * F)]
        rw [l, r, ← cfc_mul (fun y : ℝ => y - 1) m (F * F) (by fun_prop) mc.continuousOn]
        refine cfc_congr fun y hy => ?_
        have hy' := hsp2 y hy
        simp only [hk, hmm, max_eq_left hy']
        have h0 : 0 ≤ y := hc.le.trans hy'
        have h1 : 0 < Real.sqrt y := Real.sqrt_pos.2 (hc.trans_le hy')
        have h2 := Real.mul_self_sqrt h0
        have h3 : Real.sqrt y + 1 ≠ 0 := by positivity
        have h4 := h1.ne'
        field_simp
        linear_combination -h2
      rw [e]; exact J.mul_mem_right _ hm
    have hd : ∀ t, Φ t - F ∈ J := by
      intro t
      have e : Φ t - F = algebraMap ℝ A (s t) * (F * (K - 1)) := by
        rw [← Algebra.smul_def, mul_sub, mul_one, hΦ]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      rw [e]; exact J.mul_mem_left _ (J.mul_mem_left _ hKJ)
    refine ⟨Φ, ?_, ?_, ?_, fun t => ⟨?_, ?_, hd t, ?_⟩, ?_, ?_⟩
    · have : Continuous s := by rw [hsd]; fun_prop
      rw [hΦ]; fun_prop
    · have : s 0 = 0 := by simp [hsd]
      simp [hΦ, this]
    · have : s 1 = 1 := by simp [hsd]
      have e : Φ 1 = F * K := by simp [hΦ, this]
      have c2 : Continuous fun x : ℝ => x * k (x * x) := continuous_id.mul kcc
      rw [e, hFK, ← cfc_mul _ _ F c2.continuousOn c2.continuousOn, ← cfc_const_one ℝ F]
      refine cfc_congr fun x hx => ?_
      have h := hsp x hx
      have h0 : 0 < x * x := hc.trans_le h
      have h2 := Real.mul_self_sqrt h0.le
      simp only [hk, max_eq_left h]
      rw [mul_mul_mul_comm, ← mul_inv, h2]
      exact mul_inv_cancel₀ h0.ne'
    · rw [hcf]; exact cfc_predicate _ _
    · have c2 : Continuous fun x : ℝ => x * k (x * x) := continuous_id.mul kcc
      have cg : Continuous fun x : ℝ => (1 - s t) * x + s t * (x * k (x * x)) :=
        (continuous_const.mul continuous_id).add (continuous_const.mul c2)
      rw [hcf]
      refine (isUnit_cfc_iff _ F cg.continuousOn).2 ?_
      intro x hx
      have h := hsp x hx
      have hx0 : x ≠ 0 := by
        rintro rfl; simp at h; linarith
      have h1 : 0 < k (x * x) := inv_pos.2 (hpos _)
      have e : (1 - s t) * x + s t * (x * k (x * x)) = x * ((1 - s t) + s t * k (x * x)) := by ring
      rw [e]
      refine mul_ne_zero hx0 (ne_of_gt ?_)
      rcases (s01 t).1.lt_or_eq with h5 | h5
      · have := mul_pos h5 h1
        linarith [(s01 t).2]
      · rw [← h5]; norm_num
    · have e : Φ t * Φ t - 1 = (F * F - 1) + F * (Φ t - F) + (Φ t - F) * Φ t := by noncomm_ring
      rw [e]
      exact J.add_mem (J.add_mem hm (J.mul_mem_left _ (hd t))) (J.mul_mem_right _ (hd t))
    · intro a ha t
      have : Commute a K := ((ha.mul_right ha).symm.cfc_real k).symm
      exact (ha.smul_right _).add_right ((ha.mul_right this).smul_right _)
    · intro a ha t
      have h2 : Commute a (F * F) := by
        show a * (F * F) = F * F * a
        rw [← mul_assoc, ha, neg_mul, mul_assoc, ha, mul_neg, neg_neg, mul_assoc]
      have hak : Commute a K := (h2.symm.cfc_real k).symm
      have h3 : a * (F * K) = -(F * K * a) := by
        rw [← mul_assoc, ha, neg_mul, mul_assoc, hak.eq, mul_assoc]
      simp only [hΦ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ha, h3, smul_neg, neg_add]
  constructor
  · intro n γ e hC F hF c hc hle
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := key F hF.1 hF.2.1 c hc hle
    refine ⟨Φ, h1, h2, h3, fun t _ => ⟨⟨(h4 t).1, (h4 t).2.2.2, h6 _ hF.2.2.1 t, fun i => h6 _ (hF.2.2.2 i) t⟩, (h4 t).2.1, (h4 t).2.2.1⟩, h5⟩
  · intro F hs hm c hc hle
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := key F hs hm c hc hle
    refine ⟨fun t => OMA.S_mo_299383.oddIndexUnitary (Φ t), ?_, ?_, ?_, fun t _ => ⟨?_, ?_⟩⟩
    · unfold OMA.S_mo_299383.oddIndexUnitary
      have : Continuous fun t => Complex.I • (Real.pi • Φ t) := by fun_prop
      letI inst1 := NormedAlgebra.restrictScalars ℚ ℂ A
      exact (NormedSpace.exp_continuous.comp this).neg
    · simp only [h2]
    · have := OMA_H_S.expmem (⊥ : Ideal A) (by simp) (Φ 1) (by simp [h3])
      rw [Ideal.mem_bot] at this
      unfold OMA.S_mo_299383.oddIndexUnitary
      simp only [eq_neg_of_add_eq_zero_left this, neg_neg]
    · have hsa : IsSelfAdjoint (Real.pi • Φ t) := (IsSelfAdjoint.all Real.pi).smul (h4 t).1
      have := (selfAdjoint.expUnitary ⟨_, hsa⟩).2
      rw [selfAdjoint.expUnitary_coe] at this
      unfold OMA.S_mo_299383.oddIndexUnitary
      rw [Unitary.mem_iff] at this ⊢
      simpa only [star_neg, neg_mul_neg] using this
    · have := J.neg_mem (OMA_H_S.expmem J hJ (Φ t) (h4 t).2.2.2)
      unfold OMA.S_mo_299383.oddIndexUnitary
      rwa [neg_add, ← sub_eq_add_neg] at this
