import OMAStatements.S_arxiv_2212_12451_c2
import Mathlib

namespace War
open OMA.S_arxiv_2212_12451_c2 Complex

variable {N : ℕ} [NeZero N]

noncomputable abbrev chi (k : ZMod N) : ℂ := ZMod.stdAddChar k

lemma chi_one : chi (1 : ZMod N) = zeta N := by
  have := ZMod.stdAddChar_coe (N := N) 1
  simpa [chi, zeta] using this

lemma chi_add (k l : ZMod N) : chi (k + l) = chi k * chi l := AddChar.map_add_eq_mul _ _ _

lemma chi_norm (k : ZMod N) : chi k * (starRingEnd ℂ) (chi k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖chi k‖ = 1 from Circle.norm_coe _]
  simp

lemma chi_ne (k : ZMod N) : chi k ≠ 0 := fun h => by simpa [h] using chi_norm k

lemma zeta_conj : (starRingEnd ℂ) (zeta N) = (zeta N)⁻¹ := by
  rw [← chi_one]; exact eq_inv_of_mul_eq_one_right (chi_norm _)

lemma zeta_ne : zeta N ≠ 0 := by rw [← chi_one]; exact chi_ne _

lemma chi_pow (k : ZMod N) : chi k ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

/-- multiplication operators -/
def dia (f : ZMod N → ℂ) : Module.End ℂ (ZMod N → ℂ) where
  toFun p := fun k => f k * p k
  map_add' p q := by funext k; simp; ring
  map_smul' c p := by funext k; simp; ring

noncomputable def zo (r : ℝ) (u : ℂ) : Module.End ℂ (ZMod N → ℂ) := dia fun k => I * r * u * chi k
noncomputable def wo (r : ℝ) (u : ℂ) : Module.End ℂ (ZMod N → ℂ) :=
  dia fun k => I * r * (starRingEnd ℂ) u * (starRingEnd ℂ) (chi k)

def go : Module.End ℂ (ZMod N → ℂ) where
  toFun p := fun k => p (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dia_apply (f p : ZMod N → ℂ) (k : ZMod N) : dia f p k = f k * p k := rfl
lemma go_apply (p : ZMod N → ℂ) (k : ZMod N) : go p k = p (k + 1) := rfl

lemma go_pow (n : ℕ) (p : ZMod N → ℂ) (k : ZMod N) : (go ^ n) p k = p (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, go_apply, ih]
    congr 1; push_cast; ring

lemma dia_pow (f : ZMod N → ℂ) (n : ℕ) : dia f ^ n = dia (fun k => f k ^ n) := by
  induction n with
  | zero => ext p k; simp [dia_apply]
  | succ n ih =>
    apply LinearMap.ext; intro p; funext k
    rw [pow_succ', Module.End.mul_apply, ih, dia_apply, dia_apply, dia_apply]; ring

lemma u_conj {u : ℂ} (hu : ‖u‖ = 1) : u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

lemma zw (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (p : ZMod N → ℂ) : zo r u (wo r u p) = (-(r : ℂ) ^ 2) • p := by
  funext k
  simp only [zo, wo, dia_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (I ^ 2 * r ^ 2 * p k * u * (starRingEnd ℂ) u) * chi_norm k +
    (I ^ 2 * r ^ 2 * p k) * u_conj hu + (r ^ 2 * p k) * I_sq

lemma wz (r : ℝ) (u : ℂ) (p : ZMod N → ℂ) : wo r u (zo r u p) = zo r u (wo r u p) := by
  funext k
  simp only [zo, wo, dia_apply]; ring

lemma gz (r : ℝ) (u : ℂ) (p : ZMod N → ℂ) : go (zo r u p) = zeta N • zo r u (go p) := by
  funext k
  simp only [zo, dia_apply, go_apply, Pi.smul_apply, smul_eq_mul, chi_add, chi_one]; ring

lemma gw (r : ℝ) (u : ℂ) (p : ZMod N → ℂ) : go (wo r u p) = (zeta N)⁻¹ • wo r u (go p) := by
  funext k
  simp only [wo, dia_apply, go_apply, Pi.smul_apply, smul_eq_mul, chi_add, chi_one, map_mul, zeta_conj]; ring

lemma irred {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) : IsIrred (zo r u) (wo r u) (go (N := N)) := by
  classical
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hv0
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : ∀ T : Finset (ZMod N), k₀ ∉ T → ∃ v ∈ W, v k₀ ≠ 0 ∧ ∀ k ∈ T, v k = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨v, hv, hk₀, by simp⟩
    | insert j T hj ih =>
      intro hT
      rw [Finset.mem_insert, not_or] at hT
      obtain ⟨v, hv, h0, hT0⟩ := ih hT.2
      refine ⟨zo r u v - (I * r * u * chi j) • v, W.sub_mem (hW v hv).1 (W.smul_mem _ hv), ?_, ?_⟩
      · simp only [Pi.sub_apply, zo, dia_apply, Pi.smul_apply, smul_eq_mul]
        rw [← sub_mul, ← mul_sub]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero ?_) hu0) ?_) h0
        · exact_mod_cast hr.ne'
        · rw [sub_ne_zero]
          exact fun h => hT.1 (ZMod.injective_stdAddChar h)
      · intro k hk
        simp only [Pi.sub_apply, zo, dia_apply, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.1 hk with rfl | hk
        · ring
        · rw [hT0 k hk]; ring
  obtain ⟨v, hv, h0, hT⟩ := h1 (Finset.univ.erase k₀) (Finset.notMem_erase _ _)
  have h2 : (Pi.single k₀ 1 : ZMod N → ℂ) ∈ W := by
    have : (Pi.single k₀ 1 : ZMod N → ℂ) = (v k₀)⁻¹ • v := by
      funext k
      by_cases hk : k = k₀
      · subst hk; simp [h0]
      · simp [hk, hT k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)]
    rw [this]; exact W.smul_mem _ hv
  have h3 : ∀ n : ℕ, (go ^ n) (Pi.single k₀ 1 : ZMod N → ℂ) ∈ W := by
    intro n
    induction n with
    | zero => simpa using h2
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact (hW _ ih).2.2
  have h4 : ∀ k, (Pi.single k 1 : ZMod N → ℂ) ∈ W := by
    intro k
    have : (Pi.single k 1 : ZMod N → ℂ) = (go ^ (k₀ - k).val) (Pi.single k₀ 1) := by
      funext l
      rw [go_pow, ZMod.natCast_zmod_val]
      by_cases hl : l = k
      · subst hl; simp
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne]
        intro h; exact hl (by linear_combination h)
    rw [this]; exact h3 _
  rw [eq_top_iff]
  intro p _
  rw [pi_eq_sum_univ' p]
  refine W.sum_mem fun k _ => W.smul_mem _ ?_
  convert h4 k using 1

lemma warped_apply (z w : Module.End ℂ (ZMod N → ℂ)) (r : ℝ) (v) :
    warped z w r v = (z v.2 + (r : ℂ) • v.1, -(w v.1) + (r : ℂ) • v.2) := rfl

lemma mem_ker {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) (v : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    v ∈ LinearMap.ker (warped (zo r u) (wo r u) r) ↔ v.1 = -((r : ℂ)⁻¹ • zo r u v.2) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [LinearMap.mem_ker, warped_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h, _⟩
    have : v.1 = (r : ℂ)⁻¹ • ((r : ℂ) • v.1) := by rw [smul_smul, inv_mul_cancel₀ hr', one_smul]
    rw [this, eq_neg_of_add_eq_zero_right h, smul_neg]
  · intro h
    have h1 : (r : ℂ) • v.1 = -(zo r u v.2) := by
      rw [h, smul_neg, smul_smul, mul_inv_cancel₀ hr', one_smul]
    refine ⟨by rw [h1, add_neg_cancel], ?_⟩
    rw [h, map_neg, map_smul, wz, zw r hu, neg_neg, smul_smul, ← add_smul]
    have : (r : ℂ)⁻¹ * (-(r : ℂ) ^ 2) + r = 0 := by field_simp; ring
    rw [this, zero_smul]

lemma ker_range {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) :
    (LinearMap.range (warped (zo r u) (wo r u) r)).comap
      (LinearMap.ker (warped (zo (N := N) r u) (wo r u) r)).subtype = ⊥ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [eq_bot_iff]
  rintro ⟨v, hv⟩ ⟨y, hy⟩
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change v = 0
  replace hy : warped (zo r u) (wo r u) r y = v := hy
  have hsq : warped (zo r u) (wo r u) r (warped (zo r u) (wo r u) r y) =
      (2 * r : ℂ) • warped (zo r u) (wo r u) r y := by
    simp only [warped_apply, map_add, map_neg, map_smul, wz, zw r hu]
    ext k <;> simp <;> ring
  rw [hy, LinearMap.mem_ker.1 hv] at hsq
  exact (smul_eq_zero.1 hsq.symm).resolve_left (mul_ne_zero two_ne_zero hr')

/-- the kernel is a copy of `X` -/
noncomputable def kerEquiv {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) :
    LinearMap.ker (warped (zo (N := N) r u) (wo r u) r) ≃ₗ[ℂ] (ZMod N → ℂ) where
  toFun v := v.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨(-((r : ℂ)⁻¹ • zo r u q), q), (mem_ker hr hu _).2 rfl⟩
  left_inv v := Subtype.ext (Prod.ext ((mem_ker hr hu _).1 v.2).symm rfl)
  right_inv _ := rfl

noncomputable def cohEquiv {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) :
    Cohomology (warped (zo (N := N) r u) (wo r u) r) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  (Submodule.quotEquivOfEqBot _ (ker_range hr hu)).trans (kerEquiv hr hu)

lemma cohEquiv_mk {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1)
    (v : LinearMap.ker (warped (zo (N := N) r u) (wo r u) r)) :
    cohEquiv hr hu (Submodule.Quotient.mk v) = v.1.2 := rfl

lemma spin_ker {r : ℝ} (hr : 0 < r) {u a : ℂ} (hu : ‖u‖ = 1) (ha : a ^ 2 = (zeta N)⁻¹)
    (v) (hv : v ∈ LinearMap.ker (warped (zo (N := N) r u) (wo r u) r)) :
    spin a go v ∈ LinearMap.ker (warped (zo (N := N) r u) (wo r u) r) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := inv_ne_zero (zeta_ne (N := N))
    rw [← ha] at this; simp at this
  rw [mem_ker hr hu] at *
  change a • go v.1 = -((r : ℂ)⁻¹ • zo r u (a⁻¹ • go v.2))
  rw [hv, map_neg, map_smul, gz, map_smul, smul_neg]
  congr 1
  simp only [smul_smul]
  congr 1
  have h1 : a ^ 2 * zeta N = 1 := by rw [ha, inv_mul_cancel₀ zeta_ne]
  have h2 : a⁻¹ = a * zeta N := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination h1)
  rw [h2]; ring

lemma inf (r : ℝ) (hr : 0 < r) : {c : ℂ | ∃ u : ℂ, ‖u‖ = 1 ∧ c = (I * r * u) ^ N}.Infinite := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ioo (0 : ℝ) 1)
    (f := fun t => (I * r * exp ((t / N : ℝ) * I)) ^ N) ?_ ?_ (Set.Ioo_infinite one_pos)
  · intro s hs t ht h
    have e : ∀ t : ℝ, (I * r * exp ((t / N : ℝ) * I)) ^ N = (I * r) ^ N * exp (t * I) := by
      intro t
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; field_simp
    simp only [e] at h
    have h1 := mul_left_cancel₀ (pow_ne_zero N (mul_ne_zero I_ne_zero hr')) h
    have hpi := Real.pi_gt_three
    have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := s * I) (y := t * I)
      (by simp; linarith [hs.1]) (by simp; linarith [hs.2]) (by simp; linarith [ht.1]) (by simp; linarith [ht.2]) h1
    have h3 := mul_right_cancel₀ I_ne_zero h2
    exact_mod_cast h3
  · intro t _
    exact ⟨_, Complex.norm_exp_ofReal_mul_I _, rfl⟩

end War

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451_c2.main := by
  intro N _ r a hr ha
  refine ⟨War.zo r, War.wo r, War.go, ?_, ?_, War.inf r hr⟩
  · intro u hu
    refine ⟨⟨?_, ?_, ?_, ?_⟩, War.irred hr hu, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact LinearMap.ext fun p => (War.wz r u p).symm
    · exact LinearMap.ext fun p => War.gz r u p
    · exact LinearMap.ext fun p => War.gw r u p
    · refine LinearMap.ext fun p => funext fun k => ?_
      rw [War.go_pow]; simp
    · intro p q
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => rfl
    · intro p q
      unfold OMA.S_arxiv_2212_12451_c2.form
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [War.zo, War.wo, War.dia_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    · exact (War.cohEquiv hr hu).toEquiv.nontrivial
    · have h0 : ∀ v : LinearMap.ker (OMA.S_arxiv_2212_12451_c2.dirac (War.zo (N := N) r u) (War.wo r u)), v = 0 := by
        rintro ⟨v, hv⟩
        have hr2 : (-(r : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 (by exact_mod_cast hr.ne'))
        have h1 : War.zo r u v.2 = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hv)
        have h2 : -(War.wo r u v.1) = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
        have h3 := War.zw r hu v.1
        rw [neg_eq_zero.1 h2, map_zero] at h3
        have h4 := War.zw r hu v.2
        rw [← War.wz, h1, map_zero] at h4
        exact Subtype.ext (Prod.ext ((smul_eq_zero.1 h3.symm).resolve_left hr2)
          ((smul_eq_zero.1 h4.symm).resolve_left hr2))
      have : Subsingleton (LinearMap.ker (OMA.S_arxiv_2212_12451_c2.dirac (War.zo (N := N) r u) (War.wo r u))) :=
        ⟨fun v v' => by rw [h0 v, h0 v']⟩
      exact (Submodule.Quotient.mk_surjective _).subsingleton
    · exact LinearMap.ext fun p => War.zw r hu p
    · unfold War.zo
      rw [War.dia_pow]
      refine LinearMap.ext fun p => funext fun k => ?_
      rw [War.dia_apply, mul_pow, War.chi_pow, mul_one]
      rfl
  · intro u u' hu hu'
    refine ⟨fun v hv => War.spin_ker hr hu ha v hv, (War.cohEquiv hr hu).trans (War.cohEquiv hr hu').symm, ?_⟩
    intro v v₁ v' v₁' h h' he
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, War.cohEquiv_mk, War.cohEquiv_mk] at he ⊢
    rw [h, h']
    change a⁻¹ • War.go v.1.2 = a⁻¹ • War.go v'.1.2
    rw [he]
