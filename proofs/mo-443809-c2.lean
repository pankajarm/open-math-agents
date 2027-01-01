import OMAStatements.S_mo_443809_c2
import Mathlib

namespace W14D
open Module Module.End OMA.S_mo_443809_c2
open scoped ComplexOrder Pointwise

/-- On the generalized eigenspace of `μ` the `k`-th power has trace `dim * μ ^ k`. -/
lemma trace_restrict_pow {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : End ℂ V) (μ : ℂ) (hg : IsNilpotent (g - algebraMap ℂ (End ℂ V) μ)) (k : ℕ) :
    LinearMap.trace ℂ V (g ^ k) = finrank ℂ V * μ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := g ^ k) (g := g) μ
      ((Commute.refl g).pow_left k) hg
    rw [pow_succ]
    change LinearMap.trace ℂ V ((g ^ k) ∘ₗ g) = _
    rw [this, ih]; ring

lemma trace_pow {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : End ℂ V) (k : ℕ) :
    LinearMap.trace ℂ V (f ^ k) = (f.charpoly.roots.map (· ^ k)).sum := by
  classical
  have hint : DirectSum.IsInternal (fun μ : ℂ => f.maxGenEigenspace μ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
      (iSup_maxGenEigenspace_eq_top f)
  have hfin : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have hmap : ∀ μ : ℂ, Set.MapsTo f (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    fun μ => mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  have hmapk : ∀ μ : ℂ, Set.MapsTo (f ^ k) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    fun μ => mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right k) μ
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmapk, Finset.sum_multiset_map_count]
  have hset : hfin.toFinset = f.charpoly.roots.toFinset := by
    ext μ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset, ← Multiset.count_pos,
      Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, Nat.pos_iff_ne_zero, Ne, Ne,
      Submodule.finrank_eq_zero]
  rw [hset]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : (f ^ k).restrict (hmapk μ) = (f.restrict (hmap μ)) ^ k := 
    (Module.End.pow_restrict k (hmap μ) _).symm
  rw [h1, trace_restrict_pow _ μ, LinearMap.finrank_maxGenEigenspace_eq, Polynomial.count_roots,
    nsmul_eq_mul]
  have := isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
  convert! this using 1

lemma mtrace_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (M ^ k).trace = (M.charpoly.roots.map (· ^ k)).sum := by
  have h := trace_pow (Matrix.toLin' M) k
  rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.charpoly_toLin'] at h
  exact h

lemma hasSum_multiset (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ < 1) :
    ∃ L : ℂ, HasSum (fun k : ℕ => (s.map (· ^ (k + 1))).sum / ((k : ℂ) + 1)) L ∧
      Complex.exp (-L) = (s.map (fun μ => 1 - μ)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨L, hL, hexp⟩ := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
    have ha := hs a (Multiset.mem_cons_self a s)
    refine ⟨-Complex.log (1 - a) + L, ?_, ?_⟩
    · convert! (Complex.hasSum_taylorSeries_neg_log' ha).add hL using 2 with k
      rw [Multiset.map_cons, Multiset.sum_cons, add_div]
    · have h1 : 1 - a ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h] at ha
        simp at ha
      rw [neg_add, neg_neg, Complex.exp_add, Complex.exp_log h1, hexp, Multiset.map_cons,
        Multiset.prod_cons]

lemma series {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : Good A) :
    Summable (term A) ∧ A.det = Complex.exp (-∑' k, term A k) := by
  have hs : ∀ μ ∈ (1 - A).charpoly.roots, ‖μ‖ < 1 := fun μ hμ =>
    h μ (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hμ))
  obtain ⟨L, hL, hexp⟩ := hasSum_multiset _ hs
  have hL' : HasSum (term A) L := by
    convert! hL using 2 with k
    rw [term, mtrace_pow]
  refine ⟨hL'.summable, ?_⟩
  rw [hL'.tsum_eq, hexp, ← (IsAlgClosed.splits (1 - A).charpoly).eval_eq_prod_roots_of_monic
    (Matrix.charpoly_monic _), Matrix.eval_charpoly]
  simp

lemma mem_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c ν : ℂ) (hc : c ≠ 0) :
    ν ∈ spectrum ℂ (1 - c • A) ↔ ∃ μ ∈ spectrum ℂ A, ν = 1 - c * μ := by
  have h1 : (1 - c • A) = algebraMap ℂ _ 1 - c • A := by simp
  have h2 : spectrum ℂ (c • A) = c • spectrum ℂ A := by
    simpa using spectrum.unit_smul_eq_smul A (Units.mk0 c hc)
  rw [h1, ← spectrum.singleton_sub_eq, h2]
  simp only [Set.mem_sub, Set.mem_singleton_iff, exists_eq_left, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩; exact ⟨μ, hμ, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩; exact ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩

lemma normSq_one_sub (z : ℂ) : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp; ring

lemma rescale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∃ c : ℂ, Good (c • A)) ↔ ∃ w : ℂ, ∀ μ ∈ spectrum ℂ A, 0 < (w * μ).re := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun μ hμ => ?_⟩
    rcases eq_or_ne c 0 with rfl | h0
    · exfalso
      have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := by
        by_contra hn
        rw [not_nontrivial_iff_subsingleton] at hn
        rw [spectrum.of_subsingleton] at hμ
        exact hμ
      have := hc 1 (by rw [zero_smul, sub_zero, spectrum.one_eq]; rfl)
      simp at this
    · have h := hc _ ((mem_spec A c _ h0).2 ⟨μ, hμ, rfl⟩)
      have h2 : ‖1 - c * μ‖ ^ 2 < 1 := by nlinarith [norm_nonneg (1 - c * μ)]
      rw [normSq_one_sub] at h2
      nlinarith [sq_nonneg ‖c * μ‖]
  · rintro ⟨w, hw⟩
    have hfin : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
    have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ μ ∈ spectrum ℂ A,
        s * ‖w * μ‖ ^ 2 < 2 * (w * μ).re := by
      rw [Filter.eventually_all_finite hfin]
      intro μ hμ
      have hc : Filter.Tendsto (fun s : ℝ => s * ‖w * μ‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have : Continuous (fun s : ℝ => s * ‖w * μ‖ ^ 2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually_lt_const (by linarith [hw μ hμ])
    obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    rcases eq_or_ne w 0 with rfl | hw0
    · refine ⟨1, fun ν hν => ?_⟩
      obtain ⟨μ, hμ, -⟩ := (mem_spec A 1 ν one_ne_zero).1 hν
      have := hw μ hμ
      simp at this
    · refine ⟨s * w, fun ν hν => ?_⟩
      obtain ⟨μ, hμ, rfl⟩ := (mem_spec A _ ν (mul_ne_zero (by exact_mod_cast hs0.ne') hw0)).1 hν
      have h1 := hs μ hμ
      have h2 : ‖1 - s * w * μ‖ ^ 2 < 1 := by
        rw [normSq_one_sub, mul_assoc, Complex.re_ofReal_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
        nlinarith
      nlinarith [norm_nonneg (1 - s * w * μ)]

lemma posDef_good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) (hA : A.PosDef) :
    A.trace ≠ 0 ∧ Good (A.trace⁻¹ • A) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos := hA.eigenvalues_pos
  set T : ℝ := ∑ i, hA.1.eigenvalues i with hT
  have htr : A.trace = (T : ℂ) := by
    rw [hA.1.trace_eq_sum_eigenvalues, hT]; push_cast; rfl
  have hT0 : 0 < T := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hT1 : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  refine ⟨htr ▸ hT1, fun ν hν => ?_⟩
  rw [htr] at hν
  obtain ⟨μ, hμ, rfl⟩ := (mem_spec A _ ν (inv_ne_zero hT1)).1 hν
  rw [hA.1.spectrum_eq_image_range] at hμ
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hμ
  have h1 : hA.1.eigenvalues i ≤ T :=
    Finset.single_le_sum (f := hA.1.eigenvalues) (fun j _ => (hpos j).le) (Finset.mem_univ i)
  have h2 : (1 : ℂ) - (T : ℂ)⁻¹ * ((hA.1.eigenvalues i : ℝ) : ℂ) =
      ((1 - T⁻¹ * hA.1.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
  change ‖(1 : ℂ) - (T : ℂ)⁻¹ * ((hA.1.eigenvalues i : ℝ) : ℂ)‖ < 1
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h3 : 0 < T⁻¹ * hA.1.eigenvalues i := mul_pos (inv_pos.2 hT0) (hpos i)
  have h4 : T⁻¹ * hA.1.eigenvalues i ≤ 1 := by
    rw [inv_mul_le_iff₀ hT0]; linarith
  constructor <;> linarith

end W14D

open W14D OMA.S_mo_443809_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_443809_c2.main := by
  intro n A
  refine ⟨series A, rescale A, fun h hc => ?_, fun hn hA => ?_⟩
  · obtain ⟨w, hw⟩ := (rescale A).1 hc
    have h1 := hw 1 (h 1 (by simp))
    have h2 := hw (-1) (h (-1) (by simp))
    simp at h1 h2
    linarith
  · obtain ⟨h0, hg⟩ := posDef_good A hn hA
    obtain ⟨hs, hd⟩ := series _ hg
    refine ⟨hg, hs, ?_⟩
    rw [← hd, Matrix.det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0,
      one_pow, one_mul]
