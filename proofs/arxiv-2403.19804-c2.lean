import OMAStatements.S_arxiv_2403_19804_c2
import Mathlib

namespace KentZ1d
open OMA.S_arxiv_2403_19804_c2 Polynomial Module

variable {K : Type} [Field K]

lemma fin_deg (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv K n).symm

lemma rank_deg (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq]; simp

lemma fin_of_le {U : Submodule K K[X]} {n : ℕ} (h : U ≤ degreeLT K n) : FiniteDimensional K U := by
  haveI := fin_deg (K := K) n
  exact Submodule.finiteDimensional_of_le h

/-- multiplication by `X` -/
noncomputable abbrev mx : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X

lemma mul_inj {f : K[X]} (hf : f ≠ 0) : Function.Injective (LinearMap.mulLeft K f) := by
  intro a b h
  exact mul_left_cancel₀ hf h

lemma rank_map {f : K[X]} (hf : f ≠ 0) (U : Submodule K K[X]) :
    finrank K (U.map (LinearMap.mulLeft K f)) = finrank K U :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mul_inj hf) U)).symm

lemma rank_mult {f : K[X]} (hf : f ≠ 0) (k : ℕ) : finrank K (multiples f k) = k := by
  rw [multiples, rank_map hf, rank_deg]

lemma deg_map {U : Submodule K K[X]} {n : ℕ} (h : U ≤ degreeLT K n) :
    U.map mx ≤ degreeLT K (n + 1) := by
  rintro _ ⟨u, hu, rfl⟩
  have := mem_degreeLT.1 (h hu)
  rw [mem_degreeLT]
  by_cases h0 : u = 0
  · simp [h0, WithBot.bot_lt_coe]
  · simp only [LinearMap.mulLeft_apply]
    rw [degree_eq_natDegree h0] at this
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero h0), natDegree_X_mul h0]
    have h2 : u.natDegree < n := by exact_mod_cast this
    exact_mod_cast Nat.succ_lt_succ h2

lemma growth {U : Submodule K K[X]} {n : ℕ} (h : U ≤ degreeLT K n) (h0 : U ≠ ⊥) :
    ¬ U.map mx ≤ U := by
  intro hU
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hk : ∀ k : ℕ, X ^ k * u ∈ U := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      have := hU (Submodule.mem_map_of_mem (f := mx) ih)
      simpa [pow_succ', mul_assoc] using this
  have := mem_degreeLT.1 (h (hk n))
  have hne : (X ^ n * u : K[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu0
  rw [degree_eq_natDegree hne, natDegree_mul (pow_ne_zero _ X_ne_zero) hu0, natDegree_X_pow] at this
  have h2 : n + u.natDegree < n := by exact_mod_cast this
  omega

lemma sup_le' {U : Submodule K K[X]} {n : ℕ} (h : U ≤ degreeLT K n) :
    U ⊔ U.map mx ≤ degreeLT K (n + 1) :=
  sup_le (h.trans (degreeLT_mono (by omega))) (deg_map h)

lemma growth_rank {U : Submodule K K[X]} {n : ℕ} (h : U ≤ degreeLT K n) (h0 : 1 ≤ finrank K U) :
    finrank K U + 1 ≤ finrank K (U ⊔ U.map mx : Submodule K K[X]) := by
  haveI := fin_of_le (sup_le' h)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun he => ?_)
  refine growth h ?_ (le_sup_right.trans he.symm.le)
  rintro rfl
  simp at h0

lemma deg_step (k : ℕ) (hk : 1 ≤ k) :
    degreeLT K k ⊔ (degreeLT K k).map mx = degreeLT K (k + 1) := by
  classical
  apply le_antisymm (sup_le' le_rfl)
  rw [degreeLT_eq_span_X_pow (n := k + 1), Submodule.span_le]
  intro g hg
  simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  have hm : ∀ j < k, (X ^ j : K[X]) ∈ degreeLT K k := fun j hj => by
    rw [mem_degreeLT, degree_X_pow]; exact_mod_cast hj
  rcases i with _ | i
  · exact Submodule.mem_sup_left (hm 0 (by omega))
  · refine Submodule.mem_sup_right ⟨X ^ i, hm i (by omega), ?_⟩
    simp [pow_succ']

lemma mult_step (f : K[X]) (k : ℕ) (hk : 1 ≤ k) :
    multiples f k ⊔ (multiples f k).map mx = multiples f (k + 1) := by
  have hc : mx ∘ₗ LinearMap.mulLeft K f = LinearMap.mulLeft K f ∘ₗ mx :=
    LinearMap.ext fun x => mul_left_comm X f x
  rw [multiples, multiples, ← deg_step k hk, Submodule.map_sup, ← Submodule.map_comp,
    ← Submodule.map_comp, hc]

lemma mult_one (f : K[X]) : multiples f 1 = Submodule.span K {f} := by
  classical
  rw [multiples, degreeLT_eq_span_X_pow]
  simp [Submodule.map_span]

lemma classify (k : ℕ) (hk : 1 ≤ k) : ∀ (n : ℕ) (U : Submodule K K[X]), U ≤ degreeLT K n →
    finrank K U = k → finrank K (U ⊔ U.map mx : Submodule K K[X]) = k + 1 →
    ∃ f : K[X], f.Monic ∧ U = multiples f k := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n U _ h1 _
    obtain ⟨⟨u, hu⟩, hu0, hspan⟩ := finrank_eq_one_iff'.1 h1
    have hu0' : u ≠ 0 := fun h => hu0 (by simpa using h)
    refine ⟨u * C u.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hu0', ?_⟩
    rw [mult_one]
    have hc : u.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hu0')
    have h2 : u * C u.leadingCoeff⁻¹ = u.leadingCoeff⁻¹ • u := by rw [mul_comm, smul_eq_C_mul]
    rw [h2, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
      exact Submodule.mem_span_singleton.2 ⟨c, by simpa using congrArg Subtype.val hc⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hu
  | succ k hk ih =>
    intro n U hU h1 h2
    haveI := fin_of_le hU
    haveI := fin_of_le (deg_map hU)
    set U' := U ⊓ U.comap mx with hU'
    have hmap : U'.map mx = U.map mx ⊓ U := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Submodule.mem_map_of_mem hu.1, hu.2⟩
      · rintro ⟨⟨u, hu, rfl⟩, hw⟩
        exact ⟨u, ⟨hu, hw⟩, rfl⟩
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq U (U.map mx)
    rw [h2, h1, rank_map X_ne_zero, h1, inf_comm, ← hmap, rank_map X_ne_zero] at h3
    have h4 : finrank K U' = k := by omega
    have hle : U' ≤ degreeLT K n := inf_le_left.trans hU
    have h5 := growth_rank hle (by omega)
    have h6 : U' ⊔ U'.map mx ≤ U := sup_le inf_le_left (hmap.le.trans inf_le_right)
    have h7 : U' ⊔ U'.map mx = U := Submodule.eq_of_le_of_finrank_le h6 (by omega)
    obtain ⟨f, hf, hfU⟩ := ih n U' hle h4 (by rw [h7, h1])
    exact ⟨f, hf, by rw [← h7, hfU, mult_step f k hk]⟩

lemma mem_mult_self (f : K[X]) {k j : ℕ} (h : j < k) : f * X ^ j ∈ multiples f k :=
  ⟨X ^ j, by rw [SetLike.mem_coe, mem_degreeLT, degree_X_pow]; exact_mod_cast h, rfl⟩

lemma mult_le {f : K[X]} (hf : f ≠ 0) (k n : ℕ) (h : f.natDegree + k ≤ n) :
    multiples f k ≤ degreeLT K n := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' := mem_degreeLT.1 hg
  rw [mem_degreeLT, LinearMap.mulLeft_apply]
  by_cases h0 : g = 0
  · simp [h0, WithBot.bot_lt_coe]
  · rw [degree_eq_natDegree h0] at hg'
    rw [degree_eq_natDegree (mul_ne_zero hf h0), natDegree_mul hf h0]
    have h2 : g.natDegree < k := by exact_mod_cast hg'
    exact_mod_cast (by omega : f.natDegree + g.natDegree < n)

lemma dvd_of_mem {f g : K[X]} {k : ℕ} (h : g ∈ multiples f k) : f ∣ g := by
  obtain ⟨w, _, rfl⟩ := h
  exact ⟨w, rfl⟩

lemma lower {N e₁ e₂ : ℕ} {W : Submodule K K[X] × Submodule K K[X]} (he : 1 ≤ e₂)
    (h : W ∈ quiverGr K N e₁ e₂) : W.2 ⊔ W.2.map mx ≤ W.1 ∧
      e₂ + 1 ≤ finrank K (W.2 ⊔ W.2.map mx : Submodule K K[X]) ∧
      finrank K (W.2 ⊔ W.2.map mx : Submodule K K[X]) ≤ e₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hle : W.2 ⊔ W.2.map mx ≤ W.1 := sup_le h5 (by rintro _ ⟨g, hg, rfl⟩; exact h6 g hg)
  haveI := fin_of_le h1
  have hg := growth_rank h2 (by omega)
  exact ⟨hle, by omega, h3 ▸ Submodule.finrank_mono hle⟩

end KentZ1d

open KentZ1d OMA.S_arxiv_2403_19804_c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804_c2.main := by
  intro K _ N e₂ he
  constructor
  · intro e₁
    constructor
    · rintro ⟨W, hW⟩
      have h := lower he hW
      obtain ⟨h1, _, h3, _⟩ := hW
      haveI := fin_deg (K := K) (N + 1)
      have h4 := Submodule.finrank_mono h1
      rw [rank_deg, h3] at h4
      exact ⟨by omega, h4⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(degreeLT K e₁, degreeLT K e₂), degreeLT_mono h2, degreeLT_mono (by omega),
        rank_deg _, rank_deg _, degreeLT_mono (by omega), fun g hg => ?_⟩
      exact degreeLT_mono h1 (deg_map le_rfl (Submodule.mem_map_of_mem (f := mx) hg))
  · intro hN
    refine ⟨?_, ?_, ?_⟩
    · rintro f ⟨hf, hd⟩
      have hd' : f.natDegree ≤ N - e₂ := hd
      have hs := mult_step f e₂ he
      refine ⟨mult_le hf.ne_zero _ _ (by omega), mult_le hf.ne_zero _ _ (by omega),
        rank_mult hf.ne_zero _, rank_mult hf.ne_zero _, le_sup_left.trans hs.le, fun g hg => ?_⟩
      exact hs.le (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := mx) hg))
    · rintro f ⟨hf, _⟩ g ⟨hg, _⟩ hfg
      have h2 : multiples f e₂ = multiples g e₂ := congrArg Prod.snd hfg
      have hff : f ∈ multiples f e₂ := by simpa using mem_mult_self f (show 0 < e₂ by omega)
      have hgg : g ∈ multiples g e₂ := by simpa using mem_mult_self g (show 0 < e₂ by omega)
      exact eq_of_monic_of_associated hf hg
        (associated_of_dvd_dvd (dvd_of_mem (h2 ▸ hgg)) (dvd_of_mem (h2 ▸ hff)))
    · intro W hW
      have h := lower he hW
      obtain ⟨h1, h2, h3, h4, _⟩ := hW
      obtain ⟨f, hf, hfU⟩ := classify e₂ he N W.2 h2 h4 (by omega)
      haveI := fin_of_le h1
      have h5 : W.2 ⊔ W.2.map mx = W.1 := Submodule.eq_of_le_of_finrank_le h.1 (by omega)
      refine ⟨f, ⟨hf, ?_⟩, ?_⟩
      · have h6 := h2 (hfU ▸ mem_mult_self f (show e₂ - 1 < e₂ by omega))
        rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hf.ne_zero (pow_ne_zero _ X_ne_zero)),
          natDegree_mul hf.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h6
        have h7 : f.natDegree + (e₂ - 1) < N := by exact_mod_cast h6
        show f.natDegree ≤ N - e₂
        omega
      · refine Prod.ext ?_ hfU.symm
        rw [← h5, hfU]
        exact (mult_step f e₂ he).symm
