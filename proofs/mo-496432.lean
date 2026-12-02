import OMAStatements.S_mo_496432
import Mathlib

open Complex Submodule in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496432.main) := by
  intro h
  have h1 : (1 + I : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  let bΛ : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
  let e : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ (1 + I) h1).restrictScalars ℝ
  let bΓ : Module.Basis (Fin 2) ℝ ℂ := bΛ.map e
  have hbΛ0 : bΛ 0 = 1 := by simp [bΛ]
  have hbΛ1 : bΛ 1 = I := by simp [bΛ]
  have hbΓ0 : bΓ 0 = 1 + I := by simp [bΓ, e, hbΛ0]
  have hbΓ1 : bΓ 1 = -1 + I := by
    simp [bΓ, e, hbΛ1]
    ring_nf
    rw [I_sq]
    ring
  have hrange : Set.range bΛ = {1, I} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; exact hbΛ0
      · right; exact hbΛ1
    · rintro (rfl | rfl)
      · exact ⟨0, hbΛ0⟩
      · exact ⟨1, hbΛ1⟩
  have memΛ : ∀ z ∈ span ℤ (Set.range bΛ), (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rw [hrange] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
      exact ⟨⟨a + c, by simp [ha, hc]⟩, ⟨b + d, by simp [hb, hd]⟩⟩
    | smul n x _ hx =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      refine ⟨⟨n * a, ?_⟩, ⟨n * b, ?_⟩⟩
      · rw [zsmul_eq_mul]; simp [ha]
      · rw [zsmul_eq_mul]; simp [hb]
  have memΓ : ∀ z ∈ span ℤ (Set.range bΓ), ∃ k : ℤ, z.re + z.im = 2 * k := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, by simp [hbΓ0]; norm_num⟩
      · exact ⟨0, by simp [hbΓ1]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨a + c, by simp only [add_re, add_im, Int.cast_add]; linarith⟩
    | smul n x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨n * a, ?_⟩
      rw [zsmul_eq_mul]
      simp only [mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero, add_zero, Int.cast_mul]
      rw [← mul_add, ha]; ring
  have hle : span ℤ (Set.range bΓ) ≤ span ℤ (Set.range bΛ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hrange]
    fin_cases i
    · show bΓ 0 ∈ _
      rw [hbΓ0]
      exact Submodule.add_mem _ (subset_span (by simp)) (subset_span (by simp))
    · show bΓ 1 ∈ _
      rw [hbΓ1]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (subset_span (by simp))) (subset_span (by simp))
  have hidx : (span ℤ (Set.range bΓ)).toAddSubgroup.relIndex (span ℤ (Set.range bΛ)).toAddSubgroup ≠ 0 := by
    intro h0
    have := ZLattice.covolume_div_covolume_eq_relIndex' (span ℤ (Set.range bΓ)) (span ℤ (Set.range bΛ)) hle
    rw [h0, Nat.cast_zero, div_eq_zero_iff] at this
    rcases this with h2 | h2
    · exact (ZLattice.covolume_pos (μ := MeasureTheory.volume) _).ne' h2
    · exact (ZLattice.covolume_pos (μ := MeasureTheory.volume) _).ne' h2
  have hint : ∀ x ∈ span ℤ (Set.range bΛ), ∀ y ∈ span ℤ (Set.range bΛ),
      ∃ n : ℤ, OMA.S_mo_496432.alternatingForm x y = (n : ℝ) := by
    intro x hx y hy
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := memΛ x hx
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := memΛ y hy
    refine ⟨c * b - d * a, ?_⟩
    simp only [OMA.S_mo_496432.alternatingForm, RCLike.inner_apply', mul_im, conj_re, conj_im,
      ha, hb, hc, hd, Int.cast_sub, Int.cast_mul]
    ring
  have hs1 : ∀ x ∈ span ℤ ({1} : Set ℂ), x.im = 0 := by
    intro x hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp
  have hs2 : ∀ x ∈ span ℤ ({I} : Set ℂ), x.re = 0 := by
    intro x hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp
  have iso1 : OMA.S_mo_496432.IsIsotropic (span ℤ ({1} : Set ℂ)) := by
    intro x hx y hy
    simp only [OMA.S_mo_496432.alternatingForm, RCLike.inner_apply', mul_im,
      conj_re, conj_im, hs1 x hx, hs1 y hy]
    ring
  have iso2 : OMA.S_mo_496432.IsIsotropic (span ℤ ({I} : Set ℂ)) := by
    intro x hx y hy
    simp only [OMA.S_mo_496432.alternatingForm, RCLike.inner_apply', mul_im,
      conj_re, conj_im, hs2 x hx, hs2 y hy]
    ring
  have hinf : span ℤ ({1} : Set ℂ) ⊓ span ℤ ({I} : Set ℂ) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rw [Submodule.mem_bot]
    exact Complex.ext (by simpa using hs2 x hx2) (by simpa using hs1 x hx1)
  have hsup : span ℤ ({1} : Set ℂ) ⊔ span ℤ ({I} : Set ℂ) = span ℤ (Set.range bΛ) := by
    rw [hrange, ← Submodule.span_union]
    rfl
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, -, hΓ⟩ := h ℂ (span ℤ (Set.range bΛ)) (span ℤ (Set.range bΓ)) hle hidx
    hint _ _ iso1 iso2 hinf hsup
  have hmem : (1 + I : ℂ) ∈ Γ₁ ⊔ Γ₂ := by
    rw [hΓ, ← hbΓ0]
    exact subset_span ⟨0, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  have hu1 : u.im = 0 := hs1 u (hΓ₁ hu)
  have hv1 : v.re = 0 := hs2 v (hΓ₂ hv)
  have hure : u.re = 1 := by
    have := congrArg Complex.re huv
    simp only [add_re, one_re, I_re, hv1] at this
    linarith
  have hu' : u = 1 := Complex.ext (by simp [hure]) (by simp [hu1])
  have h1Γ : (1 : ℂ) ∈ span ℤ (Set.range bΓ) := by
    rw [← hu', ← hΓ]
    exact Submodule.mem_sup_left hu
  obtain ⟨k, hk⟩ := memΓ 1 h1Γ
  simp only [one_re, one_im, add_zero] at hk
  have : (1 : ℤ) = 2 * k := by exact_mod_cast hk
  omega
