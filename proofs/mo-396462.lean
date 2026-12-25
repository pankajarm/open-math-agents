import OMAStatements.S_mo_396462

namespace OMA.S_mo_396462.Sol6

theorem cancel {A : Type*} [CommRing A] (π : A) (h : ∀ x : A, π * x = 0 → x = 0) :
    ∀ (k : ℕ) (z : A), π ^ k * z = 0 → z = 0 := by
  intro k
  induction k with
  | zero => intro z hz; simpa using hz
  | succ k ih =>
    intro z hz
    apply ih
    apply h
    rw [← hz]; ring

theorem decomp {A : Type*} [CommRing A] (π : A)
    (hsep : (⨅ n : ℕ, (Ideal.span {π}) ^ n) = ⊥) (x : A) (hx : x ≠ 0) :
    ∃ (a : ℕ) (x' : A), x = π ^ a * x' ∧ x' ∉ Ideal.span {π} := by
  by_contra hc
  push_neg at hc
  apply hx
  have key : ∀ n : ℕ, ∃ z, x = π ^ n * z := by
    intro n
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hc n z hz)
      exact ⟨w, by rw [hz, ← hw]; ring⟩
  have : x ∈ (⨅ n : ℕ, (Ideal.span {π}) ^ n) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨z, hz⟩ := key n
    rw [Ideal.span_singleton_pow, hz]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hsep] at this
  simpa using this

end OMA.S_mo_396462.Sol6

open OMA.S_mo_396462.Sol6

theorem OMA.solution : type_of% @OMA.S_mo_396462.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S _ p hp _
    constructor
    · intro h
      have h1 : pNilradical S p = ⊥ := pNilradical_eq_bot_of_frobenius_inj S p h
      rw [pNilradical_eq_nilradical hp.out.one_lt] at h1
      constructor
      intro x hx
      have : x ∈ nilradical S := hx
      rw [h1] at this
      simpa using this
    · intro h
      exact frobenius_inj S p
  · intro A _ π hnzd hsep hred
    constructor
    intro x hx
    by_contra hx0
    obtain ⟨a, x', rfl, hx'⟩ := decomp π hsep x hx0
    obtain ⟨n, hn⟩ := hx
    have h2 : x' ^ n = 0 := by
      apply cancel π hnzd (a * n)
      rw [← hn]; ring
    have h3 : IsNilpotent (Ideal.Quotient.mk (Ideal.span {π}) x') :=
      ⟨n, by rw [← map_pow, h2, map_zero]⟩
    have h4 := hred.eq_zero _ h3
    rw [Ideal.Quotient.eq_zero_iff_mem] at h4
    exact hx' h4
  · intro A _ π hnzd hsep hdom
    have hnt : Nontrivial A := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      have : Subsingleton (A ⧸ Ideal.span {π}) := Quotient.instSubsingletonQuotient _
      exact not_subsingleton _ this
    have : NoZeroDivisors A := by
      constructor
      intro x y hxy
      by_contra hc
      push_neg at hc
      obtain ⟨a, x', rfl, hx'⟩ := decomp π hsep x hc.1
      obtain ⟨b, y', rfl, hy'⟩ := decomp π hsep y hc.2
      have h2 : x' * y' = 0 := by
        apply cancel π hnzd (a + b)
        rw [← hxy]; ring
      have h3 : Ideal.Quotient.mk (Ideal.span {π}) x' * Ideal.Quotient.mk (Ideal.span {π}) y' = 0 := by
        rw [← map_mul, h2, map_zero]
      rcases mul_eq_zero.mp h3 with h | h
      · exact hx' (Ideal.Quotient.eq_zero_iff_mem.mp h)
      · exact hy' (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact NoZeroDivisors.to_isDomain A
  · intro R M N _ _ _ _ _ _ _ _ _ π hπ htf φ hsurj hinj
    have hJ : Ideal.span {π} ≤ Ideal.jacobson ⊥ :=
      ((Ideal.span_le.mpr (by simpa using hπ)).trans (IsLocalRing.maximalIdeal_le_jacobson _))
    constructor
    · rw [← LinearMap.ker_eq_bot]
      have hfg : (LinearMap.ker φ).FG := IsNoetherian.noetherian _
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {π}) _ hfg _ hJ
      intro x hx
      rw [LinearMap.mem_ker] at hx
      obtain ⟨x', rfl⟩ := hinj x ⟨0, by simp [hx]⟩
      have hx' : x' ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        apply htf
        rw [← map_smul]; exact hx
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hx'
    · rw [← LinearMap.range_eq_top]
      apply top_le_iff.mp
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.mp inferInstance) hJ
      intro y _
      obtain ⟨x, y', rfl⟩ := hsurj y
      exact Submodule.add_mem_sup (LinearMap.mem_range_self φ x)
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
