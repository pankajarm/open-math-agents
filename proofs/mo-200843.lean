import OMAStatements.S_mo_200843
import Mathlib

namespace OMA.W200

open MvPowerSeries Classical

theorem le_single_eq {M j : ℕ} {q : ℕ →₀ ℕ} (h : q ≤ Finsupp.single M j) :
    q = Finsupp.single M (q M) := by
  ext i
  by_cases hi : i = M
  · subst hi; simp
  · have := h i
    simp only [Finsupp.single_apply, Ne.symm hi, if_false] at this ⊢
    omega

variable (k : Type*) [Field k]

noncomputable def J (n : ℕ) : Ideal (MvPowerSeries ℕ k) where
  carrier := {g | ∃ N : ℕ, ∀ M, N ≤ M → ∀ j, j ≤ n → coeff (Finsupp.single M j) g = 0}
  zero_mem' := ⟨0, by intros; simp⟩
  add_mem' := by
    rintro a b ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨max N1 N2, fun M hM j hj => ?_⟩
    rw [map_add, h1 M (le_of_max_le_left hM) j hj, h2 M (le_of_max_le_right hM) j hj, add_zero]
  smul_mem' := by
    rintro c g ⟨N, h⟩
    refine ⟨N, fun M hM j hj => ?_⟩
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hle : p.2 ≤ Finsupp.single M j := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp]; exact le_add_self
    have hq := le_single_eq hle
    have hjj : p.2 M ≤ j := by
      have := hle M; simpa using this
    rw [hq, h M hM _ (le_trans hjj hj), mul_zero]

noncomputable def e (m : ℕ) : MvPowerSeries ℕ k :=
  fun d => if ∃ i, d = Finsupp.single i m then 1 else 0

theorem e_mem (n : ℕ) : e k (n + 1) ∈ J k n := by
  refine ⟨0, fun M _ j hj => ?_⟩
  rw [coeff_apply]
  unfold e
  rw [if_neg]
  rintro ⟨i, hi⟩
  rw [Finsupp.single_eq_single_iff] at hi
  omega

theorem e_not_mem (n : ℕ) : e k (n + 1) ∉ J k (n + 1) := by
  rintro ⟨N, h⟩
  have := h N le_rfl (n + 1) le_rfl
  rw [coeff_apply] at this
  unfold e at this
  rw [if_pos ⟨N, rfl⟩] at this
  exact one_ne_zero this

theorem J_anti (n : ℕ) : J k (n + 1) ≤ J k n := by
  rintro g ⟨N, h⟩
  exact ⟨N, fun M hM j hj => h M hM j (by omega)⟩

theorem I_le (n : ℕ) : OMA.S_mo_200843.variableIdeal k ≤ J k n := by
  unfold OMA.S_mo_200843.variableIdeal
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨i + 1, fun M hM j _ => ?_⟩
  rw [coeff_X, if_neg]
  intro h
  rw [Finsupp.single_eq_single_iff] at h
  omega

theorem J_le_ker (n : ℕ) : J k n ≤ RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k) := by
  rintro g ⟨N, h⟩
  have := h N le_rfl 0 (Nat.zero_le _)
  rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply] at this
  exact this

theorem comap_map_J (n : ℕ) :
    Ideal.comap (Ideal.Quotient.mk (OMA.S_mo_200843.variableIdeal k))
      (Ideal.map (Ideal.Quotient.mk (OMA.S_mo_200843.variableIdeal k)) (J k n)) = J k n := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]
  exact sup_eq_left.mpr (I_le k n)

end OMA.W200

open MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k _ A I hA
  let mk := Ideal.Quotient.mk (OMA.S_mo_200843.variableIdeal k)
  let Nn : Ideal (OMA.S_mo_200843.completionQuotient k) :=
    (RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k)).map mk
  let K : ℕ → Ideal (OMA.S_mo_200843.completionQuotient k) := fun n => (OMA.W200.J k n).map mk
  have hK : ∀ n, K n ≤ Nn := fun n => Ideal.map_mono (OMA.W200.J_le_ker k n)
  let S : ℕ → Submodule (OMA.S_mo_200843.completionQuotient k) Nn :=
    fun n => Submodule.comap (Submodule.subtype Nn) (K n)
  have hS : ∀ n, S (n + 1) < S n := by
    intro n
    refine lt_of_le_of_ne (Submodule.comap_mono (Ideal.map_mono (OMA.W200.J_anti k n))) ?_
    intro heq
    have h1 := congrArg (Submodule.map (Submodule.subtype Nn)) heq
    simp only [S, Submodule.map_comap_subtype] at h1
    rw [inf_eq_right.mpr (hK _), inf_eq_right.mpr (hK _)] at h1
    have h2 := congrArg (Ideal.comap mk) h1
    simp only [K, mk, OMA.W200.comap_map_J] at h2
    apply OMA.W200.e_not_mem k n
    rw [h2]
    exact OMA.W200.e_mem k n
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) S
  exact hn (hS n)
