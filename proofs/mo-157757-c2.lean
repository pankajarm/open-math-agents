import OMAStatements.S_mo_157757_c2
import Mathlib

namespace P157757
open OMA.S_mo_157757_c2 MvPolynomial

/-- exponent vector -/
noncomputable def ex (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
theorem ex0 (i j : ℕ) : ex i j 0 = i := by simp [ex]
theorem ex1 (i j : ℕ) : ex i j 1 = j := by simp [ex]
theorem ext2 {a b : Fin 2 →₀ ℕ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem mem_v {n : ℕ} (f : R n) : f ∈ vertex n ↔ coeff 0 f.1 = 0 := by
  rw [vertex, RingHom.mem_ker]; rfl

noncomputable def mon {n : ℕ} (d : Fin 2 →₀ ℕ) (c : ℂ) (h : n ∣ d 0 + d 1) : R n :=
  ⟨monomial d c, by
    classical
    intro d' hd'
    rw [coeff_monomial] at hd'
    have : d = d' := by by_contra h'; simp [h'] at hd'
    rwa [← this]⟩

theorem mon_mem {n : ℕ} (d : Fin 2 →₀ ℕ) (c : ℂ) (h : n ∣ d 0 + d 1) (h0 : d 0 + d 1 ≠ 0) :
    mon d c h ∈ vertex n := by
  classical
  rw [mem_v]
  change coeff 0 (monomial d c) = 0
  rw [coeff_monomial, if_neg]
  rintro rfl; simp at h0

noncomputable def L (n : ℕ) : vertex n →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun f i := coeff (ex i (n - i)) f.1.1
  map_add' f g := by ext i; exact coeff_add _ _ _
  map_smul' c f := by ext i; exact coeff_smul _ _ _

theorem L_sq (n : ℕ) (f : R n) (hf : f ∈ vertex n ^ 2) (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = n) :
    coeff d f.1 = 0 := by
  classical
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · change coeff d (a.1 * b.1) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_contra hne
    have h1 := a.2 x.1 (left_ne_zero_of_mul hne)
    have h2 := b.2 x.2 (right_ne_zero_of_mul hne)
    have z : ∀ y : Fin 2 →₀ ℕ, y 0 + y 1 = 0 → y = 0 := fun y hy => ext2 (by simp; omega) (by simp; omega)
    have n1 : x.1 0 + x.1 1 ≠ 0 := by
      intro h
      apply left_ne_zero_of_mul hne
      rw [z _ h]; exact (mem_v a).1 ha
    have n2 : x.2 0 + x.2 1 ≠ 0 := by
      intro h
      apply right_ne_zero_of_mul hne
      rw [z _ h]; exact (mem_v b).1 hb
    have l1 := Nat.le_of_dvd (Nat.pos_of_ne_zero n1) h1
    have l2 := Nat.le_of_dvd (Nat.pos_of_ne_zero n2) h2
    have e0 := DFunLike.congr_fun hx 0
    have e1 := DFunLike.congr_fun hx 1
    simp only [Finsupp.add_apply] at e0 e1
    omega
  · change coeff d (a.1 + b.1) = 0
    rw [coeff_add, ha, hb, add_zero]

theorem sq_of (n : ℕ) (hn : 1 ≤ n) (f : R n) (hf : f ∈ vertex n)
    (h : ∀ i : Fin (n + 1), coeff (ex i (n - i)) f.1 = 0) : f ∈ vertex n ^ 2 := by
  classical
  have hs : ∀ d ∈ f.1.support, n ∣ d 0 + d 1 := fun d hd => f.2 d (mem_support_iff.1 hd)
  have e : f = ∑ d ∈ f.1.support.attach, mon d.1 (coeff d.1 f.1) (hs d.1 d.2) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change f.1 = ∑ d ∈ f.1.support.attach, monomial d.1 (coeff d.1 f.1)
    rw [Finset.sum_attach f.1.support (fun d => monomial d (coeff d f.1))]
    exact f.1.as_sum
  rw [e]
  refine Ideal.sum_mem _ fun d _ => ?_
  obtain ⟨d, hd⟩ := d
  have hne := mem_support_iff.1 hd
  have hdv := hs d hd
  have d0 : d 0 + d 1 ≠ 0 := by
    intro h0
    have : d = 0 := ext2 (by simp; omega) (by simp; omega)
    rw [this] at hne
    exact hne ((mem_v f).1 hf)
  have dn : d 0 + d 1 ≠ n := by
    intro h0
    apply hne
    have := h ⟨d 0, by omega⟩
    rwa [show ex (d 0) (n - d 0) = d from ext2 (ex0 _ _) (by rw [ex1]; omega)] at this
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero d0) hdv
  have hs1 : n ∣ (ex (min (d 0) n) (n - min (d 0) n)) 0 + (ex (min (d 0) n) (n - min (d 0) n)) 1 := by
    rw [ex0, ex1]; exact ⟨1, by omega⟩
  have hs2 : n ∣ (ex (d 0 - min (d 0) n) (d 1 - (n - min (d 0) n))) 0 + (ex (d 0 - min (d 0) n) (d 1 - (n - min (d 0) n))) 1 := by
    rw [ex0, ex1]
    have := Nat.dvd_sub hdv (dvd_refl n)
    rwa [show d 0 - min (d 0) n + (d 1 - (n - min (d 0) n)) = d 0 + d 1 - n by omega]
  have e2 : mon d (coeff d f.1) hdv = mon _ (coeff d f.1) hs1 * mon _ 1 hs2 := by
    apply Subtype.ext
    change monomial d _ = monomial _ _ * monomial _ _
    rw [monomial_mul, mul_one]
    refine congrArg (fun z => monomial z (coeff d f.1)) (ext2 ?_ ?_)
    · rw [Finsupp.add_apply, ex0, ex0]; omega
    · rw [Finsupp.add_apply, ex1, ex1]; omega
  change mon d (coeff d f.1) hdv ∈ _
  rw [e2, pow_two]
  refine Ideal.mul_mem_mul (mon_mem _ _ _ ?_) (mon_mem _ _ _ ?_)
  · rw [ex0, ex1]; omega
  · rw [ex0, ex1]; omega

noncomputable instance modv (n : ℕ) : Module (R n) (vertex n) := Submodule.module (vertex n)

theorem cot_smul (n : ℕ) (c : ℂ) (f : vertex n) : (vertex n).toCotangent (c • f) = c • (vertex n).toCotangent f := by
  have h1 := LinearMap.map_smul (vertex n).toCotangent (algebraMap ℂ (R n) c) f
  rw [algebraMap_smul] at h1
  exact h1.trans (algebraMap_smul (R n) c _)

noncomputable def bas (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) : vertex n :=
  ⟨mon (ex i (n - i)) 1 (by rw [ex0, ex1]; exact ⟨1, by omega⟩), mon_mem _ _ _ (by rw [ex0, ex1]; omega)⟩

theorem L_bas (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℂ) : L n (∑ i, v i • bas n hn i) = v := by
  classical
  rw [map_sum]
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul]
    change v j * coeff _ (monomial _ _) = _
    rw [coeff_monomial, if_pos rfl, mul_one]
  · intro i _ hij
    rw [map_smul]
    change v i * coeff _ (monomial _ _) = _
    rw [coeff_monomial, if_neg, mul_zero]
    intro h
    have := DFunLike.congr_fun h 0
    rw [ex0, ex0] at this
    exact hij (Fin.ext this)
  · simp

theorem sum_cot (n : ℕ) (hn : 1 ≤ n) (v : Fin (n + 1) → ℂ) :
    ∑ i, v i • (vertex n).toCotangent (bas n hn i) = (vertex n).toCotangent (∑ i, v i • bas n hn i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (cot_smul n _ _).symm

noncomputable def basis (n : ℕ) (hn : 1 ≤ n) : Module.Basis (Fin (n + 1)) ℂ (vertex n).Cotangent :=
  Module.Basis.mk (v := fun i => (vertex n).toCotangent (bas n hn i))
    (Fintype.linearIndependent_iff.2 fun v hv => by
      rw [sum_cot, Ideal.toCotangent_eq_zero] at hv
      intro j
      rw [← congrFun (L_bas n hn v) j]
      exact L_sq n _ hv _ (by rw [ex0, ex1]; omega))
    (by
      intro c _
      obtain ⟨f, rfl⟩ := (vertex n).toCotangent_surjective c
      have h1 : (vertex n).toCotangent f = (vertex n).toCotangent (∑ i, L n f i • bas n hn i) := by
        rw [Ideal.toCotangent_eq]
        refine sq_of n hn (f - ∑ i, L n f i • bas n hn i : vertex n).1 (Subtype.property _) fun i => ?_
        have h2 := congrFun (L_bas n hn (L n f)) i
        change coeff _ (f.1.1 - (∑ i, L n f i • bas n hn i : vertex n).1.1) = 0
        rw [coeff_sub, sub_eq_zero]
        exact h2.symm
      rw [h1, ← sum_cot]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

end P157757

theorem OMA.solution : type_of% @OMA.S_mo_157757_c2.main := fun n hn =>
  ⟨Module.Finite.of_basis (P157757.basis n hn), by rw [Module.finrank_eq_card_basis (P157757.basis n hn)]; simp⟩
