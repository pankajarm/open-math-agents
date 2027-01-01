import OMAStatements.S_mo_89380_c2
import Mathlib

namespace P89380
open OMA.S_mo_89380_c2 Classical

theorem sum_central {d : ℕ} (P : Equiv.Perm (Fin d) → Prop) [DecidablePred P] (hP : ∀ g h, P g → P (h * g * h⁻¹)) :
    (∑ g : Equiv.Perm (Fin d) with P g, MonoidAlgebra.single g (1:ℂ)) ∈ Subalgebra.center ℂ (A d) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, mul_add, hf, hg]
  | single h r =>
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij' (fun g => h * g * h⁻¹) (fun g => h⁻¹ * g * h) ?_ ?_ ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hP _ _ hg
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simpa using hP _ h⁻¹ hg
    · intro g _; simp [mul_assoc]
    · intro g _; simp [mul_assoc]
    · intro g _; simp [MonoidAlgebra.single_mul_single]

theorem class_central {d : ℕ} (C : ConjClasses (Equiv.Perm (Fin d))) :
    classSum C ∈ Subalgebra.center ℂ (A d) := by
  unfold classSum
  refine sum_central (fun g => ConjClasses.mk g = C) fun g h hg => ?_
  rw [← hg, ConjClasses.mk_eq_mk_iff_isConj]
  exact (isConj_iff.2 ⟨h, rfl⟩).symm

theorem transp_central (d : ℕ) : transpSum d ∈ Subalgebra.center ℂ (A d) := by
  unfold transpSum
  refine sum_central (fun g => g.IsSwap) fun g h hg => ?_
  obtain ⟨x, y, hxy, rfl⟩ := hg
  exact ⟨h x, h y, h.injective.ne hxy, by rw [Equiv.swap_apply_apply]⟩

theorem prod_sum {G : Type} [Group G] [Fintype G] {k : ℕ} (S : Fin k → Finset G) :
    (List.ofFn fun i => ∑ g ∈ S i, MonoidAlgebra.single g (1:ℂ)).prod =
      ∑ f ∈ Fintype.piFinset S, MonoidAlgebra.single (List.ofFn f).prod (1:ℂ) := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ k (MonoidAlgebra ℂ G)).map_sum_finset
    (fun _ g => MonoidAlgebra.single g (1:ℂ)) S
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : ∀ l : List G, (l.map fun g => MonoidAlgebra.single g (1:ℂ)).prod = MonoidAlgebra.single l.prod 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih, MonoidAlgebra.single_mul_single]
  rw [← this, List.map_ofFn]; rfl

theorem count {d k r : ℕ} (C : Fin k → ConjClasses (Equiv.Perm (Fin d))) :
    hurwitz d C r = eps ((List.ofFn fun i => classSum (C i)).prod * transpSum d ^ r) := by
  have h1 : transpSum d ^ r = (List.ofFn fun _ : Fin r => transpSum d).prod := by
    simp [List.ofFn_const]
  rw [h1]
  unfold classSum transpSum hurwitz eps
  rw [prod_sum (fun i => Finset.univ.filter fun g => ConjClasses.mk g = C i),
    prod_sum (fun _ : Fin r => Finset.univ.filter fun g : Equiv.Perm (Fin d) => g.IsSwap),
    Finset.sum_mul_sum, ← Finset.sum_product']
  congr 1
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext p
  simp [Fintype.mem_piFinset, and_assoc]

theorem eps_comm_coeff {d : ℕ} {x : A d} (hx : x ∈ Subalgebra.center ℂ (A d)) (g h : Equiv.Perm (Fin d)) :
    x.coeff (h * g * h⁻¹) = x.coeff g := by
  rw [Subalgebra.mem_center_iff] at hx
  have := congrArg (fun y : A d => y.coeff (h * g)) (hx (MonoidAlgebra.single h 1))
  simp [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply] at this
  exact this.symm

theorem nondeg {d : ℕ} (x : Z d) (h : ∀ y : Z d, eps ((x * y : Z d) : A d) = 0) : x = 0 := by
  apply Subtype.ext
  apply MonoidAlgebra.coeff_injective
  ext g
  have h1 := h ⟨classSum (ConjClasses.mk g⁻¹), class_central _⟩
  have hd : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  rw [eps, div_eq_zero_iff, or_iff_left hd] at h1
  rw [MulMemClass.coe_mul] at h1
  simp only [classSum, Finset.mul_sum] at h1
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply'] at h1
  have h2 : ∀ k ∈ (Finset.univ.filter fun k : Equiv.Perm (Fin d) => ConjClasses.mk k = ConjClasses.mk g⁻¹),
      ((x : A d) * MonoidAlgebra.single k 1).coeff 1 = (x : A d).coeff g := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mk_eq_mk_iff_isConj] at hk
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    rw [MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one, ← eps_comm_coeff x.2 k⁻¹ c]
    congr 1
    rw [← inv_inj, ← hc]; group
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exfalso
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h1
    exact Finset.notMem_empty g⁻¹ (h1 ▸ by simp)
  · simpa using h1

theorem reduced (d : ℕ) : IsReduced (Z d) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin d)) : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have : IsSemisimpleRing (A d) := inferInstance
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro x hx
  have hx2 : (x : A d) * x = 0 := by
    have := congrArg (Subtype.val) hx
    simpa [pow_two] using this
  have hc : ∀ b : A d, b * x = x * b := Subalgebra.mem_center_iff.1 x.2
  obtain ⟨e, he, hs⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(x : A d)})
  have h1 : e ∈ Ideal.span {(x : A d)} := hs ▸ Ideal.subset_span rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
  have h0 : e = 0 := by
    rw [← he.eq, ← ha]
    calc a * (x:A d) * (a * x) = a * (x * a) * x := by simp only [mul_assoc]
      _ = a * a * (x * x) := by rw [← hc]; simp only [mul_assoc]
      _ = 0 := by rw [hx2, mul_zero]
  have h2 : (x : A d) ∈ Ideal.span {e} := hs ▸ Ideal.subset_span rfl
  rw [h0] at h2
  apply Subtype.ext
  simpa using h2

theorem eps_add {d : ℕ} (x y : A d) : eps (x + y) = eps x + eps y := by simp [eps, add_div]
theorem eps_smul {d : ℕ} (c : ℂ) (x : A d) : eps (c • x) = c * eps x := by simp [eps, mul_div_assoc]

noncomputable def L (d : ℕ) : Z d →ₗ[ℂ] ℂ where
  toFun x := eps (x : A d)
  map_add' x y := eps_add _ _
  map_smul' c x := eps_smul _ _

theorem pot {d : ℕ} (x y z : Z d) : potential (x + y + z) - potential (x + y) - potential (y + z) -
    potential (x + z) + potential x + potential y + potential z = eps ((x * y * z : Z d) : A d) := by
  have h : (x + y + z)^3 + x^3 + y^3 + z^3 = (x+y)^3 + (y+z)^3 + (x+z)^3 + (6:ℂ) • (x*y*z) := by
    rw [show (6:ℂ) • (x*y*z) = 6 * (x*y*z) by rw [Algebra.smul_def]; congr 1]
    ring
  have h' := congrArg (L d) h
  simp only [map_add, map_smul, smul_eq_mul] at h'
  change (L d) _ / 6 - (L d) _ / 6 - (L d) _ / 6 - (L d) _ / 6 + (L d) _ / 6 + (L d) _ / 6 + (L d) _ / 6 = (L d) _
  linear_combination h' / 6

end P89380

theorem OMA.solution : type_of% @OMA.S_mo_89380_c2.main := fun d =>
  ⟨P89380.transp_central d, P89380.class_central, fun _ C _ => P89380.count C, P89380.nondeg,
    P89380.reduced d, P89380.pot⟩
