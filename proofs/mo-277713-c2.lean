import OMAStatements.S_mo_277713_c2
import Mathlib

namespace BdryProof
open OMA.S_mo_277713_c2 Matrix

section
variable {R : Type} [CommRing R]

lemma ext2 {g h : Upper R} (h0 : g.1.1 0 0 = h.1.1 0 0) (h1 : g.1.1 0 1 = h.1.1 0 1)
    (h2 : g.1.1 1 1 = h.1.1 1 1) : g = h := by
  apply Subtype.ext; apply Subtype.ext
  ext i j
  have hg : g.1.1 1 0 = 0 := g.2
  have hh : h.1.1 1 0 = 0 := h.2
  fin_cases i <;> fin_cases j <;> simp [*]

/-- The upper triangular matrix with diagonal `u, u⁻¹` and corner `b`. -/
def tri (u : Rˣ) (b : R) : Upper R :=
  ⟨⟨!![(u : R), b; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩, rfl⟩

lemma mul_ap (g h : Upper R) (i j : Fin 2) :
    (g * h).1.1 i j = g.1.1 i 0 * h.1.1 0 j + g.1.1 i 1 * h.1.1 1 j := by
  change (g.1.1 * h.1.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma t00 (u : Rˣ) (b : R) : (tri u b).1.1 0 0 = u := rfl
lemma t01 (u : Rˣ) (b : R) : (tri u b).1.1 0 1 = b := rfl
lemma t10 (u : Rˣ) (b : R) : (tri u b).1.1 1 0 = 0 := rfl
lemma t11 (u : Rˣ) (b : R) : (tri u b).1.1 1 1 = ((u⁻¹ : Rˣ) : R) := rfl

lemma tri_mul (u v : Rˣ) (b c : R) :
    tri u b * tri v c = tri (u * v) (u * c + b * ((v⁻¹ : Rˣ) : R)) := by
  apply ext2 <;> rw [mul_ap] <;> simp only [t00, t01, t10, t11] <;> simp [mul_comm]

lemma exists_tri (g : Upper R) : ∃ u b, g = tri u b := by
  have hg : g.1.1 1 0 = 0 := g.2
  have hd : g.1.1 0 0 * g.1.1 1 1 = 1 := by
    have := g.1.2
    rw [Matrix.det_fin_two, hg] at this
    simpa using this
  refine ⟨⟨g.1.1 0 0, g.1.1 1 1, hd, by rw [mul_comm]; exact hd⟩, g.1.1 0 1, ?_⟩
  apply ext2 <;> rfl

lemma tri_one : tri (1 : Rˣ) (0 : R) = 1 := by
  apply ext2 <;> simp only [t00, t01, t11] <;> simp

lemma tri_inj {u v : Rˣ} {b c : R} (h : tri u b = tri v c) : u = v ∧ b = c := by
  constructor
  · apply Units.ext
    have := congrArg (fun g : Upper R => g.1.1 0 0) h
    simpa only [t00] using this
  · have := congrArg (fun g : Upper R => g.1.1 0 1) h
    simpa only [t01] using this

/-- The diagonal character. -/
noncomputable def diag : Upper R →* Rˣ where
  toFun g := (exists_tri g).choose
  map_one' := by
    have h := (exists_tri (1 : Upper R)).choose_spec.choose_spec
    exact (tri_inj (tri_one.trans h)).1.symm
  map_mul' g h := by
    have h1 := (exists_tri g).choose_spec.choose_spec
    have h2 := (exists_tri h).choose_spec.choose_spec
    have h3 := (exists_tri (g * h)).choose_spec.choose_spec
    have h4 := h3.symm.trans ((congrArg₂ (· * ·) h1 h2).trans (tri_mul _ _ _ _))
    exact (tri_inj h4).1

lemma diag_tri (u : Rˣ) (b : R) : diag (tri u b) = u := by
  have h := (exists_tri (tri u b)).choose_spec.choose_spec
  exact (tri_inj h).1.symm

lemma oneCusp [IsDomain R] [IsPrincipalIdealRing R] : OneCusp R := by
  intro a c hac
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a, c})).principal
  have hg' : Ideal.span {a, c} = Ideal.span {g} := hg
  have ha : a ∈ Ideal.span {g} := hg' ▸ Ideal.subset_span (by simp)
  have hc : c ∈ Ideal.span {g} := hg' ▸ Ideal.subset_span (by simp)
  have hgm : g ∈ Ideal.span {a, c} := hg' ▸ Ideal.subset_span (by simp)
  obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.1 hc
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hgm
  have hg0 : g ≠ 0 := by rintro rfl; simp at hac
  have h1 : a' * x + c' * y = 1 := by
    apply mul_right_cancel₀ hg0
    linear_combination hxy
  refine ⟨⟨!![a', -y; c', x], by rw [Matrix.det_fin_two_of]; linear_combination h1⟩, g, hg0, ?_, ?_⟩
  · simp [mul_comm]
  · simp [mul_comm]

noncomputable instance : DivisibleBy ℂ ℤ where
  div a n := a / n
  div_zero a := by simp
  div_cancel a hn := by
    have : (_ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    simp only [zsmul_eq_mul]
    field_simp

lemma extendC {A : Type} [AddCommGroup A] (a : A) (ha : ∀ n : ℤ, n • a = 0 → n = 0) :
    ∃ f : A →+ ℂ, f a = 1 := by
  have hi : Function.Injective (zmultiplesHom A a) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    exact ha n (by simpa using hn)
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℂ)
  refine ⟨f, ?_⟩
  have := DFunLike.congr_fun hf 1
  simpa using this

lemma vanish [IsDomain R] [CharZero R] [Module.Finite ℤ R] (hfin : ∀ u : Rˣ, IsOfFinOrder u)
    (u : Rˣ) (hu : u ^ 2 ≠ 1) (φ : CuspH1 R) : φ = 1 := by
  let F : R →+ ℂ :=
    { toFun := fun b => (φ (tri 1 b)).toAdd
      map_zero' := by rw [tri_one, map_one]; rfl
      map_add' := fun b c => by
        have : tri (1 : Rˣ) (b + c) = tri 1 b * tri 1 c := by
          rw [tri_mul]; congr 1 <;> simp [add_comm]
        rw [this, map_mul]; rfl }
  have hF1 : ∀ b, F ((u : R) ^ 2 * b) = F b := by
    intro b
    have h : tri u 0 * tri 1 b = tri 1 ((u : R) ^ 2 * b) * tri u 0 := by
      rw [tri_mul, tri_mul]
      congr 1
      · simp
      · simp only [inv_one, Units.val_one, mul_one, mul_zero, add_zero, zero_add, zero_mul]
        rw [mul_right_comm, pow_two, mul_assoc (u : R), Units.mul_inv, mul_one]
    have h2 := congrArg (fun g => (φ g).toAdd) h
    simp only [map_mul, toAdd_mul] at h2
    rw [add_comm] at h2
    exact (add_right_cancel h2).symm
  have hx : ((u : R) ^ 2 - 1) ≠ 0 := by
    intro h
    exact hu (Units.ext (by simpa using sub_eq_zero.1 h))
  have hF2 : ∀ b, F (((u : R) ^ 2 - 1) * b) = 0 := by
    intro b
    rw [sub_mul, one_mul, map_sub, hF1, sub_self]
  have hF : ∀ b, F b = 0 := by
    have hne := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) (S := R)
      (I := Ideal.span {(u : R) ^ 2 - 1}) hx (Ideal.subset_span rfl)
      (Algebra.IsIntegral.isIntegral _)
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hn)
    intro b
    have h1 : F (n • b) = 0 := by
      have : n • b = ((u : R) ^ 2 - 1) * (c * b) := by
        rw [zsmul_eq_mul, ← mul_assoc, mul_comm _ c, hc]; simp
      rw [this, hF2]
    rw [map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hn0
  ext1 g
  obtain ⟨m, hm, hgm⟩ := (isOfFinOrder_iff_pow_eq_one.1 (hfin (diag g)))
  obtain ⟨v, b, hvb⟩ := exists_tri (g ^ m)
  have hv : v = 1 := by rw [← diag_tri v b, ← hvb, map_pow, hgm]
  subst hv
  have h1 : (φ (g ^ m)).toAdd = 0 := by rw [hvb]; exact hF b
  rw [map_pow, toAdd_pow] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left hm.ne'
  exact Multiplicative.toAdd.injective h2

lemma nonzero_inf (u : Rˣ) (hu : ¬ IsOfFinOrder u) : ∃ φ : CuspH1 R, φ ≠ 1 := by
  obtain ⟨f, hf⟩ := extendC (A := Additive Rˣ) (Additive.ofMul u) (by
    intro n hn
    by_contra h0
    exact hu (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, h0, by
      have := congrArg Additive.toMul hn
      simpa using this⟩))
  refine ⟨(AddMonoidHom.toMultiplicativeRight f).comp diag, fun h => ?_⟩
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (tri u 0))
  have h2 : f (Additive.ofMul (diag (tri u (0 : R)))) = 0 := h1
  rw [diag_tri, hf] at h2
  exact one_ne_zero h2

lemma nonzero_sq [CharZero R] (hsq : ∀ u : Rˣ, u ^ 2 = 1) : ∃ φ : CuspH1 R, φ ≠ 1 := by
  obtain ⟨f, hf⟩ := extendC (A := R) 1 (by intro n hn; simpa using hn)
  have hs : ∀ u : Rˣ, (u : R) * u = 1 := by
    intro u
    have := congrArg Units.val (hsq u)
    simpa [pow_two] using this
  have hi : ∀ u : Rˣ, ((u⁻¹ : Rˣ) : R) = u := by
    intro u
    exact (Units.inv_eq_of_mul_eq_one_right (hs u))
  let ψ : Upper R →* Multiplicative ℂ :=
    { toFun := fun g => Multiplicative.ofAdd (f (g.1.1 0 0 * g.1.1 0 1))
      map_one' := by simp
      map_mul' := fun g h => by
        obtain ⟨u, b, rfl⟩ := exists_tri g
        obtain ⟨v, c, rfl⟩ := exists_tri h
        rw [tri_mul, ← ofAdd_add, ← map_add]
        congr 2
        simp only [t00, t01, Units.val_mul, hi]
        linear_combination (v * c : R) * hs u + (u * b : R) * hs v }
  refine ⟨ψ, fun h => ?_⟩
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (tri 1 1))
  have h2 : f (1 * 1) = 0 := h1
  rw [one_mul, hf] at h2
  exact one_ne_zero h2

end

lemma gauss_unit (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.2 u.isUnit
  rcases hu : (u : GaussianInt) with ⟨a, b⟩
  rw [hu] at h
  have h2 : a * a + b * b = 1 := by
    have h3 : Zsqrtd.norm (⟨a, b⟩ : GaussianInt) = a * a + b * b := by simp [Zsqrtd.norm]
    rw [h3] at h
    have : 0 ≤ a * a + b * b := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    omega
  have ha : a * b = 0 := by
    by_contra h0
    have h4 : a ≠ 0 := left_ne_zero_of_mul h0
    have h5 : b ≠ 0 := right_ne_zero_of_mul h0
    have := mul_self_pos.2 h4
    have := mul_self_pos.2 h5
    omega
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hu]
  rcases mul_eq_zero.1 ha with h0 | h0 <;> subst h0
  · have : b = 1 ∨ b = -1 := mul_self_eq_one_iff.1 (by omega)
    rcases this with rfl | rfl <;> rfl
  · have : a = 1 ∨ a = -1 := mul_self_eq_one_iff.1 (by omega)
    rcases this with rfl | rfl <;> rfl

instance : Module.Finite ℤ GaussianInt := by
  refine ⟨⟨{1, ⟨0, 1⟩}, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  rw [Finset.coe_pair, Submodule.mem_span_pair]
  refine ⟨a, b, ?_⟩
  ext <;> simp

def iUnit : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by rfl, by rfl⟩

lemma int_sq (u : ℤˣ) : u ^ 2 = 1 := Int.units_sq u

end BdryProof

theorem OMA.solution : type_of% @OMA.S_mo_277713_c2.main := by
  refine ⟨fun R _ _ _ _ => ⟨?_, ?_⟩, fun R _ _ _ => BdryProof.oneCusp,
    ⟨BdryProof.oneCusp, ?_⟩, BdryProof.oneCusp, BdryProof.nonzero_sq BdryProof.int_sq⟩
  · rintro ⟨φ, hφ⟩
    by_contra h
    push Not at h
    obtain ⟨h1, u, hu⟩ := h
    exact hφ (BdryProof.vanish h1 u hu φ)
  · rintro (⟨u, hu⟩ | h)
    · exact BdryProof.nonzero_inf u hu
    · exact BdryProof.nonzero_sq h
  · refine BdryProof.vanish (fun u => isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num,
      BdryProof.gauss_unit u⟩) BdryProof.iUnit ?_
    intro h
    have := congrArg (fun z : GaussianIntˣ => Zsqrtd.re (z : GaussianInt)) h
    revert this
    decide
