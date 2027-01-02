import OMAStatements.S_mo_328053_c2
import Mathlib

namespace P328053
open OMA.S_mo_328053_c2
open scoped TensorProduct

theorem mul_def' {c : Fin 5 → ℤ} {K : Type} [Field K] (x y : Coh c K) :
    x * y = ((x.1 * y.1, fun i => x.1 * y.2.1 i + y.1 * x.2.1 i,
      x.1 * y.2.2 + y.1 * x.2.2 + ∑ i, (c i : K) * x.2.1 i * y.2.1 i) : K × (Fin 5 → K) × K) := rfl

theorem cext {c : Fin 5 → ℤ} {K : Type} [Field K] {x y : Coh c K} (h1 : x.1 = y.1) (h2 : ∀ i, x.2.1 i = y.2.1 i)
    (h3 : x.2.2 = y.2.2) : x = y := Prod.ext h1 (Prod.ext (funext h2) h3)

/-- The element with given coordinates. -/
def pt (c : Fin 5 → ℤ) {K : Type} [Field K] (a : K) (v : Fin 5 → K) (s : K) : Coh c K := (a, v, s)

theorem memc {c : Fin 5 → ℤ} {K : Type} [Field K] {S : Submodule K (Coh c K)} {x y : Coh c K} (h : x ∈ S) (e : y = x) : y ∈ S := e ▸ h

/-- `-1` is a sum of four squares in `ℚ_l`. -/
theorem four (l : ℕ) [hl : Fact l.Prime] : ∃ a b c d : ℚ_[l], a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := by
  have hens : ∀ (m a : ℤ), ‖((a ^ 2 - m : ℤ) : ℤ_[l])‖ < ‖((2 * a : ℤ) : ℤ_[l])‖ ^ 2 → ∃ z : ℚ_[l], z ^ 2 = m := by
    intro m a h
    have h1 : ‖(Polynomial.X ^ 2 - Polynomial.C m : Polynomial ℤ).aeval (a : ℤ_[l])‖ <
        ‖(Polynomial.X ^ 2 - Polynomial.C m : Polynomial ℤ).derivative.aeval (a : ℤ_[l])‖ ^ 2 := by
      have e1 : (Polynomial.X ^ 2 - Polynomial.C m : Polynomial ℤ).aeval (a : ℤ_[l]) = ((a ^ 2 - m : ℤ) : ℤ_[l]) := by simp
      have e2 : (Polynomial.X ^ 2 - Polynomial.C m : Polynomial ℤ).derivative.aeval (a : ℤ_[l]) = ((2 * a : ℤ) : ℤ_[l]) := by
        simp
        exact Or.inl (map_ofNat _ 2)
      rw [e1, e2]; exact h
    obtain ⟨z, hz, -⟩ := hensels_lemma h1
    refine ⟨(z : ℚ_[l]), ?_⟩
    have h2 : z ^ 2 - (m : ℤ_[l]) = 0 := by simpa using hz
    have h3 := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) (sub_eq_zero.1 h2)
    push_cast at h3
    exact h3
  by_cases h2 : l = 2
  · subst h2
    obtain ⟨r, hr⟩ := hens (-7) 1 (by
      have e1 : ((1 ^ 2 - -7 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
      have e2 : ((2 * 1 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
      rw [e1, e2, norm_pow, PadicInt.norm_p]; norm_num)
    have hr0 : r ≠ 0 := by
      rintro rfl
      have : ((-7 : ℤ) : ℚ_[2]) ≠ 0 := by exact_mod_cast (by norm_num : (-7 : ℤ) ≠ 0)
      exact this (by rw [← hr]; simp)
    refine ⟨2 / r, 1 / r, 1 / r, 1 / r, ?_⟩
    field_simp
    rw [hr]; push_cast; ring
  · obtain ⟨a, b, -, -, hab⟩ := Nat.sq_add_sq_zmodEq l (-1)
    have hd : (l : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 := by
      have := hab.symm.dvd
      simpa using this
    have hlp : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl.out
    have key : ∀ u v : ℤ, (l : ℤ) ∣ u ^ 2 + v ^ 2 + 1 → ¬ (l : ℤ) ∣ u → ∃ a b c d : ℚ_[l], a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := by
      intro u v h hu
      obtain ⟨z, hz⟩ := hens (-1 - v ^ 2) u (by
        have e1 : ‖((u ^ 2 - (-1 - v ^ 2) : ℤ) : ℤ_[l])‖ < 1 := by
          rw [PadicInt.norm_int_lt_one_iff_dvd]
          have : u ^ 2 - (-1 - v ^ 2) = u ^ 2 + v ^ 2 + 1 := by ring
          rwa [this]
        have e2 : ‖((2 * u : ℤ) : ℤ_[l])‖ = 1 := by
          refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h3 => ?_)
          rw [PadicInt.norm_int_lt_one_iff_dvd] at h3
          rcases hlp.dvd_or_dvd h3 with h4 | h4
          · have : l ∣ 2 := by exact_mod_cast h4
            exact h2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).1 this)
          · exact hu h4
        rw [e2]; simpa using e1)
      refine ⟨z, v, 0, 0, ?_⟩
      rw [hz]; push_cast; ring
    by_cases ha : (l : ℤ) ∣ (a : ℤ)
    · refine key b a (by rw [add_comm ((b : ℤ) ^ 2)]; exact hd) fun hb => ?_
      have h1 : (l : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero)
      exact hlp.not_isUnit (isUnit_of_dvd_one ((dvd_add_right h1).1 hd))
    · exact key a b hd ha

/-- The coordinates of degree 2 transformed by a quaternion of norm `-1`. -/
def rot {K : Type} [Field K] (a b c d : K) (v : Fin 5 → K) : Fin 5 → K :=
  ![v 0, a * v 1 - b * v 2 - c * v 3 - d * v 4, b * v 1 + a * v 2 - d * v 3 + c * v 4,
    c * v 1 + d * v 2 + a * v 3 - b * v 4, d * v 1 - c * v 2 + b * v 3 + a * v 4]

theorem rot_rot {K : Type} [Field K] {a b c d : K} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (v : Fin 5 → K) :
    rot (-a) b c d (rot a b c d v) = v := by
  funext i
  fin_cases i <;> simp [rot]
  · linear_combination (-v 1) * h
  · linear_combination (-v 2) * h
  · linear_combination (-v 3) * h
  · linear_combination (-v 4) * h

theorem rot_rot' {K : Type} [Field K] {a b c d : K} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (v : Fin 5 → K) :
    rot a b c d (rot (-a) b c d v) = v := by
  have := rot_rot (a := -a) (b := b) (c := c) (d := d) (by rw [← h]; ring) v
  rwa [neg_neg] at this

/-- The isomorphism over a field in which `-1` is a sum of four squares. -/
def sig {K : Type} [Field K] {a b c d : K} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    Coh ![1, 1, 1, 1, 1] K ≃ₐ[K] Coh ![1, -1, -1, -1, -1] K :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun x => (x.1, rot a b c d x.2.1, x.2.2)
      invFun := fun x => (x.1, rot (-a) b c d x.2.1, x.2.2)
      left_inv := fun x => Prod.ext rfl (Prod.ext (rot_rot h x.2.1) rfl)
      right_inv := fun x => Prod.ext rfl (Prod.ext (rot_rot' h x.2.1) rfl)
      map_add' := fun x y => Prod.ext rfl (Prod.ext (by
        funext i
        change rot a b c d (fun j => x.2.1 j + y.2.1 j) i = rot a b c d x.2.1 i + rot a b c d y.2.1 i
        fin_cases i <;> simp [rot] <;> ring) rfl)
      map_smul' := fun r x => Prod.ext rfl (Prod.ext (by
        funext i
        change rot a b c d (fun j => r * x.2.1 j) i = r * rot a b c d x.2.1 i
        fin_cases i <;> simp [rot] <;> ring) rfl) }
    (Prod.ext rfl (Prod.ext (by
        funext i
        change rot a b c d (fun _ => 0) i = 0
        fin_cases i <;> simp [rot]) rfl))
    (fun x y => Prod.ext rfl (Prod.ext (by
        funext i
        change rot a b c d (fun j => x.1 * y.2.1 j + y.1 * x.2.1 j) i = x.1 * rot a b c d y.2.1 i + y.1 * rot a b c d x.2.1 i
        fin_cases i <;> simp [rot] <;> ring)
      (by
        change x.1 * y.2.2 + y.1 * x.2.2 + ∑ i, ((![1, 1, 1, 1, 1] : Fin 5 → ℤ) i : K) * x.2.1 i * y.2.1 i =
          x.1 * y.2.2 + y.1 * x.2.2 + ∑ i, ((![1, -1, -1, -1, -1] : Fin 5 → ℤ) i : K) * rot a b c d x.2.1 i * rot a b c d y.2.1 i
        simp only [Fin.sum_univ_five, rot]
        simp
        linear_combination (x.2.1 1 * y.2.1 1 + x.2.1 2 * y.2.1 2 + x.2.1 3 * y.2.1 3 + x.2.1 4 * y.2.1 4) * h)))

theorem sig_deg {K : Type} [Field K] {a b c d : K} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) (n : ℕ) :
    (deg _ K n).map (sig h).toLinearMap = deg _ K n := by
  have r0 : ∀ a b c d : K, rot a b c d 0 = 0 := by
    intro a b c d
    funext i
    fin_cases i <;> simp [rot]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hx.1, fun hn => ?_, hx.2.2⟩
    change rot a b c d x.2.1 = 0
    rw [hx.2.1 hn, r0]
  · intro y hy
    refine ⟨(sig h).symm y, ⟨hy.1, fun hn => ?_, hy.2.2⟩, (sig h).apply_symm_apply y⟩
    change rot (-a) b c d y.2.1 = 0
    rw [hy.2.1 hn, r0]

variable (c : Fin 5 → ℤ) (K : Type) [Field K] [CharZero K] [Algebra ℚ K]

/-- Extension of scalars on coordinates. -/
def inc : Coh c ℚ →ₐ[ℚ] Coh c K :=
  AlgHom.ofLinearMap
    { toFun := fun x => (algebraMap ℚ K x.1, fun i => algebraMap ℚ K (x.2.1 i), algebraMap ℚ K x.2.2)
      map_add' := fun x y => Prod.ext (map_add _ _ _) (Prod.ext (funext fun _ => map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r x => Prod.ext ((map_mul _ _ _).trans (Algebra.smul_def _ _).symm)
        (Prod.ext (funext fun _ => (map_mul _ _ _).trans (Algebra.smul_def _ _).symm)
          ((map_mul _ _ _).trans (Algebra.smul_def _ _).symm)) }
    (Prod.ext (map_one _) (Prod.ext (funext fun _ => map_zero _) (map_zero _)))
    (fun x y => Prod.ext (map_mul _ _ _) (Prod.ext (funext fun i => by
        change algebraMap ℚ K (x.1 * y.2.1 i + y.1 * x.2.1 i) = _
        rw [map_add, map_mul, map_mul]; rfl)
      (by
        change algebraMap ℚ K (x.1 * y.2.2 + y.1 * x.2.2 + ∑ i, (c i : ℚ) * x.2.1 i * y.2.1 i) =
          algebraMap ℚ K x.1 * algebraMap ℚ K y.2.2 + algebraMap ℚ K y.1 * algebraMap ℚ K x.2.2 +
            ∑ i, (c i : K) * algebraMap ℚ K (x.2.1 i) * algebraMap ℚ K (y.2.1 i)
        simp only [map_add, map_mul, map_sum, map_intCast])))

/-- The comparison map. -/
noncomputable def cmp : K ⊗[ℚ] Coh c ℚ →ₐ[K] Coh c K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Coh c K)) (inc c K) (fun _ _ => Commute.all _ _)

theorem cmp_tmul (r : K) (x : Coh c ℚ) : cmp c K (r ⊗ₜ x) = r • inc c K x := by
  rw [cmp, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

theorem cmp_deg (n : ℕ) : ((deg c ℚ n).baseChange K).map (cmp c K).toLinearMap = deg c K n := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change cmp c K (1 ⊗ₜ x) ∈ deg c K n
    rw [cmp_tmul, one_smul]
    refine ⟨fun h => ?_, fun h => funext fun i => ?_, fun h => ?_⟩
    · change algebraMap ℚ K x.1 = 0
      rw [hx.1 h, map_zero]
    · change algebraMap ℚ K (x.2.1 i) = 0
      rw [hx.2.1 h]; exact map_zero _
    · change algebraMap ℚ K x.2.2 = 0
      rw [hx.2.2 h, map_zero]
  · intro y hy
    have gen : ∀ (r : K) (x : Coh c ℚ), x ∈ deg c ℚ n → r • inc c K x ∈ ((deg c ℚ n).baseChange K).map (cmp c K).toLinearMap :=
      fun r x hx => ⟨r ⊗ₜ x, Submodule.tmul_mem_baseChange_of_mem _ hx, cmp_tmul c K r x⟩
    have g0 : pt c (y.1) (0) (0) ∈ ((deg c ℚ n).baseChange K).map (cmp c K).toLinearMap := by
      by_cases h : n = 0
      · have := gen y.1 (pt c (1) (0) (0)) ⟨fun h' => (h' h).elim, fun _ => rfl, fun _ => rfl⟩
        refine memc this ?_
        refine cext ?_ (fun i => ?_) ?_
        · change y.1 = y.1 * algebraMap ℚ K 1; simp
        · change (0 : K) = y.1 * algebraMap ℚ K 0; simp
        · change (0 : K) = y.1 * algebraMap ℚ K 0; simp
      · rw [hy.1 h]; refine memc ?_ (rfl : pt c 0 0 0 = (0 : Coh c K)); exact Submodule.zero_mem _
    have g4 : pt c (0) (0) (y.2.2) ∈ ((deg c ℚ n).baseChange K).map (cmp c K).toLinearMap := by
      by_cases h : n = 4
      · have := gen y.2.2 (pt c (0) (0) (1)) ⟨fun _ => rfl, fun _ => rfl, fun h' => (h' h).elim⟩
        refine memc this ?_
        refine cext ?_ (fun i => ?_) ?_
        · change (0 : K) = y.2.2 * algebraMap ℚ K 0; simp
        · change (0 : K) = y.2.2 * algebraMap ℚ K 0; simp
        · change y.2.2 = y.2.2 * algebraMap ℚ K 1; simp
      · rw [hy.2.2 h]; refine memc ?_ (rfl : pt c 0 0 0 = (0 : Coh c K)); exact Submodule.zero_mem _
    have g2 : ∀ j, pt c (0) (Pi.single j (y.2.1 j)) (0) ∈
        ((deg c ℚ n).baseChange K).map (cmp c K).toLinearMap := by
      intro j
      by_cases h : n = 2
      · have := gen (y.2.1 j) (pt c (0) (Pi.single j 1) (0)) ⟨fun _ => rfl, fun h' => (h' h).elim, fun _ => rfl⟩
        refine memc this ?_
        refine cext ?_ (fun i => ?_) ?_
        · change (0 : K) = y.2.1 j * algebraMap ℚ K 0; simp
        · change (Pi.single j (y.2.1 j) : Fin 5 → K) i = y.2.1 j * algebraMap ℚ K ((Pi.single j 1 : Fin 5 → ℚ) i)
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        · change (0 : K) = y.2.1 j * algebraMap ℚ K 0; simp
      · rw [hy.2.1 h]
        have : (Pi.single j ((0 : Fin 5 → K) j) : Fin 5 → K) = 0 := by simp
        rw [this]; refine memc ?_ (rfl : pt c 0 0 0 = (0 : Coh c K)); exact Submodule.zero_mem _
    have s := Submodule.add_mem _ (Submodule.add_mem _ g0 g4) (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => g2 j)
    rw [Fin.sum_univ_five] at s
    refine memc s ?_
    refine cext ?_ (fun i => ?_) ?_
    · change y.1 = y.1 + 0 + (0 + 0 + 0 + 0 + 0); simp
    · change y.2.1 i = 0 + 0 + ((Pi.single 0 (y.2.1 0) : Fin 5 → K) i + (Pi.single 1 (y.2.1 1) : Fin 5 → K) i +
        (Pi.single 2 (y.2.1 2) : Fin 5 → K) i + (Pi.single 3 (y.2.1 3) : Fin 5 → K) i + (Pi.single 4 (y.2.1 4) : Fin 5 → K) i)
      fin_cases i <;> simp [Pi.single_apply]
    · change y.2.2 = 0 + y.2.2 + (0 + 0 + 0 + 0 + 0); simp

theorem cmp_bij : Function.Bijective (cmp c K) := by
  have hs : Function.Surjective (cmp c K).toLinearMap := by
    intro y
    have h : ∀ n, deg c K n ≤ LinearMap.range (cmp c K).toLinearMap := fun n => by
      rw [← cmp_deg]; exact LinearMap.map_le_range
    have h0 : pt c (y.1) (0) (0) ∈ LinearMap.range (cmp c K).toLinearMap :=
      h 0 ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl⟩
    have h2 : pt c (0) (y.2.1) (0) ∈ LinearMap.range (cmp c K).toLinearMap :=
      h 2 ⟨fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl⟩
    have h4 : pt c (0) (0) (y.2.2) ∈ LinearMap.range (cmp c K).toLinearMap :=
      h 4 ⟨fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim⟩
    have s := Submodule.add_mem _ (Submodule.add_mem _ h0 h2) h4
    refine memc s ?_
    refine cext ?_ (fun i => ?_) ?_
    · change y.1 = y.1 + 0 + 0; simp
    · change y.2.1 i = 0 + y.2.1 i + 0; simp
    · change y.2.2 = 0 + 0 + y.2.2; simp
  have f1 : FiniteDimensional ℚ (Coh c ℚ) := inferInstanceAs (FiniteDimensional ℚ (ℚ × (Fin 5 → ℚ) × ℚ))
  have f2 : FiniteDimensional K (Coh c K) := inferInstanceAs (FiniteDimensional K (K × (Fin 5 → K) × K))
  have hd : Module.finrank K (K ⊗[ℚ] Coh c ℚ) = Module.finrank K (Coh c K) := by
    rw [Module.finrank_baseChange]
    change Module.finrank ℚ (ℚ × (Fin 5 → ℚ) × ℚ) = Module.finrank K (K × (Fin 5 → K) × K)
    simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩

end P328053

open OMA.S_mo_328053_c2 P328053 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_328053_c2.main := by
  refine ⟨?_, ?_⟩
  · intro l _
    obtain ⟨a, b, c, d, h⟩ := four l
    let eA := AlgEquiv.ofBijective (cmp ![1, 1, 1, 1, 1] ℚ_[l]) (cmp_bij _ _)
    let eB := AlgEquiv.ofBijective (cmp ![1, -1, -1, -1, -1] ℚ_[l]) (cmp_bij _ _)
    refine ⟨(eA.trans (sig h)).trans eB.symm, fun n => ?_⟩
    have h1 : ((deg ![1, 1, 1, 1, 1] ℚ n).baseChange ℚ_[l]).map eA.toLinearMap = deg _ ℚ_[l] n := cmp_deg _ _ n
    have h2 : ((deg ![1, -1, -1, -1, -1] ℚ n).baseChange ℚ_[l]).map eB.toLinearMap = deg _ ℚ_[l] n := cmp_deg _ _ n
    have h3 : ((eA.trans (sig h)).trans eB.symm).toLinearMap = eB.symm.toLinearMap ∘ₗ (sig h).toLinearMap ∘ₗ eA.toLinearMap := rfl
    rw [h3, Submodule.map_comp, Submodule.map_comp, h1, sig_deg, ← h2, ← Submodule.map_comp]
    have h4 : eB.symm.toLinearMap ∘ₗ eB.toLinearMap = LinearMap.id := LinearMap.ext fun x => eB.symm_apply_apply x
    rw [h4, Submodule.map_id]
  · rintro ⟨f⟩
    let u : B := ((0, ![1, 1, 0, 0, 0], 0) : ℚ × (Fin 5 → ℚ) × ℚ)
    let w : B := ((0, ![1, 0, 0, 0, 0], 0) : ℚ × (Fin 5 → ℚ) × ℚ)
    have huu : u * u = 0 := by
      rw [mul_def']
      refine cext ?_ (fun i => ?_) ?_
      · simp [u]; rfl
      · simp [u]; rfl
      · change (0 : ℚ) * 0 + 0 * 0 + ∑ i, ((![1, -1, -1, -1, -1] : Fin 5 → ℤ) i : ℚ) * ![1, 1, 0, 0, 0] i * ![1, 1, 0, 0, 0] i = 0
        simp [Fin.sum_univ_five]
    have huw : u * w ≠ 0 := by
      intro h0
      have h1 : (0 : ℚ) * 0 + 0 * 0 + ∑ i, ((![1, -1, -1, -1, -1] : Fin 5 → ℤ) i : ℚ) * ![1, 1, 0, 0, 0] i * ![1, 0, 0, 0, 0] i = 0 :=
        congrArg (fun t : ℚ × (Fin 5 → ℚ) × ℚ => t.2.2) h0
      simp [Fin.sum_univ_five] at h1
    have hw3 : w * w * w = 0 := by
      rw [mul_def', mul_def']
      refine cext ?_ (fun i => ?_) ?_
      · simp [w]; rfl
      · simp [w]; rfl
      · simp [w]; rfl
    have k1 : f.symm u * f.symm u = 0 := by rw [← map_mul, huu, map_zero]
    have k2 : f.symm w * f.symm w * f.symm w = 0 := by rw [← map_mul, ← map_mul, hw3, map_zero]
    have k3 : f.symm u * f.symm w ≠ 0 := by
      rw [← map_mul]; exact fun h => huw ((map_eq_zero_iff f.symm f.symm.injective).1 h)
    generalize f.symm u = x at *
    generalize f.symm w = y at *
    have hx1 : x.1 = 0 := by
      have : x.1 * x.1 = 0 := congrArg (fun t : ℚ × (Fin 5 → ℚ) × ℚ => t.1) k1
      exact mul_self_eq_zero.1 this
    have hy1 : y.1 = 0 := by
      have : y.1 * y.1 * y.1 = 0 := congrArg (fun t : ℚ × (Fin 5 → ℚ) × ℚ => t.1) k2
      rcases mul_eq_zero.1 this with h | h
      · exact mul_self_eq_zero.1 h
      · exact h
    have hx2 : x.2.1 = 0 := by
      have h : x.1 * x.2.2 + x.1 * x.2.2 + ∑ i, ((![1, 1, 1, 1, 1] : Fin 5 → ℤ) i : ℚ) * x.2.1 i * x.2.1 i = 0 :=
        congrArg (fun t : ℚ × (Fin 5 → ℚ) × ℚ => t.2.2) k1
      rw [hx1] at h
      have h' : ∑ i, x.2.1 i * x.2.1 i = 0 := by
        rw [← h, zero_mul, zero_add, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i <;> simp
      funext i
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x.2.1 i)).1 h' i (Finset.mem_univ i))
    apply k3
    rw [mul_def', hx1, hy1, hx2]
    refine cext ?_ (fun i => ?_) ?_
    · simp; rfl
    · simp; rfl
    · simp; rfl
