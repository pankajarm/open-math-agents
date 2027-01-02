import OMAStatements.S_mo_377107_c2
import Mathlib

open Set Polynomial

namespace OMA.P_mo_377107_c2

open OMA.S_mo_377107_c2

theorem dv_eq : divisionValues = {x : ℂ | ∃ n ∈ (univ : Set ℕ), n ≠ 0 ∧ x ^ n = 1} := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.den, mem_univ _, r.den_nz, ?_⟩
    simp only
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨r.num, ?_⟩
    have : (r.den : ℂ) * (r : ℂ) = r.num := by exact_mod_cast Rat.den_mul_eq_num r
    linear_combination (2 * Real.pi * Complex.I) * this
  · rintro ⟨n, _, hn, hx⟩
    have : NeZero n := ⟨hn⟩
    have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn
    obtain ⟨i, _, hi⟩ := (Complex.mem_rootsOfUnity n hu.unit).1
      ((mem_rootsOfUnity' n _).2 (by simpa using hx))
    refine ⟨(i : ℚ) / n, ?_⟩
    simp only
    rw [IsUnit.unit_spec] at hi
    rw [← hi]; push_cast; rfl

noncomputable abbrev F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ divisionValues

theorem F_ab : @IsAbelianGalois ℚ F _ _ (IntermediateField.algebra' F) := by
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot univ ℚ ℂ
    (fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩)
  rw [← dv_eq] at h
  exact @IsCyclotomicExtension.isAbelianGalois univ ℚ F _ _ _ h

theorem no_rat {p : ℕ} (hp : p.Prime) (b : ℚ) : b ^ p ≠ 2 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb : b ≠ 0 := by rintro rfl; simp [hp.ne_zero] at h
  have h1 := congrArg (padicValRat 2) h
  rw [padicValRat.pow] at h1
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num); exact_mod_cast this
  rw [h2] at h1
  have : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
  have := Int.natAbs_dvd_natAbs.2 this
  simp at this
  exact hp.one_lt.ne' this

theorem no_root {p : ℕ} (hp : p.Prime) (hp3 : 2 < p) {c : ℂ} (hc : c ∈ F) : c ^ p ≠ 2 := by
  intro h
  have := F_ab
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set r : ℝ := (2 : ℝ) ^ ((p : ℝ)⁻¹) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hrp : r ^ p = 2 := Real.rpow_inv_natCast_pow (by norm_num) hp.ne_zero
  have hrc : (r : ℂ) ^ p = 2 := by exact_mod_cast congrArg (Complex.ofReal) hrp
  have hc0 : c ≠ 0 := by rintro rfl; simp [hp.ne_zero] at h
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hrF : (r : ℂ) ∈ F := by
    have : (r : ℂ) / c ∈ F := by
      apply IntermediateField.subset_adjoin
      rw [dv_eq]
      exact ⟨p, mem_univ _, hp.ne_zero, by rw [div_pow, hrc, h, div_self two_ne_zero]⟩
    simpa [hc0] using mul_mem this hc
  have hirr : Irreducible (X ^ p - C (2 : ℚ)) := X_pow_sub_C_irreducible_of_prime hp (no_rat hp)
  have hmin : minpoly ℚ (r : ℂ) = X ^ p - C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hrc]) (monic_X_pow_sub_C _ hp.ne_zero)).symm
  have hle : IntermediateField.adjoin ℚ {(r : ℂ)} ≤ F :=
    IntermediateField.adjoin_le_iff.2 (by simpa using hrF)
  have : IsAbelianGalois ℚ (IntermediateField.adjoin ℚ {(r : ℂ)}) :=
    @IsAbelianGalois.of_algHom _ _ _ _ _ _ _ _ (IntermediateField.inclusion hle) F_ab
  let r' : IntermediateField.adjoin ℚ {(r : ℂ)} :=
    ⟨r, IntermediateField.mem_adjoin_simple_self ℚ (r : ℂ)⟩
  have hs := Normal.splits (inferInstance : Normal ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})) r'
  have hm : minpoly ℚ r' = X ^ p - C (2 : ℚ) := by
    rw [← hmin]; exact (minpoly.algebraMap_eq (B := IntermediateField.adjoin ℚ {(r : ℂ)}) (B' := ℂ)
      (FaithfulSMul.algebraMap_injective _ _) r').symm
  rw [hm] at hs
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hne : (X ^ p - C (2 : ℚ)).map (algebraMap ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ _).injective).2 hirr.ne_zero
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot hne (i := algebraMap (IntermediateField.adjoin ℚ {(r : ℂ)}) ℂ)
    (x := ζ * r) (by
    simp [IsRoot.def, mul_pow, hζ.pow_eq_one, hrc, sub_eq_zero]
    rfl)
  have hreal : IntermediateField.adjoin ℚ {(r : ℂ)} ≤
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact ⟨r, rfl⟩)
  obtain ⟨s, hs'⟩ := hreal y.2
  have h1 : (s : ℂ) = ζ * r := by rw [← hy]; exact hs'
  have h2 : ζ = ((s / r : ℝ) : ℂ) := by
    push_cast; field_simp; exact h1.symm
  have h3 : (s / r) ^ p = 1 := by
    have := hζ.pow_eq_one; rw [h2] at this; exact_mod_cast this
  have h4 : s / r = 1 := by
    have ho : Odd p := hp.odd_of_ne_two (by omega)
    exact ho.strictMono_pow.injective (by simpa using h3)
  rw [h4] at h2
  exact hζ.ne_one hp.one_lt (by simpa using h2)

theorem part2 (K : IntermediateField ℚ ℂ) (hK : FiniteDimensional ℚ K) :
    divisionValues ⊆ algebraicClosure K ℂ ∧
      IntermediateField.adjoin K divisionValues ≠ algebraicClosure K ℂ := by
  constructor
  · rw [dv_eq]
    rintro x ⟨n, _, hn, hx⟩
    exact mem_algebraicClosure_iff.2 ⟨X ^ n - 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1,
      by simp [hx]⟩
  intro heq
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((minpoly ℚ (α : ℂ)).natDegree + 3)
  have hαint : IsIntegral ℚ (α : ℂ) := (IsIntegral.of_finite ℚ α).map K.val
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) hp.pos
  have hcK : c ∈ IntermediateField.adjoin K divisionValues := by
    rw [heq]
    exact mem_algebraicClosure_iff.2 ⟨X ^ p - C 2, X_pow_sub_C_ne_zero hp.pos 2,
      by rw [map_sub, map_pow, aeval_X, aeval_C, hc, map_ofNat, sub_self]⟩
  have hKα : ∀ k : K, (k : ℂ) ∈ IntermediateField.adjoin F {(α : ℂ)} := by
    intro k
    have hk : k ∈ IntermediateField.adjoin ℚ {α} := by rw [hα]; trivial
    induction hk using IntermediateField.adjoin_induction with
    | mem x hx => rw [mem_singleton_iff.1 hx]; exact IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap x =>
      have : ((algebraMap ℚ K x : K) : ℂ) = algebraMap F ℂ (algebraMap ℚ F x) := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => push_cast; exact add_mem hx hy
    | mul x y _ _ hx hy => push_cast; exact mul_mem hx hy
    | inv x _ hx => push_cast; exact inv_mem hx
  have hall : ∀ x ∈ IntermediateField.adjoin K divisionValues,
      x ∈ IntermediateField.adjoin F {(α : ℂ)} := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      exact IntermediateField.algebraMap_mem _ (⟨x, IntermediateField.subset_adjoin _ _ hx⟩ : F)
    | algebraMap x => exact hKα x
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
    | inv x _ hx => exact inv_mem hx
  have hcF := hall c hcK
  have hαF : IsIntegral F (α : ℂ) := hαint.tower_top
  have : FiniteDimensional F (IntermediateField.adjoin F {(α : ℂ)}) :=
    IntermediateField.adjoin.finiteDimensional hαF
  have hirr : Irreducible (X ^ p - C (2 : F)) :=
    X_pow_sub_C_irreducible_of_prime hp fun b hb =>
      no_root hp (by omega) b.2 (by
        have h9 := congrArg (fun t : F => (t : ℂ)) hb
        push_cast at h9
        exact h9)
  have hmin : minpoly F c = X ^ p - C (2 : F) :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, map_pow, aeval_X, aeval_C, hc, map_ofNat, sub_self]) (monic_X_pow_sub_C _ hp.ne_zero)).symm
  have h1 := minpoly.natDegree_le (A := F)
    (⟨c, hcF⟩ : IntermediateField.adjoin F {(α : ℂ)})
  have h2 : minpoly F (⟨c, hcF⟩ : IntermediateField.adjoin F {(α : ℂ)}) = X ^ p - C (2 : F) := by
    rw [← hmin]; exact (minpoly.algebraMap_eq (B := IntermediateField.adjoin F {(α : ℂ)}) (B' := ℂ)
      (FaithfulSMul.algebraMap_injective _ _) _).symm
  rw [h2, natDegree_X_pow_sub_C, IntermediateField.adjoin.finrank hαF] at h1
  have h3 : (minpoly F (α : ℂ)).natDegree ≤ (minpoly ℚ (α : ℂ)).natDegree := by
    have hd := minpoly.dvd F (α : ℂ) (p := (minpoly ℚ (α : ℂ)).map (algebraMap ℚ F)) (by simp)
    have := natDegree_le_of_dvd hd ((Polynomial.map_ne_zero_iff (algebraMap ℚ F).injective).2
      (minpoly.ne_zero hαint))
    simpa using this
  omega

/-- falling product -/
noncomputable def W (m : ℕ) : ℂ[X] := ∏ k ∈ Finset.range m, (X - C (k : ℂ))

theorem W_big {n m : ℕ} (h : n < m) : (W m).eval (n : ℂ) = 0 := by
  rw [W, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

theorem W_self (n : ℕ) : (W n).eval (n : ℂ) ≠ 0 := by
  rw [W, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
  have := Finset.mem_range.1 hk
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact_mod_cast this.ne'

theorem W_rat (m n : ℕ) : ∃ q : ℚ, (W m).eval (n : ℂ) = q :=
  ⟨∏ k ∈ Finset.range m, ((n : ℚ) - k), by simp [W, eval_prod]⟩

theorem W_deg (m : ℕ) : (W m).natDegree = m := by
  rw [W, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp only [natDegree_X_sub_C]; simp

theorem W_norm (m : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖(W m).eval z‖ ≤ (R + m) ^ m := by
  rw [W, eval_prod, norm_prod]
  calc _ ≤ ∏ k ∈ Finset.range m, (R + m) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => ?_
        have h1 : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hk).le
        simp only [eval_sub, eval_X, eval_C]
        refine (norm_sub_le _ _).trans ?_
        simp only [Complex.norm_natCast]; linarith
    _ = _ := by simp

theorem part1 : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ P : ℂ[X], ∃ z, f z ≠ P.eval z) ∧
      ∀ K : IntermediateField ℚ ℂ, Algebra.IsAlgebraic ℚ K →
        IntermediateField.adjoin K (range fun n : ℕ => f n) = algebraicClosure K ℂ := by
  have : Countable (algebraicClosure ℚ ℂ) := 
    ((Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.1 hx).to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (algebraicClosure ℚ ℂ)
  let a : ℕ → ℂ := fun m => if (e m : ℂ) = 0 then 1 else e m
  have ha0 : ∀ m, a m ≠ 0 := fun m => by dsimp [a]; split_ifs <;> simp_all
  have haA : ∀ m, a m ∈ algebraicClosure ℚ ℂ := fun m => by
    dsimp [a]; split_ifs
    · exact one_mem _
    · exact (e m).2
  have hN : ∀ m : ℕ, ∃ N : ℕ, ‖a m‖ * (2 * m) ^ m * 2 ^ m ≤ N ∧ 0 < N := fun m => by
    obtain ⟨N, h⟩ := exists_nat_ge (‖a m‖ * (2 * m) ^ m * 2 ^ m)
    exact ⟨N + 1, by push_cast; linarith, N.succ_pos⟩
  choose N hN hNpos using hN
  have hN0 : ∀ m, (N m : ℂ) ≠ 0 := fun m => by exact_mod_cast (hNpos m).ne'
  let c : ℕ → ℂ := fun m => a m / N m
  have hc0 : ∀ m, c m ≠ 0 := fun m => div_ne_zero (ha0 m) (hN0 m)
  let f : ℂ → ℂ := fun z => ∑' m, c m * (W m).eval z
  have hsum : ∀ R : ℝ, 0 ≤ R → Summable fun m : ℕ => ‖c m‖ * (R + m) ^ m := by
    intro R hR
    refine summable_of_isBigO_nat (g := fun m : ℕ => ((1 : ℝ) / 2) ^ m) summable_geometric_two ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    obtain ⟨M, hM⟩ := exists_nat_ge R
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    have h1 : R + m ≤ 2 * m := by have : (M : ℝ) ≤ m := by exact_mod_cast hm
                                  linarith
    have hNp : (0 : ℝ) < N m := by exact_mod_cast hNpos m
    have h0 : 0 ≤ R + m := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have : ‖c m‖ = ‖a m‖ / N m := by simp [c]
    rw [this, one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_one hNp]
    refine le_trans ?_ (hN m)
    gcongr
  have hf : Differentiable ℂ f := by
    intro z
    have hR : 0 ≤ ‖z‖ + 1 := by positivity
    have := Complex.differentiableOn_tsum_of_summable_norm (hsum _ hR)
      (F := fun m z => c m * (W m).eval z) (U := Metric.ball 0 (‖z‖ + 1))
      (fun m => ((W m).differentiable.const_mul _).differentiableOn) Metric.isOpen_ball
      (fun m w hw => by
        rw [norm_mul]
        gcongr
        exact W_norm m (by simpa using (mem_ball_zero_iff.1 hw).le))
    exact this.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hfn : ∀ n : ℕ, f n = ∑ m ∈ Finset.range (n + 1), c m * (W m).eval (n : ℂ) := fun n =>
    tsum_eq_sum fun m hm => by
      rw [W_big (by simpa using hm), mul_zero]
  refine ⟨f, hf, ?_, ?_⟩
  · intro P
    by_contra hP
    push Not at hP
    obtain ⟨M, hM⟩ : ∃ M, M = P.natDegree + 1 := ⟨_, rfl⟩
    let Q : ℂ[X] := ∑ m ∈ Finset.range M, C (c m) * W m
    have hQd : Q.natDegree < M := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := P.natDegree) _ _ fun m hm => ?_)
        (by omega)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [W_deg]; have := Finset.mem_range.1 hm; omega
    have hQe : ∀ z, Q.eval z = ∑ m ∈ Finset.range M, c m * (W m).eval z := fun z => by
      simp [Q, eval_finsetSum]
    have hPQ : P = Q := by
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' P Q
        ((Finset.range M).image (fun n : ℕ => (n : ℂ))) ?_ ?_
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
        rw [← hP, hfn, hQe]
        refine Finset.sum_subset (Finset.range_subset_range.2 (Finset.mem_range.1 hn)) fun m _ hm => ?_
        rw [W_big (by simpa using hm), mul_zero]
      · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact max_lt (by omega) hQd
    have h1 := hfn M
    rw [hP, hPQ, hQe, Finset.sum_range_succ] at h1
    have h2 : c M * (W M).eval (M : ℂ) = 0 := by linear_combination -h1
    exact mul_ne_zero (hc0 M) (W_self M) h2
  · intro K hK
    have hac : ∀ x : ℂ, x ∈ algebraicClosure K ℂ ↔ x ∈ algebraicClosure ℚ ℂ := by
      intro x
      rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
      exact ⟨fun h => h.restrictScalars ℚ, fun h => h.tower_top K⟩
    have hcA : ∀ m, c m ∈ algebraicClosure ℚ ℂ := fun m => div_mem (haA m) (natCast_mem _ _)
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨n, rfl⟩
      refine (hac _).2 ?_
      simp only
      rw [hfn]
      refine sum_mem fun m _ => mul_mem (hcA m) ?_
      obtain ⟨q, hq⟩ := W_rat m n
      rw [hq]
      exact (algebraicClosure ℚ ℂ).algebraMap_mem q
    · set E := IntermediateField.adjoin K (range fun n : ℕ => f n)
      have hQE : ∀ q : ℚ, (q : ℂ) ∈ E := fun q => SubfieldClass.ratCast_mem E q
      have hcE : ∀ n, c n ∈ E := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          have h1 := hfn n
          rw [Finset.sum_range_succ] at h1
          have h2 : c n = (f n - ∑ m ∈ Finset.range n, c m * (W m).eval (n : ℂ)) /
              (W n).eval (n : ℂ) := by
            rw [eq_div_iff (W_self n)]; linear_combination -h1
          have hW : ∀ m, (W m).eval (n : ℂ) ∈ E := fun m => by
            obtain ⟨q, hq⟩ := W_rat m n
            rw [hq]; exact hQE q
          rw [h2]
          refine div_mem (sub_mem (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩) ?_) (hW n)
          exact sum_mem fun m hm => mul_mem (ih m (Finset.mem_range.1 hm)) (hW m)
      intro x hx
      obtain ⟨m, hm⟩ := he ⟨x, (hac x).1 hx⟩
      have hm' : (e m : ℂ) = x := by rw [hm]
      by_cases h0 : x = 0
      · rw [h0]; exact zero_mem _
      · have : a m = x := by dsimp [a]; rw [hm', if_neg h0]
        have h3 : x = c m * N m := by
          rw [← this]; dsimp [c]; field_simp [hN0 m]
        rw [h3]; exact mul_mem (hcE m) (natCast_mem _ _)

end OMA.P_mo_377107_c2

open OMA.P_mo_377107_c2
theorem OMA.solution : type_of% @OMA.S_mo_377107_c2.main :=
  ⟨part1, part2⟩
