import OMAStatements.S_arxiv_2204_13202_c2
import Mathlib

namespace LevelAux
open OMA.S_arxiv_2204_13202_c2 IntermediateField Polynomial

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

lemma tr (k A B : Type) [Field k] [Field A] [Field B] [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    (h : Algebra.IsAlgebraic A B) : Algebra.trdeg k B = Algebra.trdeg k A := by
  rw [← trdeg_add_eq k A, trdeg_eq_zero_iff.2 h, add_zero]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma trdeg_adj (t : Ω) : Algebra.trdeg k (adjoin k ({t} : Set Ω)) ≤ 1 := by
  have h1 : Algebra.trdeg k (Algebra.adjoin k ({t} : Set Ω)) ≤ 1 := by
    have hr : ∀ p : k[X], aeval t p ∈ Algebra.adjoin k ({t} : Set Ω) := fun p => by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    have hs : Function.Surjective ((aeval t : k[X] →ₐ[k] Ω).codRestrict _ hr) := by
      rintro ⟨y, hy⟩
      have hy' := hy
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
      obtain ⟨p, hp⟩ := hy'
      exact ⟨p, Subtype.ext hp⟩
    have h2 := lift_trdeg_le_of_surjective _ hs
    rw [Polynomial.trdeg_of_isDomain] at h2
    simpa using h2
  rw [← trdeg_add_eq k (Algebra.adjoin k ({t} : Set Ω)),
    trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set Ω)) _), add_zero]
  exact h1

/-- everything algebraic over `k(t)` -/
noncomputable def FF (k : Type) [Field k] [Algebra k Ω] (t : Ω) : IntermediateField k Ω :=
  (algebraicClosure (adjoin k ({t} : Set Ω)) Ω).restrictScalars k

lemma trdeg_FF (t : Ω) : Algebra.trdeg k (FF k t) ≤ 1 := by
  change Algebra.trdeg k (algebraicClosure (adjoin k ({t} : Set Ω)) Ω) ≤ 1
  rw [tr k (adjoin k ({t} : Set Ω)) _ (algebraicClosure.isAlgebraic _ _)]
  exact trdeg_adj t

lemma mem_FF {t x : Ω} : x ∈ FF k t ↔ IsIntegral (adjoin k ({t} : Set Ω)) x := by
  rw [← isAlgebraic_iff_isIntegral]; exact mem_algebraicClosure_iff

lemma rel (E : IntermediateField k Ω) (x : Ω) (hx : IsIntegral E x) :
    relfinrank E (E ⊔ adjoin k {x}) = (minpoly E x).natDegree := by
  rw [relfinrank_eq_finrank_of_le le_sup_left, ← adjoin.finrank hx]
  have : extendScalars (le_sup_left : E ≤ E ⊔ adjoin k {x}) = adjoin E {x} := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [this]

/-- adjoining an element algebraic over `k(t)`, `t ∈ K` -/
lemma step (K : IntermediateField k Ω) (t x : Ω) (ht : t ∈ K) (hx : IsIntegral (adjoin k ({t} : Set Ω)) x) :
    EdLE 1 K (K ⊔ adjoin k {x}) := by
  have hle : adjoin k ({t} : Set Ω) ≤ K := by rw [adjoin_le_iff]; simpa using ht
  have hxK : IsIntegral K x := by
    obtain ⟨p, hp, h⟩ := hx
    refine ⟨p.map (inclusion hle).toRingHom, hp.map _, ?_⟩
    rw [eval₂_map]; exact h
  set K0 := K ⊓ FF k t with hK0
  have h0K : K0 ≤ K := inf_le_left
  have ht0 : adjoin k ({t} : Set Ω) ≤ K0 := by
    refine le_inf hle fun y hy => mem_FF.2 ?_
    exact isIntegral_algebraMap (x := (⟨y, hy⟩ : adjoin k ({t} : Set Ω)))
  have hx0 : IsIntegral K0 x := by
    obtain ⟨p, hp, h⟩ := hx
    refine ⟨p.map (inclusion ht0).toRingHom, hp.map _, ?_⟩
    rw [eval₂_map]; exact h
  -- the minimal polynomial over `K` has coefficients in `K0`
  have hcoef : ∀ i, algebraMap K Ω ((minpoly K x).coeff i) ∈ K0 := by
    intro i
    refine ⟨((minpoly K x).coeff i).2, mem_FF.2 ?_⟩
    obtain ⟨p, hp, h⟩ := hx
    have hdvd : (minpoly K x).map (algebraMap K Ω) ∣ p.map (algebraMap _ Ω) := by
      have : minpoly K x ∣ p.map (inclusion hle).toRingHom := by
        apply minpoly.dvd; rw [aeval_def, eval₂_map]; exact h
      have := Polynomial.map_dvd (algebraMap K Ω) this
      rwa [Polynomial.map_map] at this
    have := integralClosure.mem_lifts_of_monic_of_dvd_map Ω hp ((minpoly.monic hxK).map _) hdvd
    rw [lifts_iff_coeff_lifts] at this
    obtain ⟨y, hy⟩ := this i
    rw [coeff_map] at hy
    rw [← hy]; exact y.2
  have hlift : (minpoly K x).map (algebraMap K Ω) ∈ lifts (algebraMap K0 Ω) := by
    rw [lifts_iff_coeff_lifts]; intro i
    rw [coeff_map]; exact ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic hxK).map _)
  rw [natDegree_map] at hqd
  have hdeg : (minpoly K0 x).natDegree = (minpoly K x).natDegree := by
    apply le_antisymm
    · rw [← hqd]
      refine natDegree_le_of_dvd (minpoly.dvd _ _ ?_) hqm.ne_zero
      rw [aeval_def, ← eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]
    · have hd : minpoly K x ∣ (minpoly K0 x).map (inclusion h0K).toRingHom := by
        apply minpoly.dvd; rw [aeval_def, eval₂_map]; exact minpoly.aeval K0 x
      have := natDegree_le_of_dvd hd ((minpoly.monic hx0).map _).ne_zero
      rwa [natDegree_map] at this
  refine ⟨le_sup_left, ?_, K0, K0 ⊔ adjoin k {x}, h0K, le_sup_left, ?_, ?_, ?_⟩
  · rw [rel K x hxK]; exact (minpoly.natDegree_pos hxK).ne'
  · exact_mod_cast (trdeg_le_of_injective (inclusion (inf_le_right : K0 ≤ FF k t))
      (inclusion_injective _)).trans (trdeg_FF t)
  · rw [← sup_assoc, sup_eq_left.2 h0K]
  · rw [rel K x hxK, rel K0 x hx0, hdeg]

lemma int_of_pow {t x : Ω} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ adjoin k ({t} : Set Ω)) :
    IsIntegral (adjoin k ({t} : Set Ω)) x :=
  IsIntegral.of_pow hn (isIntegral_algebraMap (x := (⟨_, h⟩ : adjoin k ({t} : Set Ω))))

/-- one trinomial step -/
lemma trinomial [IsAlgClosed Ω] {K L : IntermediateField k Ω} (h : TrinomialStep K L) : LevelLE 1 K L := by
  obtain ⟨n, m, a, b, x, hm, hmn, ha, hb, hx, rfl⟩ := h
  have self : ∀ t : Ω, t ∈ adjoin k ({t} : Set Ω) := fun t => mem_adjoin_simple_self k t
  have single : ∀ (t : Ω) (r : ℕ), 0 < r → t ∈ K → x ^ r ∈ adjoin k ({t} : Set Ω) → LevelLE 1 K (K ⊔ adjoin k {x}) :=
    fun t r hr ht h => ⟨_, .single (step K t x ht (int_of_pow hr h)), le_rfl⟩
  by_cases h0 : x = 0
  · exact single 0 1 one_pos (zero_mem _) (by rw [h0]; simp)
  by_cases ha0 : a = 0
  · refine single b n (by omega) hb ?_
    have : x ^ n = -b := by rw [ha0] at hx; linear_combination hx
    rw [this]; exact neg_mem (self b)
  by_cases hb0 : b = 0
  · refine single a (n - m) (by omega) ha ?_
    have : x ^ (n - m) = -a := by
      have h1 : x ^ m ≠ 0 := pow_ne_zero _ h0
      have h2 : x ^ n = x ^ (n - m) * x ^ m := by rw [← pow_add]; congr 1; omega
      apply mul_right_cancel₀ h1
      rw [hb0, h2] at hx; linear_combination hx
    rw [this]; exact neg_mem (self a)
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < n - m by omega)
  have l0 : l ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hl; exact ha0 hl.symm
  set K1 := K ⊔ adjoin k {l} with hK1
  have s1 : EdLE 1 K K1 := step K a l ha (int_of_pow (show 0 < n - m by omega) (by rw [hl]; exact self a))
  have l1 : l ∈ K1 := (le_sup_right : adjoin k {l} ≤ K1) (self l)
  set t := b / l ^ n with ht
  have t1 : t ∈ K1 := div_mem ((le_sup_left : K ≤ K1) hb) (pow_mem l1 n)
  have hz : IsIntegral (adjoin k ({t} : Set Ω)) (x / l) := by
    refine ⟨X ^ n + (X ^ m + C ⟨t, self t⟩), monic_X_pow_add ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_X_pow]; exact_mod_cast hmn
      · refine degree_C_le.trans_lt ?_
        exact_mod_cast (show 0 < n by omega)
    · simp only [eval₂_add, eval₂_X_pow, eval₂_C]
      change (x / l) ^ n + ((x / l) ^ m + t) = 0
      have e : l ^ n = a * l ^ m := by rw [← hl, ← pow_add]; congr 1; omega
      have e1 : (x / l) ^ m = a * x ^ m / l ^ n := by
        rw [e, div_pow]; field_simp
      rw [e1, div_pow, ht, ← add_div, ← add_div, ← add_assoc, hx, zero_div]
  have s2 := step K1 t (x / l) t1 hz
  refine ⟨_, (Relation.ReflTransGen.single s1).tail s2, sup_le (le_sup_left.trans le_sup_left) ?_⟩
  rw [adjoin_simple_le_iff]
  have m1 : x / l ∈ K1 ⊔ adjoin k {x / l} := (le_sup_right : adjoin k {x / l} ≤ _) (self _)
  have m2 : l ∈ K1 ⊔ adjoin k {x / l} := (le_sup_left : K1 ≤ _) l1
  have := mul_mem m1 m2
  rwa [div_mul_cancel₀ _ l0] at this

lemma tower [IsAlgClosed Ω] {K M : IntermediateField k Ω} (h : Relation.ReflTransGen TrinomialStep K M) :
    ∀ N : IntermediateField k Ω, K ≤ N → LevelLE 1 N M := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun N hN => ⟨N, .refl, hN⟩
  | head h _ ih =>
    intro N hN
    obtain ⟨n, m, a, b, x, hm, hmn, ha, hb, hx, rfl⟩ := h
    obtain ⟨P, hP, hle⟩ := trinomial (K := N) ⟨n, m, a, b, x, hm, hmn, hN ha, hN hb, hx, rfl⟩
    obtain ⟨R, hR, hle'⟩ := ih P ((sup_le_sup_right hN _).trans hle)
    exact ⟨R, hP.trans hR, hle'⟩

end LevelAux

open LevelAux OMA.S_arxiv_2204_13202_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202_c2.main := by
  intro k Ω _ _ _ _ K L M h _ hLM
  obtain ⟨P, hP, hle⟩ := tower h K le_rfl
  exact ⟨P, hP, hLM.trans hle⟩
