import OMAStatements.S_arxiv_1911_08742_c2
import Mathlib

namespace MultiQuad

open NumberField Pointwise Polynomial

/-- primes that are squares modulo each other -/
lemma primes_exist : ∀ k : ℕ, ∃ p : ℕ → ℕ, (∀ i < k, (p i).Prime ∧ p i % 8 = 1) ∧
    (∀ i < k, ∀ j < k, i ≠ j → p i ≠ p j ∧ IsSquare ((p j : ℕ) : ZMod (p i)))
  | 0 => ⟨fun _ => 0, by simp, by simp⟩
  | k + 1 => by
      obtain ⟨p, h1, h2⟩ := primes_exist k
      have hne : 8 * ∏ i ∈ Finset.range k, p i ≠ 0 := by
        refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
        exact (h1 i (Finset.mem_range.1 hi)).1.ne_zero
      obtain ⟨q, hq, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (8 * ∏ i ∈ Finset.range k, p i) hne
      have hq8 : q % 8 = 1 := by
        have : q ≡ 1 [MOD 8] := hmod.of_dvd (Dvd.intro _ rfl)
        exact this
      have hqi : ∀ i < k, q ≡ 1 [MOD p i] := fun i hi =>
        hmod.of_dvd ((Finset.dvd_prod_of_mem p (Finset.mem_range.2 hi)).mul_left 8)
      have hlt : ∀ i < k, p i ≠ q := fun i hi => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
          ((Finset.dvd_prod_of_mem p (Finset.mem_range.2 hi)).mul_left 8)
        omega
      have s1 : ∀ i < k, IsSquare ((q : ℕ) : ZMod (p i)) := fun i hi => by
        have : ((q : ℕ) : ZMod (p i)) = ((1 : ℕ) : ZMod (p i)) := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hqi i hi)
        rw [this]; exact ⟨1, by simp⟩
      have s2 : ∀ i < k, IsSquare ((p i : ℕ) : ZMod q) := fun i hi => by
        have : Fact (p i).Prime := ⟨(h1 i hi).1⟩
        have : Fact q.Prime := ⟨hq⟩
        have h8 := (h1 i hi).2
        exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p i) (q := q) (by omega) (by omega)).1 (s1 i hi)
      refine ⟨Function.update p k q, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact h1 i h
        · rw [Function.update_self]; exact ⟨hq, hq8⟩
      · intro i hi j hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
        · rw [Function.update_of_ne h.ne, Function.update_of_ne h'.ne]; exact h2 i h j h' hij
        · rw [Function.update_of_ne h.ne, Function.update_self]; exact ⟨hlt i h, s1 i h⟩
        · rw [Function.update_of_ne h'.ne, Function.update_self]; exact ⟨(hlt j h').symm, s2 j h'⟩
        · exact absurd rfl hij

section field
variable {L : Type} [Field L] [NumberField L]

lemma stab_mem {P : Ideal (𝓞 L)} {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) P) {x : 𝓞 L} (hx : x ∈ P) :
    σ • x ∈ P := by
  have := Ideal.smul_mem_pointwise_smul σ x P hx
  rwa [MulAction.mem_stabilizer_iff.1 hσ] at this

/-- The key: a square root of a nonzero square modulo an odd `ℓ` is fixed by the decomposition group. -/
lemma fixed_odd {P : Ideal (𝓞 L)} (hP : P.IsPrime) (h2 : (2 : 𝓞 L) ∉ P) {σ : L ≃ₐ[ℚ] L}
    (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) P) {x : 𝓞 L} (hs : σ • x = x ∨ σ • x = -x)
    (hx : x ∉ P) {c : ℤ} (hc : x ^ 2 - (c : 𝓞 L) ^ 2 ∈ P) : σ • x = x := by
  rcases hs with h | h
  · exact h
  exfalso
  have hsc : ∀ e : ℤ, σ • (e : 𝓞 L) = e := fun e => map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) e
  have key : ∀ e : ℤ, x - (e : 𝓞 L) ∈ P → False := by
    intro e he
    have h3 := stab_mem hσ he
    rw [smul_sub, h, hsc] at h3
    have h4 : 2 * x ∈ P := by
      have := P.sub_mem he h3
      convert this using 1; ring
    rcases hP.mem_or_mem h4 with h5 | h5
    · exact h2 h5
    · exact hx h5
  have : (x - c) * (x - ((-c : ℤ) : 𝓞 L)) ∈ P := by
    convert hc using 1; push_cast; ring
  rcases hP.mem_or_mem this with h3 | h3
  · exact key _ h3
  · exact key _ h3

/-- At primes over 2: `x^2 = 8 m + 1`. -/
lemma fixed_two {P : Ideal (𝓞 L)} (hP : P.IsPrime) (h2 : (2 : 𝓞 L) ∈ P) {σ : L ≃ₐ[ℚ] L}
    (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) P) {x : 𝓞 L} (hs : σ • x = x ∨ σ • x = -x)
    {m : ℕ} (hm : x ^ 2 = 8 * (m : 𝓞 L) + 1) : σ • x = x := by
  rcases hs with h | h
  · exact h
  exfalso
  have hmL : (x : L) ^ 2 = 8 * (m : L) + 1 := by
    have := congrArg (algebraMap (𝓞 L) L) hm
    rw [map_pow, map_add, map_mul, map_natCast, map_one, map_ofNat] at this
    exact this
  -- the integer (1 + x)/2
  have hint : IsIntegral ℤ ((1 + (x : L)) / 2) := by
    refine ⟨X ^ 2 - X - C (2 * (m : ℤ)), by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [map_mul, map_natCast, map_ofNat]
    linear_combination (1 / 4 : L) * hmL
  let y : 𝓞 L := ⟨(1 + (x : L)) / 2, hint⟩
  have hy : 2 * y = 1 + x := by
    apply RingOfIntegers.ext
    change (2 : L) * ((1 + (x : L)) / 2) = 1 + x
    ring
  have hyy : y * (y - 1) = 2 * (m : 𝓞 L) := by
    have h20 : (4 : 𝓞 L) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h20
    linear_combination (2 * y + x - 1) * hy + hm
  have hσy : σ • y = 1 - y := by
    have h20 : (2 : 𝓞 L) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h20
    have e := congrArg (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) hy
    rw [map_mul, map_add, map_one, map_ofNat] at e
    change 2 * (σ • y) = 1 + σ • x at e
    rw [h] at e
    linear_combination e + hy
  have hprod : y * (y - 1) ∈ P := by rw [hyy]; exact P.mul_mem_right _ h2
  have hone : (1 : 𝓞 L) ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  rcases hP.mem_or_mem hprod with h3 | h3
  · have h4 := stab_mem hσ h3
    rw [hσy] at h4
    exact hone (by have := P.add_mem h3 h4; convert this using 1; ring)
  · have h4 := stab_mem hσ h3
    rw [smul_sub, hσy, smul_one] at h4
    exact hone (by have := P.neg_mem (P.add_mem h3 h4); convert this using 1; ring)

end field

lemma cyclic_of_two {G : Type*} [Group G] (H : Subgroup G) (h : ∃ g ∈ H, ∀ x ∈ H, x = 1 ∨ x = g) : IsCyclic H := by
  obtain ⟨g, hg, hx⟩ := h
  refine ⟨⟨g, hg⟩, fun x => ?_⟩
  rcases hx x x.2 with h | h
  · exact ⟨0, by ext; simp [h]⟩
  · exact ⟨1, by ext; simp [h]⟩

/-- nonsquares multiply to squares -/
lemma nonsq_mul {ℓ : ℕ} [Fact ℓ.Prime] {a b : ZMod ℓ} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have h2 : ringChar (ZMod ℓ) ≠ 2 := by
    intro h; exact ha (FiniteField.isSquare_of_char_two h a)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (IsSquare.zero)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    (quadraticChar_neg_one_iff_not_isSquare).2 ha, (quadraticChar_neg_one_iff_not_isSquare).2 hb]
  norm_num

theorem decomp {L : Type} [Field L] [NumberField L] {k : ℕ} {p : ℕ → ℕ}
    (h1 : ∀ i < k, (p i).Prime ∧ p i % 8 = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → p i ≠ p j ∧ IsSquare ((p j : ℕ) : ZMod (p i)))
    (R : Fin k → 𝓞 L) (hR : ∀ i, R i ^ 2 = (p i : 𝓞 L))
    (hgen : ∀ σ : L ≃ₐ[ℚ] L, (∀ i, σ • R i = R i) → σ = 1)
    (hsgn : ∀ (σ : L ≃ₐ[ℚ] L) i, σ • R i = R i ∨ σ • R i = -R i)
    (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) : IsCyclic (MulAction.stabilizer (L ≃ₐ[ℚ] L) P) := by
  classical
  set D := MulAction.stabilizer (L ≃ₐ[ℚ] L) P with hD
  -- enough: one sign decides
  have red : ((∀ σ ∈ D, ∀ i, σ • R i = R i) ∨ ∃ i₀, ∀ σ ∈ D, σ • R i₀ = R i₀ → ∀ i, σ • R i = R i) → IsCyclic D := by
    intro h
    apply cyclic_of_two
    rcases h with h | ⟨i₀, h⟩
    · exact ⟨1, D.one_mem, fun x hx => Or.inl (hgen x (h x hx))⟩
    · by_cases he : ∃ g ∈ D, g ≠ 1
      · obtain ⟨g, hg, hg1⟩ := he
        refine ⟨g, hg, fun x hx => ?_⟩
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        right
        have neg : ∀ z ∈ D, z ≠ 1 → z • R i₀ = -R i₀ := fun z hz hz1 =>
          (hsgn z i₀).resolve_left fun e => hz1 (hgen z (h z hz e))
        have e1 : ∀ z ∈ D, z ≠ 1 → g * z = 1 := fun z hz hz1 => by
          apply hgen
          apply h _ (D.mul_mem hg hz)
          rw [mul_smul, neg z hz hz1, smul_neg, neg g hg hg1, neg_neg]
        exact mul_left_cancel ((e1 x hx hx1).trans (e1 g hg hg1).symm)
      · push Not at he
        exact ⟨1, D.one_mem, fun x hx => Or.inl (he x hx)⟩
  apply red
  by_cases h2P : (2 : 𝓞 L) ∈ P
  · left
    intro σ hσ i
    have h8 := (h1 i i.2).2
    refine fixed_two hP h2P hσ (hsgn σ i) (m := p i / 8) ?_
    rw [hR]
    have : p i = 8 * (p i / 8) + 1 := by omega
    exact_mod_cast congrArg (Nat.cast (R := 𝓞 L)) this
  -- residue characteristic
  have := hP
  have : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  obtain ⟨ℓ, hℓ⟩ := CharP.exists (𝓞 L ⧸ P)
  have hℓp : ℓ.Prime := (CharP.char_is_prime_or_zero (𝓞 L ⧸ P) ℓ).resolve_right fun h => by
    subst h
    have := CharP.charP_to_charZero (𝓞 L ⧸ P)
    exact not_finite (𝓞 L ⧸ P)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hdiv : ∀ z : ℤ, (ℓ : ℤ) ∣ z ↔ (z : 𝓞 L) ∈ P := fun z => by
    rw [← CharP.intCast_eq_zero_iff (𝓞 L ⧸ P) ℓ, ← Ideal.Quotient.eq_zero_iff_mem, map_intCast]
  -- squares modulo ℓ are fixed
  have hfix : ∀ σ ∈ D, ∀ (x : 𝓞 L) (m : ℕ), x ^ 2 = (m : 𝓞 L) → (σ • x = x ∨ σ • x = -x) → ((m : ℕ) : ZMod ℓ) ≠ 0 →
      IsSquare ((m : ℕ) : ZMod ℓ) → σ • x = x := by
    intro σ hσ x m hx hs hm0 hsq
    obtain ⟨c, hc⟩ := hsq
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    refine fixed_odd hP h2P hσ hs (fun hxP => hm0 ?_) (c := c) ?_
    · have : ((m : ℤ) : 𝓞 L) ∈ P := by
        rw [Int.cast_natCast, ← hx, pow_two]; exact P.mul_mem_left _ hxP
      have := (hdiv _).2 this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) ℓ).2 this
    · have : (((m : ℤ) - c ^ 2 : ℤ) : 𝓞 L) ∈ P := by
        rw [← hdiv, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hc]; ring
      rw [hx]; push_cast at this; exact this
  by_cases hall : ∀ i : Fin k, ((p i : ℕ) : ZMod ℓ) ≠ 0 ∧ IsSquare ((p i : ℕ) : ZMod ℓ)
  · left
    exact fun σ hσ i => hfix σ hσ _ _ (hR i) (hsgn σ i) (hall i).1 (hall i).2
  right
  have hz : ∀ i : Fin k, ((p i : ℕ) : ZMod ℓ) = 0 → p i = ℓ := fun i h0 => by
    have := (ZMod.natCast_eq_zero_iff _ _).1 h0
    exact ((Nat.prime_dvd_prime_iff_eq hℓp (h1 i i.2).1).1 this).symm
  by_cases h0 : ∃ i : Fin k, ((p i : ℕ) : ZMod ℓ) = 0
  · obtain ⟨i₀, h0⟩ := h0
    have e0 := hz i₀ h0
    refine ⟨i₀, fun σ hσ h i => ?_⟩
    by_cases hi : i = i₀
    · rw [hi]; exact h
    · have h3 := h2 i₀ i₀.2 i i.2 (fun e => hi (Fin.ext e.symm))
      refine hfix σ hσ _ _ (hR i) (hsgn σ i) (fun h4 => h3.1 (e0.trans (hz i h4).symm)) ?_
      have := h3.2
      rw [e0] at this; exact this
  · push Not at h0 hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hn0 := hi₀ (h0 i₀)
    refine ⟨i₀, fun σ hσ h i => ?_⟩
    by_cases hsq : IsSquare ((p i : ℕ) : ZMod ℓ)
    · exact hfix σ hσ _ _ (hR i) (hsgn σ i) (h0 i) hsq
    · have h3 := hfix σ hσ (R i * R i₀) (p i * p i₀) (by rw [mul_pow, hR, hR]; push_cast; ring)
        (by
          rw [smul_mul', h]
          rcases hsgn σ i with e | e <;> rw [e]
          · left; rfl
          · right; ring)
        (by push_cast; exact mul_ne_zero (h0 i) (h0 i₀)) (by push_cast; exact nonsq_mul hsq hn0)
      rw [smul_mul', h] at h3
      refine mul_right_cancel₀ ?_ h3
      intro hzero
      have := hR i₀
      rw [hzero] at this
      have h5 : p i₀ = 0 := by
        have : ((p i₀ : ℕ) : 𝓞 L) = 0 := by rw [← this]; simp
        exact_mod_cast this
      exact (h1 i₀ i₀.2).1.ne_zero h5

theorem realize_aux {k : ℕ} {p : ℕ → ℕ} (h1 : ∀ i < k, (p i).Prime ∧ p i % 8 = 1)
    (h2 : ∀ i < k, ∀ j < k, i ≠ j → p i ≠ p j ∧ IsSquare ((p j : ℕ) : ZMod (p i)))
    (L : Type) [Field L] [NumberField L] (f : ℚ[X]) (hf : f = ∏ i : Fin k, (X ^ 2 - C (p i : ℚ)))
    [IsSplittingField ℚ L f] :
    OMA.S_arxiv_1911_08742_c2.HasCyclicDecompositionRealization (Multiplicative (Fin k → ZMod 2)) := by
  classical
  have hfac : ∀ i : Fin k, (X ^ 2 - C (p i : ℚ)) ≠ 0 := fun i => X_pow_sub_C_ne_zero (by norm_num) _
  have hf0 : f ≠ 0 := by rw [hf]; exact Finset.prod_ne_zero_iff.2 fun i _ => hfac i
  have : Normal ℚ L := Normal.of_isSplittingField f
  have hG : IsGalois ℚ L := { }
  have hroot : ∀ i : Fin k, ∃ r : L, r ^ 2 = (p i : L) := by
    intro i
    have hsp : ((X ^ 2 - C (p i : ℚ)).map (algebraMap ℚ L)).Splits :=
      (IsSplittingField.splits L f).of_dvd (by exact (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).2 hf0)
        (Polynomial.map_dvd _ (by rw [hf]; exact Finset.dvd_prod_of_mem (fun i : Fin k => X ^ 2 - C (p i : ℚ)) (Finset.mem_univ i)))
    obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)
    refine ⟨r, ?_⟩
    simpa [sub_eq_zero] using hr
  choose r hr using hroot
  have hint : ∀ i, IsIntegral ℤ (r i) := fun i => by
    refine ⟨X ^ 2 - C (p i : ℤ), by monicity!, ?_⟩
    simp [hr]
  let R : Fin k → 𝓞 L := fun i => ⟨r i, hint i⟩
  have hR : ∀ i, R i ^ 2 = (p i : 𝓞 L) := fun i => by
    apply RingOfIntegers.ext
    change r i ^ 2 = algebraMap (𝓞 L) L (p i : 𝓞 L)
    rw [hr, map_natCast]
  have hr0 : ∀ i, r i ≠ 0 := fun i h => by
    have := hr i
    rw [h] at this
    have h3 : ((p i : ℕ) : L) = 0 := by rw [← this]; simp
    exact (h1 i i.2).1.ne_zero (by exact_mod_cast h3)
  have hsg : ∀ (σ : L ≃ₐ[ℚ] L) i, σ (r i) = r i ∨ σ (r i) = -r i := fun σ i => by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, hr, map_natCast]
  have hgen : ∀ σ : L ≃ₐ[ℚ] L, (∀ i, σ (r i) = r i) → σ = 1 := by
    intro σ h
    have : (σ : L →ₐ[ℚ] L) = AlgHom.id ℚ L := by
      apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L f)
      intro x hx
      have hx' := (mem_rootSet.1 hx).2
      rw [hf] at hx'
      simp only [map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hx'
      obtain ⟨i, hi⟩ := hx'
      have : x ^ 2 = r i ^ 2 := by rw [hr]; simpa [sub_eq_zero] using hi
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with rfl | rfl
      · exact h i
      · change σ (-r i) = -r i
        rw [map_neg, h i]
    ext x
    exact DFunLike.congr_fun this x
  refine ⟨L, inferInstance, inferInstance, hG, ?_, fun P hP hP0 => ?_⟩
  · -- the sign map
    let s : (L ≃ₐ[ℚ] L) → Fin k → ZMod 2 := fun σ i => if σ (r i) = r i then 0 else 1
    have hnn : ∀ i, r i ≠ -r i := fun i h => hr0 i (by
      have : (2 : L) * r i = 0 := by linear_combination h
      simpa using this)
    have hs : ∀ σ i, σ (r i) = (-1 : L) ^ (s σ i).val * r i := fun σ i => by
      by_cases h : σ (r i) = r i
      · simp [s, h]
      · have h' := (hsg σ i).resolve_left h
        have : (s σ i) = 1 := by simp only [s, if_neg h]
        rw [this, h']; simp [ZMod.val_one]
    have hsmul : ∀ σ τ, s (σ * τ) = s σ + s τ := by
      intro σ τ
      funext i
      have e : (σ * τ) (r i) = σ (τ (r i)) := rfl
      rcases hsg σ i with a | a <;> rcases hsg τ i with b | b <;>
        simp [s, e, a, b, (hnn i).symm, Pi.add_apply] <;> decide
    let φ : (L ≃ₐ[ℚ] L) →* Multiplicative (Fin k → ZMod 2) :=
      { toFun := fun σ => Multiplicative.ofAdd (s σ)
        map_one' := by
          have : s 1 = 0 := by funext i; simp [s]
          rw [this]; rfl
        map_mul' := fun σ τ => by rw [hsmul]; rfl }
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_one]
      intro σ hσ
      apply hgen
      intro i
      have h3 : s σ = 0 := hσ
      have h4 := hs σ i
      rw [h3] at h4; simpa using h4
    · -- surjective
      let V : Submodule (ZMod 2) (Fin k → ZMod 2) := AddSubgroup.toZModSubmodule 2 (MonoidHom.toAdditive φ).range
      have hV : ∀ σ, s σ ∈ V := fun σ => ⟨Additive.ofMul σ, rfl⟩
      have hV' : ∀ v ∈ V, ∃ σ, s σ = v := fun v ⟨σ, hσ⟩ => ⟨Additive.toMul σ, hσ⟩
      by_contra hns
      have hlt : V < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hns
        intro v
        obtain ⟨σ, hσ⟩ := hV' (Multiplicative.toAdd v) (by rw [htop]; trivial)
        exact ⟨σ, hσ⟩
      obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top V hlt
      let S : Finset (Fin k) := Finset.univ.filter fun i => g (Pi.single i 1) = 1
      have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hgv : ∀ v : Fin k → ZMod 2, g v = ∑ i ∈ S, v i := by
        intro v
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : Pi.single i (v i) = v i • (Pi.single i 1 : Fin k → ZMod 2) := by
          rw [← Pi.single_smul]; simp
        rw [this, map_smul]
        rcases z2 (g (Pi.single i 1)) with h | h <;> simp [h]
      have hSne : S.Nonempty := by
        by_contra hS
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        apply hg0
        ext v
        simp [hgv, hS]
      have hfixed : ∀ σ : L ≃ₐ[ℚ] L, σ (∏ i ∈ S, r i) = ∏ i ∈ S, r i := by
        intro σ
        have h3 : ∑ i ∈ S, s σ i = 0 := by rw [← hgv]; exact hg (hV σ)
        have h4 : Even (∑ i ∈ S, (s σ i).val) := by
          rw [← ZMod.natCast_eq_zero_iff_even]
          push_cast
          simpa using h3
        rw [map_prod, Finset.prod_congr rfl fun i _ => hs σ i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          h4.neg_one_pow, one_mul]
      obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := L) _).2 hfixed
      have hq2 : q ^ 2 = ((∏ i ∈ S, p i : ℕ) : ℚ) := by
        apply (algebraMap ℚ L).injective
        rw [map_pow, hq, ← Finset.prod_pow, Finset.prod_congr rfl fun i _ => hr i]
        push_cast; simp
      have hsqr : IsSquare (∏ i ∈ S, p i) := Rat.isSquare_natCast_iff.1 ⟨q, by rw [← hq2, pow_two]⟩
      have hsf : Squarefree (∏ i ∈ S, p i) := by
        apply Finset.squarefree_prod_of_pairwise_isCoprime
        · intro i _ j _ hij
          have h3 := (h2 i i.2 j j.2 (fun e => hij (Fin.ext e))).1
          exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h1 i i.2).1 (h1 j j.2).1).2 h3)
        · exact fun i _ => (h1 i i.2).1.prime.squarefree
      obtain ⟨m, hm⟩ := hsqr
      have hm1 : m = 1 := Nat.isUnit_iff.1 (hsf m (by rw [hm]))
      obtain ⟨i, hi⟩ := hSne
      have h5 : p i ∣ 1 := by
        have := Finset.dvd_prod_of_mem (fun i : Fin k => p i) hi
        rw [hm, hm1] at this; simpa using this
      exact (h1 i i.2).1.one_lt.ne' (Nat.dvd_one.1 h5)
  · refine decomp h1 h2 R hR (fun σ h => hgen σ fun i => ?_) (fun σ i => ?_) P hP hP0
    · exact congrArg (algebraMap (𝓞 L) L) (h i)
    · rcases hsg σ i with h | h
      · left; exact RingOfIntegers.ext h
      · right; exact RingOfIntegers.ext h

theorem realize (k : ℕ) :
    OMA.S_arxiv_1911_08742_c2.HasCyclicDecompositionRealization (Multiplicative (Fin k → ZMod 2)) := by
  obtain ⟨p, h1, h2⟩ := primes_exist k
  let f : ℚ[X] := ∏ i : Fin k, (X ^ 2 - C (p i : ℚ))
  have hN : NumberField f.SplittingField := { }
  have hS : @IsSplittingField ℚ f.SplittingField _ _ DivisionRing.toRatAlgebra f := by
    convert Polynomial.IsSplittingField.splittingField f
    exact Subsingleton.elim _ _
  exact @realize_aux k p h1 h2 f.SplittingField _ hN f rfl hS

end MultiQuad

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_08742_c2.main := by
  intro G _ _ hG
  letI : CommGroup G := { ‹Group G› with
    mul_comm := fun a b => by
      have h := hG (a * b)
      have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_left (hG a)
      have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_left (hG b)
      calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_left h).symm
        _ = b * a := by rw [mul_inv_rev, ha, hb] }
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) fun x => by
    rw [two_nsmul]; exact hG (Additive.toMul x)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  have e := Module.finBasis (ZMod 2) (Additive G)
  obtain ⟨L, i1, i2, i3, ⟨φ⟩, h⟩ := MultiQuad.realize (Module.finrank (ZMod 2) (Additive G))
  refine ⟨L, i1, i2, i3, ⟨φ.trans ?_⟩, h⟩
  exact (AddEquiv.toMultiplicative e.equivFun.toAddEquiv.symm).trans ⟨⟨fun x => Additive.toMul (Multiplicative.toAdd x), fun g => Multiplicative.ofAdd (Additive.ofMul g),
      fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
