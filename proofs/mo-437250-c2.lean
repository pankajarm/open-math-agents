import OMAStatements.S_mo_437250_c2
import Mathlib

namespace OMA.P_mo_437250_c2
open Polynomial

/-- Over an algebraically closed field `k` inside `K` there is a valuation ring of `K` that contains
`k` and has residue field `k`: every element of the ring is congruent to a constant. -/
theorem exists_place (k K : Type*) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] :
    ∃ A : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ A) ∧
      ∀ x ∈ A, ∃ c : k, A.valuation (x - algebraMap k K c) < 1 := by
  classical
  -- a minimal valuation ring containing `k`
  let S : Set (Set K) :=
    {s | ∃ A : ValuationSubring K, (A : Set K) = s ∧ ∀ c : k, algebraMap k K c ∈ A}
  obtain ⟨m, hm⟩ : ∃ m, Minimal (· ∈ S) m := by
    obtain ⟨m, -, hm⟩ := zorn_superset_nonempty S (by
      intro c hc hch hne
      have hc' : ∀ s, s ∈ c → ∃ A : ValuationSubring K, (A : Set K) = s ∧
          ∀ c : k, algebraMap k K c ∈ A := fun s hs => hc hs
      choose! B hB1 hB2 using hc'
      have mem : ∀ s ∈ c, ∀ x, x ∈ s ↔ x ∈ B s := by
        intro s hs x
        conv_lhs => rw [← hB1 s hs]
        rfl
      let C : ValuationSubring K :=
        { carrier := {x | ∀ s ∈ c, x ∈ B s}
          mul_mem' := fun ha hb s hs => mul_mem (ha s hs) (hb s hs)
          one_mem' := fun s _ => one_mem _
          add_mem' := fun ha hb s hs => add_mem (ha s hs) (hb s hs)
          zero_mem' := fun s _ => zero_mem _
          neg_mem' := fun ha s hs => neg_mem (ha s hs)
          mem_or_inv_mem' := by
            intro x
            by_contra hcon
            rw [not_or] at hcon
            obtain ⟨h1, h2⟩ := hcon
            change ¬ (∀ s ∈ c, x ∈ B s) at h1
            change ¬ (∀ s ∈ c, x⁻¹ ∈ B s) at h2
            push Not at h1 h2
            obtain ⟨s, hs, hxs⟩ := h1
            obtain ⟨t, ht, hxt⟩ := h2
            rcases hch.total hs ht with h | h
            · rcases (B s).mem_or_inv_mem x with h' | h'
              · exact hxs h'
              · exact hxt ((mem t ht _).1 (h ((mem s hs _).2 h')))
            · rcases (B t).mem_or_inv_mem x with h' | h'
              · exact hxs ((mem s hs _).1 (h ((mem t ht _).2 h')))
              · exact hxt h' }
      refine ⟨(C : Set K), ⟨C, rfl, fun a s hs => hB2 s hs a⟩, ?_⟩
      intro s hs x hx
      exact (mem s hs x).2 (hx s hs)) Set.univ ⟨⊤, rfl, fun _ => trivial⟩
    exact ⟨m, hm⟩
  obtain ⟨A, hAm, hAk⟩ := hm.prop
  refine ⟨A, hAk, ?_⟩
  intro x hx
  by_contra hcon
  push Not at hcon
  let i : k →+* A := (algebraMap k K).codRestrict A.toSubring hAk
  let j : k →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp i
  let _ : Algebra k (IsLocalRing.ResidueField A) := j.toAlgebra
  let X' : A := ⟨x, hx⟩
  let t : IsLocalRing.ResidueField A := IsLocalRing.residue A X'
  have hres : ∀ a : A, IsLocalRing.residue A a = 0 ↔ A.valuation (a : K) < 1 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have ht : ∀ c : k, algebraMap k (IsLocalRing.ResidueField A) c ≠ t := by
    intro c hc
    have h1 : IsLocalRing.residue A (X' - i c) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hc.symm
    exact absurd ((hres _).1 h1) (not_lt.2 (hcon c))
  have ht0 : t ≠ 0 := by
    intro h; exact ht 0 (by rw [map_zero, h])
  have htr : Transcendental k t := by
    intro hal
    have hint : IsIntegral k t := hal.isIntegral
    have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k t hd
    exact ht c hc
  have htr' : Transcendental k t⁻¹ := by
    intro hal
    exact htr (by simpa using hal.inv)
  -- a valuation ring of the residue field in which `t⁻¹` is not a unit
  let φ : k[X] →+* IsLocalRing.ResidueField A := (aeval t⁻¹ : k[X] →ₐ[k] _).toRingHom
  have hφ : Function.Injective φ := transcendental_iff_injective.1 htr'
  let y : φ.range := ⟨t⁻¹, ⟨X, by simp [φ]⟩⟩
  have hI : Ideal.span {y} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 h
    obtain ⟨g, hg⟩ := z.2
    have h1 : φ (X * g) = φ 1 := by
      rw [map_mul, map_one, hg]
      have h2 : φ X = t⁻¹ := by simp [φ]
      rw [h2]
      exact congrArg Subtype.val hz
    have h3 := congrArg (eval 0) (hφ h1)
    simp at h3
  obtain ⟨B, hB1, hB2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hty : t⁻¹ ∈ B.nonunits := hB2 ⟨y, Ideal.subset_span rfl, rfl⟩
  have htB : t ∉ B := by
    intro h
    rw [ValuationSubring.mem_nonunits_iff] at hty
    have h1 := (B.valuation_le_one_iff t).2 h
    have h2 : B.valuation t * B.valuation t⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
    have h3 : B.valuation t * B.valuation t⁻¹ < 1 := 
      lt_of_le_of_lt (mul_le_of_le_one_left' h1) hty
    exact absurd h2 h3.ne
  -- its preimage is a smaller valuation ring
  let D : ValuationSubring K :=
    { carrier := {z | ∃ h : z ∈ A, IsLocalRing.residue A ⟨z, h⟩ ∈ B}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨mul_mem ha hb, by
          have := mul_mem ha' hb'
          rwa [← map_mul] at this⟩
      one_mem' := ⟨one_mem _, by
        have h : IsLocalRing.residue A ⟨1, one_mem _⟩ = 1 := map_one _
        rw [h]; exact one_mem _⟩
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨add_mem ha hb, by
          have := add_mem ha' hb'
          rwa [← map_add] at this⟩
      zero_mem' := ⟨zero_mem _, by
        have h : IsLocalRing.residue A ⟨0, zero_mem _⟩ = 0 := map_zero _
        rw [h]; exact zero_mem _⟩
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨neg_mem ha, by
          have := neg_mem ha'
          rwa [← map_neg] at this⟩
      mem_or_inv_mem' := by
        intro z
        change (∃ h : z ∈ A, IsLocalRing.residue A ⟨z, h⟩ ∈ B) ∨
          (∃ h : z⁻¹ ∈ A, IsLocalRing.residue A ⟨z⁻¹, h⟩ ∈ B)
        by_cases h1 : z ∈ A
        · by_cases h2 : z⁻¹ ∈ A
          · rcases eq_or_ne z 0 with h0 | h0
            · left
              refine ⟨h1, ?_⟩
              have : IsLocalRing.residue A ⟨z, h1⟩ = 0 := by
                rw [← map_zero (IsLocalRing.residue A)]
                exact congrArg _ (Subtype.ext h0)
              rw [this]; exact zero_mem _
            · have h3 : IsLocalRing.residue A ⟨z, h1⟩ * IsLocalRing.residue A ⟨z⁻¹, h2⟩ = 1 := by
                rw [← map_mul, ← map_one (IsLocalRing.residue A)]
                exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0))
              rcases B.mem_or_inv_mem (IsLocalRing.residue A ⟨z, h1⟩) with h | h
              · exact Or.inl ⟨h1, h⟩
              · right
                refine ⟨h2, ?_⟩
                rwa [eq_inv_of_mul_eq_one_right h3]
          · left
            refine ⟨h1, ?_⟩
            have h3 : IsLocalRing.residue A ⟨z, h1⟩ = 0 := by
              rw [hres]
              by_contra h4
              apply h2
              rw [← A.valuation_le_one_iff, map_inv₀]
              exact inv_le_one_of_one_le₀ (not_lt.1 h4)
            rw [h3]; exact zero_mem _
        · right
          have h2 : z⁻¹ ∈ A := (A.mem_or_inv_mem z).resolve_left h1
          refine ⟨h2, ?_⟩
          have h3 : IsLocalRing.residue A ⟨z⁻¹, h2⟩ = 0 := by
            rw [hres]
            rw [← A.valuation_le_one_iff, not_le] at h1
            show A.valuation z⁻¹ < 1
            rw [map_inv₀]
            exact inv_lt_one_of_one_lt₀ h1
          rw [h3]; exact zero_mem _ }
  have hDk : ∀ c : k, algebraMap k K c ∈ D := by
    intro c
    refine ⟨hAk c, ?_⟩
    apply hB1
    exact ⟨C c, by simp only [φ]; exact aeval_C _ _⟩
  have hDS : (D : Set K) ∈ S := ⟨D, rfl, hDk⟩
  have hle : (D : Set K) ≤ m := by
    rw [← hAm]
    rintro z ⟨h, -⟩
    exact h
  have hge := hm.le_of_le hDS hle
  have hxD : x ∈ (D : Set K) := hge (by rw [← hAm]; exact hx)
  obtain ⟨h, h'⟩ := hxD
  exact htB h'

/-- Two terms `a x^(q^n)` and `b y^(q^n)` with values `y < x` have the same value for at most one `n`. -/
theorem collide {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b x y : Γ} (hb : b ≠ 0)
    (hy : y ≠ 0) (hxy : y < x) {M N : ℕ} (hMN : M < N)
    (h1 : a * x ^ M = b * y ^ M) (h2 : a * x ^ N = b * y ^ N) : False := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hMN
  have h3 : b * y ^ M * x ^ (d + 1) = b * y ^ M * y ^ (d + 1) := by
    rw [← h1, mul_assoc, ← pow_add, show M + (d + 1) = M + d + 1 by ring, h2, h1, mul_assoc, ← pow_add,
      show M + (d + 1) = M + d + 1 by ring]
  have h4 := mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero _ hy)) h3
  have h5 : y ^ (d + 1) < x ^ (d + 1) := pow_lt_pow_left₀ hxy zero_le (Nat.succ_ne_zero d)
  exact absurd h4 h5.ne'

/-- An algebraic constant has finitely many Frobenius powers. -/
theorem orbit_finite (p : ℕ) [Fact p.Prime] (c : AlgebraicClosure (ZMod p)) (f : ℕ) :
    (Set.range fun n : ℕ => c ^ ((p ^ f) ^ n)).Finite := by
  have hint : IsIntegral (ZMod p) c := Algebra.IsIntegral.isIntegral c
  have : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {c}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin (ZMod p) {c}) := Module.finite_of_finite (ZMod p)
  refine Set.Finite.subset
    (Set.toFinite ((IntermediateField.adjoin (ZMod p) {c} : IntermediateField _ _) : Set _)) ?_
  rintro _ ⟨n, rfl⟩
  exact pow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) c) _

/-- The value of the sum is the value of a single term, along an infinite set of exponents. -/
theorem single (p : ℕ) [Fact p.Prime] (f : ℕ) (hf : 1 ≤ f) (K : Type*) [Field K]
    [Algebra (AlgebraicClosure (ZMod p)) K] [CharP K p] (A : ValuationSubring K)
    (hA : ∀ x ∈ A, ∃ c : AlgebraicClosure (ZMod p), A.valuation (x - algebraMap _ K c) < 1) :
    ∀ (s : ℕ) (w b : Fin s → K),
      LinearIndependent (AlgebraicClosure (ZMod p)) w → b ≠ 0 → ∀ N : Set ℕ, N.Infinite →
      ∃ N' ⊆ N, N'.Infinite ∧ ∃ u β : K, u ≠ 0 ∧ β ≠ 0 ∧ (∃ i, A.valuation u ≤ A.valuation (w i)) ∧
        ∀ n ∈ N', A.valuation (∑ i, b i * w i ^ ((p ^ f) ^ n))
          = A.valuation β * A.valuation u ^ ((p ^ f) ^ n) := by
  classical
  have hq : 1 < p ^ f := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  intro s
  induction s with
  | zero => intro w b _ hb; exact absurd (Subsingleton.elim _ _) hb
  | succ s ih =>
    intro w b hw hb N hN
    obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => A.valuation (w i)
    have hw0 : ∀ i, w i ≠ 0 := fun i => hw.ne_zero i
    have hv0 : A.valuation (w i0) ≠ 0 := (Valuation.ne_zero_iff _).2 (hw0 i0)
    -- subtract multiples of the largest element
    have hc : ∀ i, ∃ c : AlgebraicClosure (ZMod p),
        A.valuation (w i - algebraMap _ K c * w i0) < A.valuation (w i0) := by
      intro i
      have h1 : w i / w i0 ∈ A := by
        rw [← A.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi0 i) zero_le
      obtain ⟨c, hc⟩ := hA _ h1
      refine ⟨c, ?_⟩
      have h2 : w i - algebraMap _ K c * w i0 = (w i / w i0 - algebraMap _ K c) * w i0 := by
        rw [sub_mul, div_mul_cancel₀ _ (hw0 i0)]
      rw [h2, map_mul]
      calc _ < 1 * A.valuation (w i0) := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hv0)
        _ = _ := one_mul _
    choose c hc using hc
    let w' : Fin s → K := fun i => w (i0.succAbove i) - algebraMap _ K (c (i0.succAbove i)) * w i0
    have hw' : LinearIndependent (AlgebraicClosure (ZMod p)) w' := by
      rw [Fintype.linearIndependent_iff] at hw ⊢
      intro g hg
      let G : Fin (s + 1) → AlgebraicClosure (ZMod p) :=
        i0.insertNth (-∑ i, g i * c (i0.succAbove i)) g
      have h1 : ∑ i, G i • w i = 0 := by
        rw [Fin.sum_univ_succAbove _ i0]
        simp only [G, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [← hg]
        simp only [w', Algebra.smul_def, map_neg, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib,
          neg_mul, Finset.sum_mul, mul_assoc]
        ring
      intro i
      have h2 := hw G h1 (i0.succAbove i)
      simpa [G] using h2
    -- pass to exponents where the powers of the constants do not change
    obtain ⟨N1, hN1, hN1i, d, hd⟩ : ∃ N1 ⊆ N, N1.Infinite ∧
        ∃ d : Fin (s + 1) → AlgebraicClosure (ZMod p),
          ∀ n ∈ N1, ∀ i, c i ^ ((p ^ f) ^ n) = d i := by
      let F : ℕ → (Fin (s + 1) → AlgebraicClosure (ZMod p)) := fun n i => c i ^ ((p ^ f) ^ n)
      have hfin : (F '' N).Finite := by
        refine Set.Finite.subset (Set.Finite.pi' fun i => orbit_finite p (c i) f) ?_
        rintro _ ⟨n, -, rfl⟩ i
        exact ⟨n, rfl⟩
      by_contra hcon
      push Not at hcon
      apply hN
      have h1 : N ⊆ ⋃ d ∈ F '' N, {n ∈ N | F n = d} := by
        intro n hn
        simp only [Set.mem_iUnion]
        exact ⟨F n, ⟨n, hn, rfl⟩, hn, rfl⟩
      refine Set.Finite.subset (hfin.biUnion fun d _ => ?_) h1
      by_contra h2
      obtain ⟨n, hn, i, hi⟩ := hcon {n ∈ N | F n = d} (fun n hn => hn.1) h2 d
      exact hi (congrFun hn.2 i)
    let b' : Fin s → K := fun i => b (i0.succAbove i)
    let b0 : K := b i0 + ∑ i, b' i * algebraMap _ K (d (i0.succAbove i))
    have hT : ∀ n ∈ N1, ∑ i, b i * w i ^ ((p ^ f) ^ n)
        = b0 * w i0 ^ ((p ^ f) ^ n) + ∑ i, b' i * w' i ^ ((p ^ f) ^ n) := by
      intro n hn
      rw [Fin.sum_univ_succAbove _ i0]
      have h1 : ∀ i : Fin s, w (i0.succAbove i) ^ ((p ^ f) ^ n)
          = w' i ^ ((p ^ f) ^ n)
            + algebraMap _ K (d (i0.succAbove i)) * w i0 ^ ((p ^ f) ^ n) := by
        intro i
        have h2 : w (i0.succAbove i) = w' i + algebraMap _ K (c (i0.succAbove i)) * w i0 := by
          simp only [w']; ring
        rw [h2, ← pow_mul p f n, add_pow_char_pow, mul_pow, ← map_pow, pow_mul p f n, hd n hn]
      simp only [h1, b0, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, b', mul_assoc]
      ring
    by_cases hb' : b' = 0
    · have hbi : b i0 ≠ 0 := by
        intro h
        apply hb
        funext i
        refine i0.succAboveCases h (fun j => ?_) i
        exact congrFun hb' j
      refine ⟨N1, hN1, hN1i, w i0, b i0, hw0 i0, hbi, ⟨i0, le_rfl⟩, ?_⟩
      intro n hn
      have h1 : ∑ i, b i * w i ^ ((p ^ f) ^ n) = b i0 * w i0 ^ ((p ^ f) ^ n) := by
        rw [hT n hn]
        simp [b0, hb']
      rw [h1, map_mul, map_pow]
    · obtain ⟨N2, hN2, hN2i, u, β, hu, hβ, ⟨i1, hi1⟩, hN2v⟩ := ih w' b' hw' hb' N1 hN1i
      have huw : A.valuation u < A.valuation (w i0) := lt_of_le_of_lt hi1 (hc _)
      have hv : A.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
      have hvβ : A.valuation β ≠ 0 := (Valuation.ne_zero_iff _).2 hβ
      by_cases hb0 : b0 = 0
      · refine ⟨N2, hN2.trans hN1, hN2i, u, β, hu, hβ, ⟨i0, huw.le⟩, ?_⟩
        intro n hn
        rw [hT n (hN2 hn), hb0, zero_mul, zero_add, hN2v n hn]
      have hvb0 : A.valuation b0 ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
      let P : ℕ → Prop := fun n => A.valuation b0 * A.valuation (w i0) ^ ((p ^ f) ^ n)
          < A.valuation β * A.valuation u ^ ((p ^ f) ^ n)
      let Q : ℕ → Prop := fun n => A.valuation β * A.valuation u ^ ((p ^ f) ^ n)
          < A.valuation b0 * A.valuation (w i0) ^ ((p ^ f) ^ n)
      have hsplit : {n ∈ N2 | P n}.Infinite ∨ {n ∈ N2 | Q n}.Infinite := by
        by_contra hcon
        rw [not_or, Set.not_infinite, Set.not_infinite] at hcon
        apply hN2i
        have hone : {n ∈ N2 | A.valuation b0 * A.valuation (w i0) ^ ((p ^ f) ^ n)
            = A.valuation β * A.valuation u ^ ((p ^ f) ^ n)}.Subsingleton := by
          rintro n ⟨-, hn⟩ m ⟨-, hm⟩
          rcases lt_trichotomy n m with h | h | h
          · exact (collide hvβ hv huw (Nat.pow_lt_pow_right hq h) hn hm).elim
          · exact h
          · exact (collide hvβ hv huw (Nat.pow_lt_pow_right hq h) hm hn).elim
        refine Set.Finite.subset ((hcon.1.union hcon.2).union hone.finite) ?_
        intro n hn
        rcases lt_trichotomy (A.valuation b0 * A.valuation (w i0) ^ ((p ^ f) ^ n))
          (A.valuation β * A.valuation u ^ ((p ^ f) ^ n)) with h | h | h
        · exact Or.inl (Or.inl ⟨hn, h⟩)
        · exact Or.inr ⟨hn, h⟩
        · exact Or.inl (Or.inr ⟨hn, h⟩)
      rcases hsplit with h | h
      · refine ⟨_, fun n hn => hN1 (hN2 hn.1), h, u, β, hu, hβ, ⟨i0, huw.le⟩, ?_⟩
        rintro n ⟨hn, hP⟩
        rw [hT n (hN2 hn), Valuation.map_add_eq_of_lt_right, hN2v n hn]
        rw [hN2v n hn, map_mul, map_pow]
        exact hP
      · refine ⟨_, fun n hn => hN1 (hN2 hn.1), h, w i0, b0, hw0 i0, hb0, ⟨i0, le_rfl⟩, ?_⟩
        rintro n ⟨hn, hQ⟩
        rw [hT n (hN2 hn), Valuation.map_add_eq_of_lt_left, map_mul, map_pow]
        rw [hN2v n hn, map_mul, map_pow]
        exact hQ

/-- Finitely many constants lie in a subfield of `K` with `q^r` elements. -/
theorem exists_subfield (p : ℕ) [Fact p.Prime] (f : ℕ) (hf : 1 ≤ f) (K : Type*) [Field K]
    [Algebra (AlgebraicClosure (ZMod p)) K] (s : ℕ) (c : Fin s → AlgebraicClosure (ZMod p)) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ F : Subfield K, Nat.card F = (p ^ f) ^ r ∧ ∀ i, algebraMap _ K (c i) ∈ F := by
  let e : GaloisField p f →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let _ : Algebra (GaloisField p f) (AlgebraicClosure (ZMod p)) := e.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) (GaloisField p f) (AlgebraicClosure (ZMod p)) :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.IsAlgebraic (GaloisField p f) (AlgebraicClosure (ZMod p)) :=
    Algebra.IsAlgebraic.tower_top (K := ZMod p) (GaloisField p f)
  let L : IntermediateField (GaloisField p f) (AlgebraicClosure (ZMod p)) :=
    IntermediateField.adjoin (GaloisField p f) (Set.range c)
  have : FiniteDimensional (GaloisField p f) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨Module.finrank (GaloisField p f) L, Module.finrank_pos,
    L.toSubfield.map (algebraMap _ K), ?_, ?_⟩
  · have h1 : Nat.card L = (p ^ f) ^ Module.finrank (GaloisField p f) L := by
      rw [Module.natCard_eq_pow_finrank (K := GaloisField p f), GaloisField.card p f (by omega)]
    rw [← h1]
    exact Nat.card_image_of_injective (algebraMap (AlgebraicClosure (ZMod p)) K).injective
      (L : Set (AlgebraicClosure (ZMod p)))
  · intro i
    exact ⟨c i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩

theorem criterion (p : ℕ) [Fact p.Prime] (f : ℕ) (hf : 1 ≤ f) (K : Type*) [Field K]
    [Algebra (AlgebraicClosure (ZMod p)) K] (s : ℕ) (w : Fin s → K) :
    (∃ b : Fin s → K, b ≠ 0 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ k, ∑ i, b i * w i ^ ((p ^ f) ^ n k) = 0) ↔
      ∃ r : ℕ, 1 ≤ r ∧ ∃ F : Subfield K, Nat.card F = (p ^ f) ^ r ∧ ¬ LinearIndependent F w := by
  have : CharP K p :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod p)) K).injective p
  constructor
  · rintro ⟨b, hb, n, hn, hrel⟩
    have hdep : ¬ LinearIndependent (AlgebraicClosure (ZMod p)) w := by
      intro hw
      obtain ⟨A, -, hA⟩ := exists_place (AlgebraicClosure (ZMod p)) K
      obtain ⟨N', hN', hinf, u, β, hu, hβ, -, hval⟩ :=
        single p f hf K A hA s w b hw hb (Set.range n) (Set.infinite_range_of_injective hn.injective)
      obtain ⟨m, hm⟩ := hinf.nonempty
      obtain ⟨k, rfl⟩ := hN' hm
      have h1 := hval _ hm
      rw [hrel k, map_zero] at h1
      exact mul_ne_zero ((Valuation.ne_zero_iff _).2 hβ)
        (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)) h1.symm
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    obtain ⟨r, hr, F, hF, hgF⟩ := exists_subfield p f hf K s g
    refine ⟨r, hr, F, hF, ?_⟩
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun j => ⟨algebraMap _ K (g j), hgF j⟩, ?_, i, ?_⟩
    · rw [← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def (g j) (w j)]
      rfl
    · intro h
      apply hi
      have h1 : algebraMap (AlgebraicClosure (ZMod p)) K (g i) = 0 := congrArg Subtype.val h
      rwa [map_eq_zero] at h1
  · rintro ⟨r, hr, F, hF, hdep⟩
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    have : Finite F := Nat.finite_of_card_ne_zero (by
      rw [hF]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = (p ^ f) ^ r := by rw [← Nat.card_eq_fintype_card, hF]
    refine ⟨fun j => (g j : K), ?_, fun k => r * k, ?_, ?_⟩
    · intro h
      apply hi
      exact Subtype.ext (congrFun h i)
    · intro a b hab
      exact Nat.mul_lt_mul_of_pos_left hab (by omega)
    · intro k
      have h1 : ∀ x : F, (x : K) ^ ((p ^ f) ^ (r * k)) = x := by
        intro x
        have h2 : x ^ ((p ^ f) ^ (r * k)) = x := by
          rw [pow_mul, ← hcard, FiniteField.pow_card_pow]
        exact_mod_cast congrArg Subtype.val h2
      have h3 : (∑ j, g j • w j) ^ ((p ^ f) ^ (r * k)) = 0 := by
        rw [hg]
        exact zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
      rw [← pow_mul p f, sum_pow_char_pow, pow_mul p f] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_pow, h1]

end OMA.P_mo_437250_c2

open OMA.P_mo_437250_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_437250_c2.main := by
  intro p _ f hf K _ _ s w
  exact criterion p f hf K s w
