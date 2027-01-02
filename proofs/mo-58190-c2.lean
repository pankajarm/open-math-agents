import OMAStatements.S_mo_58190_c2
import Mathlib

open MvPolynomial OMA.S_mo_58190_c2

namespace P58190c2

abbrev R := MvPolynomial (Fin 2) ℂ

lemma coeff_act (ω : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M = Matrix.scalar (Fin 2) ω) (f : R)
    (n : Fin 2 →₀ ℕ) : coeff n (act M f) = ω ^ (n 0 + n 1) * coeff n f := by
  have hX : ∀ i, act M (X i) = C ω * X i := by
    intro i; subst hM
    fin_cases i <;> simp [act, Fin.sum_univ_two, Matrix.scalar_apply]
  have hm : ∀ (s : Fin 2 →₀ ℕ) (c : ℂ), act M (monomial s c) = monomial s (ω ^ (s 0 + s 1) * c) := by
    intro s c
    rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      map_mul, map_mul, map_pow, map_pow, hX, hX]
    have : act M (C c) = C c := (act M).commutes c
    rw [this, map_mul, map_pow]
    ring
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [hm, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]; ring

/-- exponents -/
noncomputable def ex (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
@[simp] lemma ex0 (i j : ℕ) : ex i j 0 = i := by simp [ex]
@[simp] lemma ex1 (i j : ℕ) : ex i j 1 = j := by simp [ex]
lemma ex_eta (n : Fin 2 →₀ ℕ) : n = ex (n 0) (n 1) := by ext i; fin_cases i <;> simp
lemma ex_inj {i j k l : ℕ} : ex i j = ex k l ↔ i = k ∧ j = l := by
  constructor
  · intro h; exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl
lemma ex_zero : ex 0 0 = 0 := by simp [ex]

section
variable (A : Subalgebra ℂ R) (hA : ∀ f : R, f ∈ A ↔ ∀ n, coeff n f ≠ 0 → 3 ∣ n 0 + n 1)
include hA

lemma coeff3_mul (f g : R) (hf : f ∈ A) (hg : g ∈ A) (n : Fin 2 →₀ ℕ) (hn : n 0 + n 1 = 3) :
    coeff n (f * g) = coeff 0 f * coeff n g + coeff n f * coeff 0 g := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hne : ((0, n) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ≠ (n, 0) := by
    intro h; exact hn0 (congrArg Prod.snd h)
  rw [coeff_mul, ← Finset.sum_pair (f := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => coeff x.1 f * coeff x.2 g) hne]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · rintro ⟨a, b⟩ hx hnot
    replace hx : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    dsimp only at hx ⊢
    by_contra hc
    have h1 := (hA f).1 hf a (left_ne_zero_of_mul hc)
    have h2 := (hA g).1 hg b (right_ne_zero_of_mul hc)
    have e0 : a 0 + b 0 = n 0 := by rw [← hx]; rfl
    have e1 : a 1 + b 1 = n 1 := by rw [← hx]; rfl
    apply hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have : a 0 + a 1 = 0 ∨ b 0 + b 1 = 0 := by omega
    rcases this with h | h
    · left
      have : a = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst this; simpa using hx
    · right
      have : b = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst this; simpa using hx

lemma mono_mem (i j : ℕ) (h : 3 ∣ i + j) (c : ℂ) : monomial (ex i j) c ∈ A := by
  classical
  rw [hA]; intro n hn
  rw [coeff_monomial] at hn
  have : ex i j = n := by by_contra h'; simp [h'] at hn
  subst this; simpa using h

set_option maxHeartbeats 1000000 in
/-- the Krull dimension is at least two -/
lemma two_le_dim : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
  have hmem3 : ∀ i : Fin 2, (X i ^ 3 : R) ∈ A := by
    intro i; rw [hA]; intro n hn
    rw [coeff_X_pow] at hn
    have : Finsupp.single i 3 = n := by by_contra h'; simp [h'] at hn
    subst this; fin_cases i <;> simp
  let e1 : R →ₐ[ℂ] R := aeval ![0, X 1]
  let e2 : R →ₐ[ℂ] ℂ := aeval ![0, 0]
  have k1 : ∀ x : A, x ∈ RingHom.ker (e1.comp A.val) ↔ e1 x.1 = 0 := fun x => RingHom.mem_ker
  have k2 : ∀ x : A, x ∈ RingHom.ker (e2.comp A.val) ↔ e2 x.1 = 0 := fun x => RingHom.mem_ker
  have e10 : e1 (X 0) = 0 := by simp [e1]
  have e11 : e1 (X 1) = X 1 := by simp [e1]
  have e21 : e2 (X 1) = 0 := by simp [e2]
  have hc : e2 = e2.comp e1 := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [e1, e2]
  have p1 : (RingHom.ker (e1.comp A.val)).IsPrime := RingHom.ker_isPrime _
  have p2 : (RingHom.ker (e2.comp A.val)).IsPrime := RingHom.ker_isPrime _
  clear_value e1 e2
  generalize RingHom.ker (e1.comp A.val) = I1 at k1 p1
  generalize RingHom.ker (e2.comp A.val) = I2 at k2 p2
  let P0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  let P1 : PrimeSpectrum A := ⟨I1, p1⟩
  let P2 : PrimeSpectrum A := ⟨I2, p2⟩
  have i01 : (⊥ : Ideal A) < I1 := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have hx : (⟨X 0 ^ 3, hmem3 0⟩ : A) ∈ I1 := by
      rw [k1]; rw [map_pow, e10]; simp
    rw [← h, Ideal.mem_bot] at hx
    have := congrArg Subtype.val hx
    exact pow_ne_zero 3 (X_ne_zero (R := ℂ) (0 : Fin 2)) this
  have i12 : I1 < I2 := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [k1] at hx
      rw [k2, hc, AlgHom.comp_apply, hx, map_zero]
    · intro h
      have hx : (⟨X 1 ^ 3, hmem3 1⟩ : A) ∈ I2 := by
        rw [k2]; rw [map_pow, e21]; simp
      rw [← h, k1] at hx
      rw [map_pow, e11] at hx
      exact pow_ne_zero 3 (X_ne_zero (R := ℂ) (1 : Fin 2)) hx
  have h01 : P0 < P1 := i01
  have h12 : P1 < P2 := i12
  let s : LTSeries (PrimeSpectrum A) :=
    { length := 2, toFun := ![P0, P1, P2], step := by intro i; fin_cases i; exacts [h01, h12] }
  exact Order.LTSeries.length_le_krullDim s

set_option maxHeartbeats 3000000 in
/-- number of relations in any presentation -/
lemma relations (m r : ℕ) (φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) (g : Fin r → MvPolynomial (Fin m) ℂ)
    (hφ : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span (Set.range g)) : m ≤ r + 1 := by
  classical
  let p : Fin m → ℂ := fun i => coeff 0 (φ (X i) : R)
  let d : Fin 4 → (Fin 2 →₀ ℕ) := ![ex 3 0, ex 2 1, ex 1 2, ex 0 3]
  have hd : ∀ k, d k 0 + d k 1 = 3 := by intro k; fin_cases k <;> simp [d]
  let D : Fin 4 → Derivation ℂ (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) := fun k =>
    mkDerivation ℂ fun i => C (coeff (d k) (φ (X i) : R))
  have hev : ∀ h, eval p h = coeff 0 (φ h : R) := by
    intro h
    have : (aeval p : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ) =
        ((aeval (fun _ => 0) : R →ₐ[ℂ] ℂ).comp A.val).comp φ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [p, ← constantCoeff_eq, aeval_zero]
    have h' := DFunLike.congr_fun this h
    simpa [← constantCoeff_eq, aeval_zero, coe_aeval_eq_eval] using h'
  have hD : ∀ k h, eval p (D k h) = coeff (d k) (φ h : R) := by
    intro k h
    have hdk : (0 : Fin 2 →₀ ℕ) ≠ d k := by intro h; have := hd k; rw [← h] at this; simp at this
    induction h using MvPolynomial.induction_on with
    | C c =>
      have : φ (C c) = algebraMap ℂ A c := φ.commutes c
      rw [this]
      have h2 : ((algebraMap ℂ A c : A) : R) = C c := rfl
      rw [h2, coeff_C, if_neg hdk, ← algebraMap_eq, Derivation.map_algebraMap, map_zero]
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha =>
      rw [Derivation.leibniz, map_mul φ, Subalgebra.coe_mul,
        coeff3_mul A hA _ _ (φ a).2 (φ (X i)).2 _ (hd k), map_add, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, ha, hev a]
      have hDX : D k (X i) = C (coeff (d k) (φ (X i) : R)) := mkDerivation_X _ _ _
      rw [hDX, eval_C, eval_X]; ring
  let lam : MvPolynomial (Fin m) ℂ → (Fin m → ℂ) := fun h i => eval p (pderiv i h)
  let q : Fin 4 → Fin 4 → MvPolynomial (Fin m) ℂ → ℂ := fun k l h => eval p (D k (D l h))
  have hI : ∀ h, φ h = 0 → eval p h = 0 ∧ ∀ k, eval p (D k h) = 0 := by
    intro h hh; refine ⟨by rw [hev, hh]; simp, fun k => by rw [hD, hh]; simp⟩
  have hDlam : ∀ k h, eval p (D k h) = ∑ i, coeff (d k) (φ (X i) : R) * lam h i := by
    intro k h
    simp only [D, lam]
    induction h using MvPolynomial.induction_on with
    | C c => simp [derivation_C]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
    | mul_X a j ha =>
      simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, ha, mkDerivation_X, eval_C, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, pderiv_X]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro b _ hb; simp [Pi.single_apply, hb.symm]
        · simp
      · exact Finset.sum_congr rfl fun i _ => by ring
  -- quadratic products
  have hq : ∀ k l u v, eval p u = 0 → eval p v = 0 →
      q k l (u * v) = eval p (D k u) * eval p (D l v) + eval p (D l u) * eval p (D k v) := by
    intro k l u v hu hv
    simp only [q, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hu, hv]; ring
  have hlam : ∀ u v, eval p u = 0 → eval p v = 0 → lam (u * v) = 0 := by
    intro u v hu hv; ext i
    simp only [lam, Derivation.leibniz, map_add, smul_eq_mul, map_mul, hu, hv]; simp
  let M : MvPolynomial (Fin m) ℂ →ₗ[ℂ] (Fin m → ℂ) × (Fin 3 → ℂ) :=
    { toFun := fun h => (lam h, ![q 1 1 h, q 2 2 h, q 0 3 h])
      map_add' := by
        intro a b; ext i
        · simp [lam]
        · fin_cases i <;> simp [q]
      map_smul' := by
        intro c a; ext i
        · simp [lam]
        · fin_cases i <;> simp [q] }
  have hMmul : ∀ h g, φ g = 0 → M (h * g) = eval p h • M g := by
    intro h g hg
    obtain ⟨h0, h1⟩ := hI g hg
    ext i
    · simp [M, lam, Derivation.leibniz, h0]
    · fin_cases i <;> simp [M, q, Derivation.leibniz, h0, h1]
  let W : Submodule ℂ ((Fin m → ℂ) × (Fin 3 → ℂ)) := Submodule.span ℂ (Set.range fun j => M (g j))
  have hgI : ∀ j, φ (g j) = 0 := by
    intro j
    have : g j ∈ RingHom.ker φ := by rw [hk]; exact Ideal.subset_span ⟨j, rfl⟩
    exact this
  have hMW : ∀ h, φ h = 0 → M h ∈ W := by
    intro h hh
    have h1 : h ∈ Ideal.span (Set.range g) := by rw [← hk]; exact hh
    rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, rfl⟩ := h1
    rw [map_sum]
    refine W.sum_mem fun j _ => ?_
    rw [smul_eq_mul, hMmul _ _ (hgI j)]
    exact W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hWr : Module.finrank ℂ W ≤ r := by
    have := finrank_range_le_card (R := ℂ) (fun j => M (g j))
    rwa [Fintype.card_fin] at this
  -- the kernel of the linear part
  let L : (Fin m → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v k => ∑ i, coeff (d k) (φ (X i) : R) * v i
      map_add' := by intro a b; ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c a; ext k; simp [Finset.mul_sum, mul_left_comm] }
  have hL : m ≤ Module.finrank ℂ (LinearMap.ker L) + 4 := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fin_fun] at h1 h2
    omega
  -- lifts of the four cubic monomials
  have hlift : ∀ k : Fin 4, ∃ u, (φ u : R) = monomial (d k) 1 := by
    intro k
    have hm : monomial (d k) (1 : ℂ) ∈ A := by
      rw [ex_eta (d k)]; exact mono_mem A hA _ _ (by rw [hd k]) 1
    obtain ⟨u, hu⟩ := hφ ⟨_, hm⟩
    exact ⟨u, by rw [hu]⟩
  choose u hu using hlift
  have hu0 : ∀ k, eval p (u k) = 0 := by
    intro k; rw [hev, hu, coeff_monomial, if_neg]
    intro h; have := hd k; rw [h] at this; simp at this
  have huD : ∀ k l, eval p (D l (u k)) = if k = l then 1 else 0 := by
    intro k l; rw [hD, hu, coeff_monomial]
    congr 1
    simp only [eq_iff_iff]
    fin_cases k <;> fin_cases l <;> simp [d, ex_inj]
  have hrel : ∀ a b c e : Fin 4, d a + d b = d c + d e → φ (u a * u b - u c * u e) = 0 := by
    intro a b c e h
    apply Subtype.ext
    rw [map_sub, map_mul, map_mul]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hu, monomial_mul, h, sub_self, Subalgebra.coe_zero]
  have hdd : ∀ i j k l, ex i j + ex k l = ex (i + k) (j + l) := by
    intro i j k l; ext x; fin_cases x <;> simp
  have hM0 : ∀ a b c e : Fin 4, M (u a * u b - u c * u e) =
      (0, ![q 1 1 (u a * u b) - q 1 1 (u c * u e), q 2 2 (u a * u b) - q 2 2 (u c * u e),
        q 0 3 (u a * u b) - q 0 3 (u c * u e)]) := by
    intro a b c e
    rw [map_sub]
    have h1 : ∀ a b, M (u a * u b) = (0, ![q 1 1 (u a * u b), q 2 2 (u a * u b), q 0 3 (u a * u b)]) := by
      intro a b
      change (lam (u a * u b), _) = _
      rw [hlam _ _ (hu0 a) (hu0 b)]
    rw [h1, h1]
    ext i
    · simp
    · fin_cases i <;> simp
  have hz : ∀ z : Fin 3 → ℂ, ((0, z) : (Fin m → ℂ) × (Fin 3 → ℂ)) ∈ W := by
    intro z
    have m1 := hMW _ (hrel 0 2 1 1 (by simp [d, hdd]))
    have m2 := hMW _ (hrel 1 3 2 2 (by simp [d, hdd]))
    have m3 := hMW _ (hrel 0 3 1 2 (by simp [d, hdd]))
    rw [hM0] at m1 m2 m3
    simp only [hq _ _ _ _ (hu0 _) (hu0 _), huD] at m1 m2 m3
    have := W.add_mem (W.add_mem (W.smul_mem (-(z 0) / 2) m1) (W.smul_mem (-(z 1) / 2) m2)) (W.smul_mem (z 2) m3)
    convert this using 1
    ext i
    · simp
    · fin_cases i <;> simp <;> ring
  have hKlift : ∀ v ∈ LinearMap.ker L, ∃ h, φ h = 0 ∧ lam h = v := by
    intro v hv
    have hv' : ∀ k, ∑ i, coeff (d k) (φ (X i) : R) * v i = 0 := fun k => congrFun hv k
    let w : MvPolynomial (Fin m) ℂ := ∑ i, C (v i) * (X i - C (p i))
    have hw0 : eval p w = 0 := by simp [w]
    have hwl : lam w = v := by
      ext j
      simp [lam, w, Derivation.leibniz, pderiv_X, Pi.single_apply]
    have hwD : ∀ k, coeff (d k) (φ w : R) = 0 := by
      intro k; rw [← hD, hDlam, hwl, hv']
    have key : ∃ h, φ h = φ w ∧ lam h = 0 := by
      have gen : ∀ n ∈ (φ w : R).support, ∃ h, (φ h : R) = monomial n (coeff n (φ w : R)) ∧ lam h = 0 := by
        intro n hn
        rw [mem_support_iff] at hn
        have h3 := (hA _).1 (φ w).2 n hn
        have hn0 : n 0 + n 1 ≠ 0 := by
          intro h
          have : n = 0 := by ext i; fin_cases i <;> simp <;> omega
          subst this; exact hn (by rw [← hev, hw0])
        have hn3 : n 0 + n 1 ≠ 3 := by
          intro h
          have : ∃ k, n = d k := by
            rw [ex_eta n]
            have : (n 0 = 3 ∧ n 1 = 0) ∨ (n 0 = 2 ∧ n 1 = 1) ∨ (n 0 = 1 ∧ n 1 = 2) ∨ (n 0 = 0 ∧ n 1 = 3) := by omega
            rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
          obtain ⟨k, rfl⟩ := this
          exact hn (hwD k)
        obtain ⟨a, b, a', b', hs, ht, e0, e1⟩ : ∃ a b a' b', a + b = 3 ∧ 3 ∣ a' + b' ∧
            n 0 = a + a' ∧ n 1 = b + b' := by
          by_cases h : 3 ≤ n 0
          · exact ⟨3, 0, n 0 - 3, n 1, by omega, by omega, by omega, by omega⟩
          · exact ⟨n 0, 3 - n 0, 0, n 1 - (3 - n 0), by omega, by omega, by omega, by omega⟩
        have hpos : a' + b' ≠ 0 := by omega
        obtain ⟨h1, hh1⟩ := hφ ⟨_, mono_mem A hA a b (by omega) (coeff n (φ w : R))⟩
        obtain ⟨h2, hh2⟩ := hφ ⟨_, mono_mem A hA a' b' ht 1⟩
        refine ⟨h1 * h2, ?_, hlam _ _ ?_ ?_⟩
        · rw [map_mul, Subalgebra.coe_mul, hh1, hh2, monomial_mul, hdd, ← e0, ← e1, ← ex_eta, mul_one]
        · rw [hev, hh1, ← ex_zero, coeff_monomial, if_neg]
          rw [ex_inj]; omega
        · rw [hev, hh2, ← ex_zero, coeff_monomial, if_neg]
          rw [ex_inj]; omega
      choose! F hF using gen
      refine ⟨∑ n ∈ (φ w : R).support, F n, ?_, ?_⟩
      · apply Subtype.ext
        have e : ((φ (∑ n ∈ (φ w : R).support, F n) : A) : R) = ∑ n ∈ (φ w : R).support, (φ (F n) : R) := by
          rw [map_sum]; exact map_sum A.val _ _
        rw [e, Finset.sum_congr rfl fun n hn => (hF n hn).1]
        exact (φ w : R).support_sum_monomial_coeff
      · ext i
        simp only [lam, map_sum, Pi.zero_apply]
        exact Finset.sum_eq_zero fun n hn => congrFun (hF n hn).2 i
    obtain ⟨h, h1, h2⟩ := key
    refine ⟨w - h, by rw [map_sub, h1, sub_self], ?_⟩
    have : lam (w - h) = lam w - lam h := by ext i; simp [lam]
    rw [this, h2, hwl, sub_zero]
  have hsub : (LinearMap.ker L).prod (⊤ : Submodule ℂ (Fin 3 → ℂ)) ≤ W := by
    rintro ⟨v, z⟩ ⟨hv, -⟩
    obtain ⟨h, h1, h2⟩ := hKlift v hv
    have a1 := W.add_mem (hMW h h1) (hz (z - (M h).2))
    convert a1 using 1
    refine Prod.ext ?_ ?_
    · change v = lam h + 0
      rw [h2, add_zero]
    · change z = (M h).2 + (z - (M h).2)
      abel
  have hfin : Module.finrank ℂ (LinearMap.ker L) + 3 ≤ Module.finrank ℂ W := by
    let J : (LinearMap.ker L) × (Fin 3 → ℂ) →ₗ[ℂ] W :=
      ((LinearMap.ker L).subtype.prodMap LinearMap.id).codRestrict W fun x => hsub ⟨x.1.2, trivial⟩
    have hJ : Function.Injective J := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : ((a : Fin m → ℂ), b) = ((a' : Fin m → ℂ), b') := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      exact Prod.ext (Subtype.ext h1) h2
    have h1 := LinearMap.finrank_le_finrank_of_injective hJ
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    omega
  omega

end

end P58190c2

open P58190c2

theorem OMA.solution : type_of% @OMA.S_mo_58190_c2.main := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
    let w : ℂˣ := (hω.isUnit (by norm_num)).unit
    have hw : IsPrimitiveRoot w 3 := IsPrimitiveRoot.coe_units_iff.1 hω
    let s : ℂˣ →* GL (Fin 2) ℂ := Units.map (Matrix.scalar (Fin 2) : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ).toMonoidHom
    have hsv : ∀ c : ℂˣ, (s c).val = Matrix.scalar (Fin 2) (c : ℂ) := fun c => rfl
    have hsi : Function.Injective s := by
      intro a b h
      have := congrArg (fun M : GL (Fin 2) ℂ => M.val 0 0) h
      simp only [hsv, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
      exact Units.ext this
    have hmem : ∀ M ∈ Subgroup.zpowers (s w), ∃ c : ℂˣ, M = s c ∧ c ^ 3 = 1 := by
      rintro _ ⟨k, rfl⟩
      refine ⟨w ^ k, by simp, ?_⟩
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hw.pow_eq_one, one_zpow]
    have hA : ∀ f : R, f ∈ invariants (Subgroup.zpowers (s w)) ↔ ∀ n, coeff n f ≠ 0 → 3 ∣ n 0 + n 1 := by
      intro f
      constructor
      · intro hf n hn
        have h1 := congrArg (coeff n) (hf (s w) (Subgroup.mem_zpowers _))
        rw [coeff_act _ _ (hsv w)] at h1
        have : (w : ℂ) ^ (n 0 + n 1) = 1 := by
          apply mul_right_cancel₀ hn; rw [h1, one_mul]
        exact hω.dvd_of_pow_eq_one _ this
      · intro hf M hM
        obtain ⟨c, rfl, hc⟩ := hmem M hM
        ext n
        rw [coeff_act _ _ (hsv c)]
        by_cases hn : coeff n f = 0
        · rw [hn, mul_zero]
        · obtain ⟨k, hk⟩ := hf n hn
          rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, hc]; simp
    refine ⟨Subgroup.zpowers (s w), ?_, ?_, ?_⟩
    · rw [Nat.card_zpowers, orderOf_injective s hsi, ← hw.eq_orderOf]
    · intro M hM
      obtain ⟨c, rfl, -⟩ := hmem M hM
      exact ⟨c, hsv c⟩
    · rintro ⟨m, r, φ, g, hφ, hk, hdim⟩
      have h1 := relations _ hA m r φ g hφ hk
      have h2 := two_le_dim _ hA
      have h3 : ((r + 2 : ℕ) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := by
        rw [← hdim]; push_cast; gcongr
      have h4 : r + 2 ≤ m := by exact_mod_cast h3
      omega
  · have htop : ∀ f : R, f ∈ invariants ⊥ := by
      intro f M hM
      rw [Subgroup.mem_bot] at hM
      subst hM
      ext n
      rw [coeff_act 1 _ (by simp)]; simp
    let e : R ≃ₐ[ℂ] invariants ⊥ :=
      AlgEquiv.ofBijective ((AlgHom.id ℂ R).codRestrict _ htop)
        ⟨fun a b h => congrArg Subtype.val h, fun a => ⟨a.1, rfl⟩⟩
    refine ⟨2, 0, e.toAlgHom, Fin.elim0, e.surjective, ?_, ?_⟩
    · rw [Set.range_eq_empty, Ideal.span_empty]
      exact (RingHom.injective_iff_ker_eq_bot _).1 e.injective
    · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp
