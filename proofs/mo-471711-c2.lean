import OMAStatements.S_mo_471711_c2

open OMA.S_mo_471711_c2

namespace OMA.S_mo_471711_c2.Proof

/-! ### Part 1: Parent theorem `mo-471711` -/

private theorem part1 :
    ∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
      x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 →
      y₂⁻¹ * x₂ - y₁⁻¹ * x₁ ≠ 0 → x₂⁻¹ * y₂ - x₁⁻¹ * y₁ ≠ 0 →
      let u := -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁))
      let v := -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁))
      let w : K := 1
      x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0 := by
  intro K _ x y z X Y Z hx hy hX hY ha hb u v w
  let t := -(y⁻¹ * x * u + y⁻¹ * z)
  have hu : (Y⁻¹ * X - y⁻¹ * x) * u = -(Y⁻¹ * Z - y⁻¹ * z) := by
    dsimp [u]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have h1 : x * u + y * t + z = 0 := by
    simp [t, mul_add, ← mul_assoc, hy]
  have h2' : Y⁻¹ * X * u + t + Y⁻¹ * Z = 0 := by
    dsimp [t]
    rw [sub_mul] at hu
    linear_combination (norm := abel) hu
  have h2 := congrArg (Y * ·) h2'
  simp [mul_add, ← mul_assoc, hY] at h2
  have p := congrArg (x⁻¹ * ·) h1
  have q := congrArg (X⁻¹ * ·) h2
  simp [mul_add, ← mul_assoc, hx] at p
  simp [mul_add, ← mul_assoc, hX] at q
  have ht : (X⁻¹ * Y - x⁻¹ * y) * t = -(X⁻¹ * Z - x⁻¹ * z) := by
    rw [sub_mul]
    linear_combination (norm := abel) q - p
  have hv := congrArg ((X⁻¹ * Y - x⁻¹ * y)⁻¹ * ·) ht
  rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul, mul_neg] at hv
  change t = v at hv
  simpa [w, ← hv] using And.intro h1 h2

/-! ### Part 2: Twisted Laurent series division ring `TwistedLaurent F σ` -/

private def powEquiv {F : Type} [Field F] (σ : F ≃+* F) : ℕ → F ≃+* F
  | 0 => RingEquiv.refl F
  | k + 1 => (powEquiv σ k).trans σ

private theorem powEquiv_zero {F : Type} [Field F] (σ : F ≃+* F) (a : F) :
    powEquiv σ 0 a = a := rfl

private theorem powEquiv_succ {F : Type} [Field F] (σ : F ≃+* F) (k : ℕ) (a : F) :
    powEquiv σ (k + 1) a = σ (powEquiv σ k a) := rfl

private theorem powEquiv_add {F : Type} [Field F] (σ : F ≃+* F) (m n : ℕ) (a : F) :
    powEquiv σ (m + n) a = powEquiv σ m (powEquiv σ n a) := by
  induction m with
  | zero => simp [powEquiv_zero]
  | succ m ih =>
    rw [Nat.succ_add, powEquiv_succ, powEquiv_succ, ih]

private theorem powEquiv_symm_apply {F : Type} [Field F] (σ : F ≃+* F) (k : ℕ) (a : F) :
    powEquiv σ k (powEquiv σ.symm k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powEquiv_succ, powEquiv_succ]
    have hcomm : powEquiv σ k (σ.symm (powEquiv σ.symm k a)) =
        σ.symm (powEquiv σ k (powEquiv σ.symm k a)) := by
      clear ih
      generalize powEquiv σ.symm k a = b
      induction k generalizing b with
      | zero => rfl
      | succ k ihk =>
        rw [powEquiv_succ, powEquiv_succ, ihk]
        simp
    rw [hcomm, ih, RingEquiv.apply_symm_apply]

private theorem powEquiv_symm_apply' {F : Type} [Field F] (σ : F ≃+* F) (k : ℕ) (a : F) :
    powEquiv σ.symm k (powEquiv σ k a) = a := by
  simpa using powEquiv_symm_apply σ.symm k a

private def zpowEquiv {F : Type} [Field F] (σ : F ≃+* F) : ℤ → F ≃+* F
  | Int.ofNat k => powEquiv σ k
  | Int.negSucc k => powEquiv σ.symm (k + 1)

private theorem zpowEquiv_zero {F : Type} [Field F] (σ : F ≃+* F) (a : F) :
    zpowEquiv σ 0 a = a := rfl

private theorem zpowEquiv_one {F : Type} [Field F] (σ : F ≃+* F) (a : F) :
    zpowEquiv σ 1 a = σ a := rfl

private theorem zpowEquiv_neg_ofNat {F : Type} [Field F] (σ : F ≃+* F) (k : ℕ) (a : F) :
    zpowEquiv σ (-(k : ℤ)) a = powEquiv σ.symm k a := by
  cases k with
  | zero => rfl
  | succ k => rfl

private theorem zpowEquiv_add_one {F : Type} [Field F] (σ : F ≃+* F) (i : ℤ) (a : F) :
    zpowEquiv σ (i + 1) a = σ (zpowEquiv σ i a) := by
  cases i with
  | ofNat k =>
    change powEquiv σ (k + 1) a = σ (powEquiv σ k a)
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      change a = σ (σ.symm a)
      exact (RingEquiv.apply_symm_apply σ a).symm
    | succ k =>
      change powEquiv σ.symm (k + 1) a = σ (powEquiv σ.symm (k + 2) a)
      conv_rhs => rw [powEquiv_succ]
      rw [RingEquiv.apply_symm_apply]

private theorem zpowEquiv_sub_one {F : Type} [Field F] (σ : F ≃+* F) (i : ℤ) (a : F) :
    zpowEquiv σ (i - 1) a = σ.symm (zpowEquiv σ i a) := by
  have h := zpowEquiv_add_one σ (i - 1) a
  rw [sub_add_cancel] at h
  rw [h, RingEquiv.symm_apply_apply]

private theorem zpowEquiv_add {F : Type} [Field F] (σ : F ≃+* F) (i j : ℤ) (a : F) :
    zpowEquiv σ (i + j) a = zpowEquiv σ i (zpowEquiv σ j a) := by
  induction i using Int.induction_on with
  | zero => simp [zpowEquiv_zero]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) + j = ((k : ℤ) + j) + 1 by ring, zpowEquiv_add_one,
      zpowEquiv_add_one, ih]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) + j = (-(k : ℤ) + j) - 1 by ring, zpowEquiv_sub_one,
      zpowEquiv_sub_one, ih]

private structure TwistedLaurent (F : Type) [Field F] (σ : F ≃+* F) where
  coeff : ℤ → F
  bdd : ∃ N : ℤ, ∀ n : ℤ, n < N → coeff n = 0

private theorem TwistedLaurent.ext {F : Type} [Field F] {σ : F ≃+* F}
    {f g : TwistedLaurent F σ} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g
  simp only [TwistedLaurent.mk.injEq]
  exact funext h

private noncomputable def tlZero {F : Type} [Field F] {σ : F ≃+* F} : TwistedLaurent F σ where
  coeff _ := 0
  bdd := ⟨0, fun _ _ => rfl⟩

private noncomputable def tlOne {F : Type} [Field F] {σ : F ≃+* F} : TwistedLaurent F σ where
  coeff n := if n = 0 then 1 else 0
  bdd := ⟨0, fun _ hn => if_neg (ne_of_lt hn)⟩

private noncomputable def tlAdd {F : Type} [Field F] {σ : F ≃+* F}
    (f g : TwistedLaurent F σ) : TwistedLaurent F σ where
  coeff n := f.coeff n + g.coeff n
  bdd := by
    rcases f.bdd with ⟨Nf, hNf⟩
    rcases g.bdd with ⟨Ng, hNg⟩
    refine ⟨min Nf Ng, fun n hn => ?_⟩
    rw [hNf n (lt_of_lt_of_le hn (min_le_left _ _)),
      hNg n (lt_of_lt_of_le hn (min_le_right _ _)), add_zero]

private noncomputable def tlNeg {F : Type} [Field F] {σ : F ≃+* F}
    (f : TwistedLaurent F σ) : TwistedLaurent F σ where
  coeff n := -f.coeff n
  bdd := by
    rcases f.bdd with ⟨Nf, hNf⟩
    exact ⟨Nf, fun n hn => by rw [hNf n hn, neg_zero]⟩

private noncomputable def mulTerm {F : Type} [Field F] {σ : F ≃+* F}
    (f g : TwistedLaurent F σ) (k i : ℤ) : F :=
  f.coeff i * zpowEquiv σ i (g.coeff (k - i))

private noncomputable def mulCoeff {F : Type} [Field F] {σ : F ≃+* F}
    (f g : TwistedLaurent F σ) (k : ℤ) : F :=
  ∑ᶠ i : ℤ, mulTerm f g k i

private theorem mulCoeff_eq_sum {F : Type} [Field F] {σ : F ≃+* F}
    (f g : TwistedLaurent F σ) {Nf Ng : ℤ}
    (hf : ∀ n < Nf, f.coeff n = 0) (hg : ∀ n < Ng, g.coeff n = 0) (k : ℤ) :
    mulCoeff f g k = ∑ i ∈ Finset.Icc Nf (k - Ng), mulTerm f g k i := by
  unfold mulCoeff
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  apply hi
  unfold mulTerm
  by_cases h1 : i < Nf
  · rw [hf i h1, zero_mul]
  · have h2 : k - i < Ng := by omega
    rw [hg (k - i) h2, map_zero, mul_zero]

private noncomputable def tlMul {F : Type} [Field F] {σ : F ≃+* F}
    (f g : TwistedLaurent F σ) : TwistedLaurent F σ where
  coeff k := mulCoeff f g k
  bdd := by
    rcases f.bdd with ⟨Nf, hNf⟩
    rcases g.bdd with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun k hk => ?_⟩
    rw [mulCoeff_eq_sum f g hNf hNg k]
    have hemp : Finset.Icc Nf (k - Ng) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]

private theorem tlMul_assoc {F : Type} [Field F] {σ : F ≃+* F}
    (f g h : TwistedLaurent F σ) : tlMul (tlMul f g) h = tlMul f (tlMul g h) := by
  rcases f.bdd with ⟨Nf, hNf⟩
  rcases g.bdd with ⟨Ng, hNg⟩
  rcases h.bdd with ⟨Nh, hNh⟩
  have hfg : ∀ n < Nf + Ng, (tlMul f g).coeff n = 0 := by
    intro n hn
    change mulCoeff f g n = 0
    rw [mulCoeff_eq_sum f g hNf hNg n, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hgh : ∀ n < Ng + Nh, (tlMul g h).coeff n = 0 := by
    intro n hn
    change mulCoeff g h n = 0
    rw [mulCoeff_eq_sum g h hNg hNh n, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  apply TwistedLaurent.ext
  intro k
  change mulCoeff (tlMul f g) h k = mulCoeff f (tlMul g h) k
  rw [mulCoeff_eq_sum (tlMul f g) h hfg hNh k, mulCoeff_eq_sum f (tlMul g h) hNf hgh k]
  unfold mulTerm
  have hL : ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh),
      (tlMul f g).coeff a * zpowEquiv σ a (h.coeff (k - a)) =
      ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh), ∑ i ∈ Finset.Icc Nf (a - Ng),
        f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    change mulCoeff f g a * zpowEquiv σ a (h.coeff (k - a)) = _
    rw [mulCoeff_eq_sum f g hNf hNg a, Finset.sum_mul]
    rfl
  have hR : ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)),
      f.coeff i * zpowEquiv σ i ((tlMul g h).coeff (k - i)) =
      ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)), ∑ j ∈ Finset.Icc Ng (k - i - Nh),
        f.coeff i * zpowEquiv σ i (g.coeff j) * zpowEquiv σ (i + j) (h.coeff (k - (i + j))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change f.coeff i * zpowEquiv σ i (mulCoeff g h (k - i)) = _
    rw [mulCoeff_eq_sum g h hNg hNh (k - i), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold mulTerm
    rw [map_mul, ← mul_assoc, ← zpowEquiv_add, sub_sub]
  rw [hL, hR]
  have hL_sigma :
      ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh), ∑ i ∈ Finset.Icc Nf (a - Ng),
        f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a)) =
      ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)), ∑ a ∈ Finset.Icc (i + Ng) (k - Nh),
        f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a)) := by
    have hL1 :
        ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh), ∑ i ∈ Finset.Icc Nf (a - Ng),
          f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a)) =
        ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh), ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)),
          if i + Ng ≤ a then
            f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a))
          else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Icc] at ha
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hR1 :
        ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)), ∑ a ∈ Finset.Icc (i + Ng) (k - Nh),
          f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a)) =
        ∑ i ∈ Finset.Icc Nf (k - (Ng + Nh)), ∑ a ∈ Finset.Icc (Nf + Ng) (k - Nh),
          if i + Ng ≤ a then
            f.coeff i * zpowEquiv σ i (g.coeff (a - i)) * zpowEquiv σ a (h.coeff (k - a))
          else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hL1, hR1, Finset.sum_comm]
  rw [hL_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_bij (fun a _ => a - i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a₁ _ a₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨i + j, Finset.mem_Icc.2 (by omega), by ring⟩
  · intro a _
    have hia : i + (a - i) = a := by ring
    rw [hia]

private theorem tlOne_mul {F : Type} [Field F] {σ : F ≃+* F} (f : TwistedLaurent F σ) :
    tlMul tlOne f = f := by
  rcases f.bdd with ⟨Nf, hNf⟩
  have h1 : ∀ n < (0 : ℤ), (tlOne : TwistedLaurent F σ).coeff n = 0 :=
    fun n hn => if_neg (ne_of_lt hn)
  apply TwistedLaurent.ext
  intro k
  change mulCoeff tlOne f k = f.coeff k
  rw [mulCoeff_eq_sum tlOne f h1 hNf k]
  by_cases hk : k < Nf
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hNf k hk]
  · have h0 : (0 : ℤ) ∈ Finset.Icc 0 (k - Nf) := Finset.mem_Icc.2 (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [mulTerm, tlOne, zpowEquiv_zero]
    · intro i _ hi
      simp [mulTerm, tlOne, hi]
    · intro hnot
      exact absurd h0 hnot

private theorem tlMul_one {F : Type} [Field F] {σ : F ≃+* F} (f : TwistedLaurent F σ) :
    tlMul f tlOne = f := by
  rcases f.bdd with ⟨Nf, hNf⟩
  have h1 : ∀ n < (0 : ℤ), (tlOne : TwistedLaurent F σ).coeff n = 0 :=
    fun n hn => if_neg (ne_of_lt hn)
  apply TwistedLaurent.ext
  intro k
  change mulCoeff f tlOne k = f.coeff k
  rw [mulCoeff_eq_sum f tlOne hNf h1 k]
  by_cases hk : k < Nf
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hNf k hk]
  · have hkmem : k ∈ Finset.Icc Nf (k - 0) := Finset.mem_Icc.2 (by omega)
    rw [Finset.sum_eq_single k]
    · simp [mulTerm, tlOne]
    · intro i _ hi
      have hsub : k - i ≠ 0 := by omega
      simp [mulTerm, tlOne, hsub]
    · intro hnot
      exact absurd hkmem hnot

private theorem tlMul_add {F : Type} [Field F] {σ : F ≃+* F}
    (f g h : TwistedLaurent F σ) :
    tlMul f (tlAdd g h) = tlAdd (tlMul f g) (tlMul f h) := by
  rcases f.bdd with ⟨Nf, hNf⟩
  rcases g.bdd with ⟨Ng, hNg⟩
  rcases h.bdd with ⟨Nh, hNh⟩
  have hgh : ∀ n < min Ng Nh, (tlAdd g h).coeff n = 0 := fun n hn => by
    change g.coeff n + h.coeff n = 0
    rw [hNg n (lt_of_lt_of_le hn (min_le_left _ _)),
      hNh n (lt_of_lt_of_le hn (min_le_right _ _)), add_zero]
  have hNg' : ∀ n < min Ng Nh, g.coeff n = 0 := fun n hn =>
    hNg n (lt_of_lt_of_le hn (min_le_left _ _))
  have hNh' : ∀ n < min Ng Nh, h.coeff n = 0 := fun n hn =>
    hNh n (lt_of_lt_of_le hn (min_le_right _ _))
  apply TwistedLaurent.ext
  intro k
  change mulCoeff f (tlAdd g h) k = mulCoeff f g k + mulCoeff f h k
  rw [mulCoeff_eq_sum f (tlAdd g h) hNf hgh k, mulCoeff_eq_sum f g hNf hNg' k,
    mulCoeff_eq_sum f h hNf hNh' k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulTerm, tlAdd, mul_add]

private theorem tlAdd_mul {F : Type} [Field F] {σ : F ≃+* F}
    (f g h : TwistedLaurent F σ) :
    tlMul (tlAdd f g) h = tlAdd (tlMul f h) (tlMul g h) := by
  rcases f.bdd with ⟨Nf, hNf⟩
  rcases g.bdd with ⟨Ng, hNg⟩
  rcases h.bdd with ⟨Nh, hNh⟩
  have hfg : ∀ n < min Nf Ng, (tlAdd f g).coeff n = 0 := fun n hn => by
    change f.coeff n + g.coeff n = 0
    rw [hNf n (lt_of_lt_of_le hn (min_le_left _ _)),
      hNg n (lt_of_lt_of_le hn (min_le_right _ _)), add_zero]
  have hNf' : ∀ n < min Nf Ng, f.coeff n = 0 := fun n hn =>
    hNf n (lt_of_lt_of_le hn (min_le_left _ _))
  have hNg' : ∀ n < min Nf Ng, g.coeff n = 0 := fun n hn =>
    hNg n (lt_of_lt_of_le hn (min_le_right _ _))
  apply TwistedLaurent.ext
  intro k
  change mulCoeff (tlAdd f g) h k = mulCoeff f h k + mulCoeff g h k
  rw [mulCoeff_eq_sum (tlAdd f g) h hfg hNh k, mulCoeff_eq_sum f h hNf' hNh k,
    mulCoeff_eq_sum g h hNg' hNh k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulTerm, tlAdd, add_mul]

private theorem tlZero_mul {F : Type} [Field F] {σ : F ≃+* F} (f : TwistedLaurent F σ) :
    tlMul tlZero f = tlZero := by
  rcases f.bdd with ⟨Nf, hNf⟩
  apply TwistedLaurent.ext
  intro k
  change mulCoeff tlZero f k = 0
  rw [mulCoeff_eq_sum tlZero f (Nf := 0) (fun _ _ => rfl) hNf k]
  simp [mulTerm, tlZero]

private theorem tlMul_zero {F : Type} [Field F] {σ : F ≃+* F} (f : TwistedLaurent F σ) :
    tlMul f tlZero = tlZero := by
  rcases f.bdd with ⟨Nf, hNf⟩
  apply TwistedLaurent.ext
  intro k
  change mulCoeff f tlZero k = 0
  rw [mulCoeff_eq_sum f tlZero hNf (Ng := 0) (fun _ _ => rfl) k]
  simp [mulTerm, tlZero]

private noncomputable instance tlRing (F : Type) [Field F] (σ : F ≃+* F) :
    Ring (TwistedLaurent F σ) where
  add := tlAdd
  zero := tlZero
  neg := tlNeg
  add_assoc a b c := TwistedLaurent.ext fun n => add_assoc (a.coeff n) (b.coeff n) (c.coeff n)
  zero_add a := TwistedLaurent.ext fun n => zero_add (a.coeff n)
  add_zero a := TwistedLaurent.ext fun n => add_zero (a.coeff n)
  add_comm a b := TwistedLaurent.ext fun n => add_comm (a.coeff n) (b.coeff n)
  neg_add_cancel a := TwistedLaurent.ext fun n => neg_add_cancel (a.coeff n)
  nsmul n f := ⟨fun k => n • f.coeff k, by
    rcases f.bdd with ⟨N, hN⟩
    exact ⟨N, fun k hk => by rw [hN k hk, smul_zero]⟩⟩
  nsmul_zero a := TwistedLaurent.ext fun k => zero_nsmul (a.coeff k)
  nsmul_succ n a := TwistedLaurent.ext fun k => succ_nsmul (a.coeff k) n
  zsmul z f := ⟨fun k => z • f.coeff k, by
    rcases f.bdd with ⟨N, hN⟩
    exact ⟨N, fun k hk => by rw [hN k hk, smul_zero]⟩⟩
  zsmul_zero' a := TwistedLaurent.ext fun k => zero_zsmul (a.coeff k)
  zsmul_succ' n a := TwistedLaurent.ext fun k => by
    change ((n.succ : ℕ) : ℤ) • a.coeff k = (n : ℤ) • a.coeff k + a.coeff k
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n a := TwistedLaurent.ext fun k => by
    change Int.negSucc n • a.coeff k = -(((n.succ : ℕ) : ℤ) • a.coeff k)
    rw [negSucc_zsmul, natCast_zsmul]
  mul := tlMul
  one := tlOne
  mul_assoc := tlMul_assoc
  one_mul := tlOne_mul
  mul_one := tlMul_one
  left_distrib := tlMul_add
  right_distrib := tlAdd_mul
  zero_mul := tlZero_mul
  mul_zero := tlMul_zero

private noncomputable def tlMono {F : Type} [Field F] {σ : F ≃+* F} (c : F) (m : ℤ) :
    TwistedLaurent F σ where
  coeff n := if n = m then c else 0
  bdd := ⟨m, fun _ hn => if_neg (ne_of_lt hn)⟩

private theorem tlMono_mul {F : Type} [Field F] {σ : F ≃+* F}
    (c : F) (m : ℤ) (f : TwistedLaurent F σ) (k : ℤ) :
    (tlMono (σ := σ) c m * f).coeff k = c * zpowEquiv σ m (f.coeff (k - m)) := by
  rcases f.bdd with ⟨Nf, hNf⟩
  have hm : ∀ n < m, (tlMono (σ := σ) c m).coeff n = 0 := fun n hn => if_neg (ne_of_lt hn)
  change mulCoeff (tlMono c m) f k = _
  rw [mulCoeff_eq_sum (tlMono c m) f hm hNf k]
  by_cases hkm : k - m < Nf
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hNf (k - m) hkm, map_zero, mul_zero]
  · have hmem : m ∈ Finset.Icc m (k - Nf) := Finset.mem_Icc.2 (by omega)
    rw [Finset.sum_eq_single m]
    · simp [mulTerm, tlMono]
    · intro i _ hi
      simp [mulTerm, tlMono, hi]
    · intro hnot
      exact absurd hmem hnot

private theorem tlMono_mul_mono {F : Type} [Field F] {σ : F ≃+* F}
    (c d : F) (m n : ℤ) :
    tlMono (σ := σ) c m * tlMono (σ := σ) d n = tlMono (c * zpowEquiv σ m d) (m + n) := by
  apply TwistedLaurent.ext
  intro k
  rw [tlMono_mul]
  by_cases h : k = m + n
  · subst h
    simp [tlMono]
  · have hsub : k - m ≠ n := by omega
    simp [tlMono, h, hsub]

private noncomputable def invSeq {F : Type} [Field F] (σ : F ≃+* F) (p : ℕ → F) : ℕ → F
  | 0 => 1
  | k + 1 =>
    - ∑ j : Fin (k + 1),
        p (j.1 + 1) * zpowEquiv σ ((j.1 + 1 : ℕ) : ℤ) (invSeq σ p (k - j.1))
termination_by n => n
decreasing_by omega

private theorem invSeq_zero {F : Type} [Field F] (σ : F ≃+* F) (p : ℕ → F) :
    invSeq σ p 0 = 1 := by
  rw [invSeq]

private theorem invSeq_succ {F : Type} [Field F] (σ : F ≃+* F) (p : ℕ → F) (k : ℕ) :
    invSeq σ p (k + 1) =
      - ∑ j : Fin (k + 1),
          p (j.1 + 1) * zpowEquiv σ ((j.1 + 1 : ℕ) : ℤ) (invSeq σ p (k - j.1)) := by
  rw [invSeq]

private theorem exists_right_inv_unit {F : Type} [Field F] {σ : F ≃+* F}
    (p : TwistedLaurent F σ) (hp_neg : ∀ n < (0 : ℤ), p.coeff n = 0) (hp0 : p.coeff 0 = 1) :
    ∃ q : TwistedLaurent F σ, (∀ n < (0 : ℤ), q.coeff n = 0) ∧ q.coeff 0 = 1 ∧ p * q = 1 := by
  let qseq : ℕ → F := invSeq σ (fun k => p.coeff (k : ℤ))
  let q : TwistedLaurent F σ :=
    { coeff := fun n => if 0 ≤ n then qseq n.toNat else 0
      bdd := ⟨0, fun n hn => if_neg (not_le_of_gt hn)⟩ }
  have hq_neg : ∀ n < (0 : ℤ), q.coeff n = 0 := fun n hn => if_neg (not_le_of_gt hn)
  have hq0 : q.coeff 0 = 1 := by
    change (if (0 : ℤ) ≤ 0 then qseq 0 else 0) = 1
    simp [qseq, invSeq_zero]
  refine ⟨q, hq_neg, hq0, ?_⟩
  apply TwistedLaurent.ext
  intro m
  change mulCoeff p q m = (if m = 0 then 1 else 0)
  rw [mulCoeff_eq_sum p q hp_neg hq_neg m, sub_zero]
  by_cases hm : m < 0
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, if_neg (ne_of_lt hm)]
  · push Not at hm
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    cases k with
    | zero =>
      simp [mulTerm, hp0, hq0, zpowEquiv_zero]
    | succ k =>
      rw [if_neg (by omega)]
      have hsplit : ∑ i ∈ Finset.Icc (0 : ℤ) ((k + 1 : ℕ) : ℤ), mulTerm p q ((k + 1 : ℕ) : ℤ) i =
          mulTerm p q ((k + 1 : ℕ) : ℤ) 0 +
          ∑ j : Fin (k + 1),
            p.coeff ((j.1 + 1 : ℕ) : ℤ) *
              zpowEquiv σ ((j.1 + 1 : ℕ) : ℤ) (qseq (k - j.1)) := by
        have h0mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) ((k + 1 : ℕ) : ℤ) :=
          Finset.mem_Icc.2 (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        congr 1
        refine Finset.sum_bij (fun i hi =>
          ⟨(i - 1).toNat, by
            have h1 := Finset.mem_erase.1 hi
            have h2 := Finset.mem_Icc.1 h1.2
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := Finset.mem_erase.1 hi₁
          have h2 := Finset.mem_erase.1 hi₂
          have h1' := Finset.mem_Icc.1 h1.2
          have h2' := Finset.mem_Icc.1 h2.2
          have hv : (i₁ - 1).toNat = (i₂ - 1).toNat := congrArg Fin.val h
          omega
        · intro j _
          refine ⟨((j.1 + 1 : ℕ) : ℤ), ?_, ?_⟩
          · rw [Finset.mem_erase, Finset.mem_Icc]
            omega
          · ext; dsimp only; omega
        · intro i hi
          have h1 := Finset.mem_erase.1 hi
          have h2 := Finset.mem_Icc.1 h1.2
          have hi_eq : (((i - 1).toNat + 1 : ℕ) : ℤ) = i := by omega
          have hsub_nonneg : 0 ≤ ((k + 1 : ℕ) : ℤ) - i := by omega
          have hsub_toNat : (((k + 1 : ℕ) : ℤ) - i).toNat = k - (i - 1).toNat := by omega
          unfold mulTerm
          rw [hi_eq]
          change p.coeff i * zpowEquiv σ i (if 0 ≤ ((k + 1 : ℕ) : ℤ) - i then
              qseq (((k + 1 : ℕ) : ℤ) - i).toNat else 0) = _
          rw [if_pos hsub_nonneg, hsub_toNat]
      rw [hsplit]
      have hterm0 : mulTerm p q ((k + 1 : ℕ) : ℤ) 0 = qseq (k + 1) := by
        unfold mulTerm
        rw [hp0, one_mul, sub_zero, zpowEquiv_zero]
        change (if (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) then qseq (((k + 1 : ℕ) : ℤ)).toNat else 0) = _
        have hpos : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        rw [if_pos hpos]
        simp
      rw [hterm0, show qseq (k + 1) = invSeq σ (fun r => p.coeff (r : ℤ)) (k + 1) from rfl,
        invSeq_succ]
      simp [qseq]

private theorem exists_inv_nonzero {F : Type} [Field F] {σ : F ≃+* F}
    (f : TwistedLaurent F σ) (hf : f ≠ 0) :
    ∃ g : TwistedLaurent F σ, f * g = 1 ∧ g * f = 1 := by
  have hex : ∃ k : ℤ, f.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (TwistedLaurent.ext hall)
  rcases hex with ⟨k0, hk0⟩
  rcases f.bdd with ⟨Nf, hNf⟩
  have hle : Nf ≤ k0 := by
    by_contra hlt
    exact hk0 (hNf k0 (lt_of_not_ge hlt))
  classical
  let S : Finset ℤ := (Finset.Icc Nf k0).filter (fun n => f.coeff n ≠ 0)
  have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hle, le_rfl⟩, hk0⟩⟩
  let v : ℤ := S.min' hSne
  have hv_mem : v ∈ S := Finset.min'_mem S hSne
  have hfv_ne : f.coeff v ≠ 0 := (Finset.mem_filter.1 hv_mem).2
  have hv_min : ∀ n < v, f.coeff n = 0 := by
    intro n hn
    by_cases hnf : n < Nf
    · exact hNf n hnf
    · by_contra hne
      have hv_le_k0 : v ≤ k0 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hv_mem).1).2
      have hnS : n ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hne⟩
      have := Finset.min'_le S n hnS
      omega
  let c : F := f.coeff v
  let u : TwistedLaurent F σ := tlMono (zpowEquiv σ (-v) c⁻¹) (-v)
  let uInv : TwistedLaurent F σ := tlMono c v
  have hu_cancel : uInv * u = 1 := by
    change tlMono (σ := σ) c v * tlMono (zpowEquiv σ (-v) c⁻¹) (-v) = 1
    rw [tlMono_mul_mono, ← zpowEquiv_add, add_neg_cancel, zpowEquiv_zero, mul_inv_cancel₀ hfv_ne]
    rfl
  let p : TwistedLaurent F σ := u * f
  have hp_neg : ∀ n < (0 : ℤ), p.coeff n = 0 := by
    intro n hn
    change (tlMono (σ := σ) (zpowEquiv σ (-v) c⁻¹) (-v) * f).coeff n = 0
    rw [tlMono_mul, sub_neg_eq_add, hv_min (n + v) (by omega), map_zero, mul_zero]
  have hp0 : p.coeff 0 = 1 := by
    change (tlMono (σ := σ) (zpowEquiv σ (-v) c⁻¹) (-v) * f).coeff 0 = 1
    rw [tlMono_mul, zero_sub, neg_neg, ← map_mul, inv_mul_cancel₀ hfv_ne, map_one]
  obtain ⟨q, hq_neg, hq0, hpq⟩ := exists_right_inv_unit p hp_neg hp0
  obtain ⟨r, _, _, hqr⟩ := exists_right_inv_unit q hq_neg hq0
  have hpr : p = r := by
    calc p = p * 1 := (mul_one p).symm
      _ = p * (q * r) := by rw [hqr]
      _ = (p * q) * r := (mul_assoc p q r).symm
      _ = 1 * r := by rw [hpq]
      _ = r := one_mul r
  have hqp : q * p = 1 := by rwa [← hpr] at hqr
  refine ⟨q * u, ?_, ?_⟩
  · calc f * (q * u)
        = 1 * (f * (q * u)) := (one_mul _).symm
      _ = (uInv * u) * (f * (q * u)) := by rw [hu_cancel]
      _ = uInv * ((u * f) * q * u) := by simp only [mul_assoc]
      _ = uInv * (p * q * u) := rfl
      _ = uInv * (1 * u) := by rw [hpq]
      _ = uInv * u := by rw [one_mul]
      _ = 1 := hu_cancel
  · calc (q * u) * f = q * (u * f) := mul_assoc q u f
      _ = q * p := rfl
      _ = 1 := hqp

private noncomputable def tlInv {F : Type} [Field F] {σ : F ≃+* F}
    (f : TwistedLaurent F σ) : TwistedLaurent F σ :=
  open Classical in
  if h : f = 0 then 0 else (exists_inv_nonzero f h).choose

private noncomputable instance tlDivisionRing (F : Type) [Field F] (σ : F ≃+* F) :
    DivisionRing (TwistedLaurent F σ) where
  __ := tlRing F σ
  inv := tlInv
  exists_pair_ne := ⟨0, 1, fun h => by
    have h0 := congrArg (fun x : TwistedLaurent F σ => x.coeff 0) h
    change (0 : F) = 1 at h0
    exact zero_ne_one h0⟩
  mul_inv_cancel a ha := by
    change a * tlInv a = 1
    simp only [tlInv, dif_neg ha]
    exact (exists_inv_nonzero a ha).choose_spec.1
  inv_zero := by
    change tlInv (0 : TwistedLaurent F σ) = 0
    unfold tlInv
    rw [dif_pos rfl]
  nnqsmul := _
  qsmul := _

/-! ### Part 3: Injectivity of `FreeAlgebra ℤ (Fin 6)` into `D` and nonexistence theorem -/

private abbrev PolyR : Type := MvPolynomial ℤ ℚ
private abbrev FracF : Type := FractionRing PolyR

private noncomputable def shiftPoly : PolyR ≃+* PolyR :=
  (MvPolynomial.renameEquiv ℚ (Equiv.addRight (1 : ℤ))).toRingEquiv

private noncomputable def shiftFrac : FracF ≃+* FracF :=
  IsLocalization.ringEquivOfRingEquiv
    (M := nonZeroDivisors PolyR) (T := nonZeroDivisors PolyR) FracF FracF shiftPoly (by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro h0
      exact hy (shiftPoly.injective (by rw [map_zero]; exact h0))
    · intro hx
      refine ⟨shiftPoly.symm x, ?_, shiftPoly.apply_symm_apply x⟩
      intro h0
      exact hx (by rw [← shiftPoly.apply_symm_apply x, h0, map_zero]))

private theorem shiftFrac_algebraMap (p : PolyR) :
    shiftFrac (algebraMap PolyR FracF p) = algebraMap PolyR FracF (shiftPoly p) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ p

private theorem shiftPoly_X (k : ℤ) :
    shiftPoly (MvPolynomial.X k : PolyR) = MvPolynomial.X (k + 1) := by
  simp [shiftPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

private theorem zpow_shiftFrac_algebraMap_X (m : ℕ) (k : ℤ) :
    zpowEquiv shiftFrac (m : ℤ) (algebraMap PolyR FracF (MvPolynomial.X k)) =
      algebraMap PolyR FracF (MvPolynomial.X (k + m)) := by
  induction m with
  | zero =>
    simp [zpowEquiv_zero]
  | succ m ih =>
    rw [Nat.cast_succ, zpowEquiv_add_one, ih, shiftFrac_algebraMap, shiftPoly_X]
    congr 2
    ring

private abbrev DivD : Type := TwistedLaurent FracF shiftFrac

private def expIdx : Fin 6 → ℕ := ![0, 1, 2, 3, 5, 7]

private theorem expIdx_injective : Function.Injective expIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [expIdx] at h ⊢

private noncomputable def genD (i : Fin 6) : DivD :=
  tlMono (algebraMap PolyR FracF ((MvPolynomial.X (0 : ℤ) : PolyR) ^ expIdx i)) 1

private noncomputable def wordFinsupp (w : List (Fin 6)) : ℤ →₀ ℕ :=
  ∑ r : Fin w.length, Finsupp.single (r.1 : ℤ) (expIdx (w.get r))

private theorem wordFinsupp_apply (w : List (Fin 6)) (k : ℤ) :
    wordFinsupp w k =
      if h : 0 ≤ k ∧ k.toNat < w.length then expIdx (w.get ⟨k.toNat, h.2⟩) else 0 := by
  unfold wordFinsupp
  rw [Finsupp.finsetSum_apply]
  by_cases h : 0 ≤ k ∧ k.toNat < w.length
  · rw [dif_pos h]
    let r0 : Fin w.length := ⟨k.toNat, h.2⟩
    rw [Finset.sum_eq_single r0]
    · have hk : (r0.1 : ℤ) = k := Int.toNat_of_nonneg h.1
      rw [Finsupp.single_apply, if_pos hk]
    · intro r _ hr
      have hne : (r.1 : ℤ) ≠ k := by
        intro heq
        apply hr
        ext
        dsimp only [r0]
        omega
      rw [Finsupp.single_apply, if_neg hne]
    · intro hnot; exact absurd (Finset.mem_univ r0) hnot
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : (r.1 : ℤ) ≠ k := by
      intro heq
      apply h
      refine ⟨by omega, ?_⟩
      have : k.toNat = r.1 := by omega
      rw [this]
      exact r.2
    rw [Finsupp.single_apply, if_neg hne]

private theorem wordFinsupp_inj {w₁ w₂ : List (Fin 6)} (hlen : w₁.length = w₂.length)
    (h : wordFinsupp w₁ = wordFinsupp w₂) : w₁ = w₂ := by
  refine List.ext_get hlen fun n h1 h2 => ?_
  have hk := congrFun (congrArg DFunLike.coe h) (n : ℤ)
  rw [wordFinsupp_apply, wordFinsupp_apply] at hk
  have hn1 : 0 ≤ (n : ℤ) ∧ (n : ℤ).toNat < w₁.length := ⟨Int.natCast_nonneg n, by simpa using h1⟩
  have hn2 : 0 ≤ (n : ℤ) ∧ (n : ℤ).toNat < w₂.length := ⟨Int.natCast_nonneg n, by simpa using h2⟩
  rw [dif_pos hn1, dif_pos hn2] at hk
  exact expIdx_injective (by simpa using hk)

private theorem wordFinsupp_cons (a : Fin 6) (l : List (Fin 6)) :
    wordFinsupp (a :: l) =
      Finsupp.single (0 : ℤ) (expIdx a) +
        (wordFinsupp l).mapDomain (fun k : ℤ => k + 1) := by
  ext k
  rw [Finsupp.add_apply, wordFinsupp_apply]
  have hmap : ((wordFinsupp l).mapDomain (fun z : ℤ => z + 1)) k = wordFinsupp l (k - 1) := by
    have hinj : Function.Injective (fun z : ℤ => z + 1) := fun _ _ h => add_right_cancel h
    conv_lhs => rw [show k = (k - 1) + 1 by ring]
    exact Finsupp.mapDomain_apply hinj _ (k - 1)
  rw [hmap, wordFinsupp_apply]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hk0), zero_add]
    by_cases hk : 0 ≤ k ∧ k.toNat < (a :: l).length
    · have hk1 : 0 ≤ k - 1 ∧ (k - 1).toNat < l.length := by
        simp only [List.length_cons] at hk
        omega
      rw [dif_pos hk, dif_pos hk1]
      have hidx : k.toNat = (k - 1).toNat + 1 := by omega
      simp only [List.get_eq_getElem, hidx, List.getElem_cons_succ]
    · have hk1 : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat < l.length) := by
        simp only [List.length_cons] at hk
        omega
      rw [dif_neg hk, dif_neg hk1]

private theorem shiftPoly_monomial (s : ℤ →₀ ℕ) :
    shiftPoly (MvPolynomial.monomial s (1 : ℚ)) =
      MvPolynomial.monomial (s.mapDomain (fun k : ℤ => k + 1)) 1 := by
  simp [shiftPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]

private theorem evalWord_eq_mono (w : List (Fin 6)) :
    FreeMonoid.lift genD (FreeMonoid.ofList w) =
      tlMono (algebraMap PolyR FracF (MvPolynomial.monomial (wordFinsupp w) 1)) (w.length : ℤ) := by
  induction w with
  | nil =>
    have h0 : wordFinsupp [] = 0 := by ext k; simp [wordFinsupp_apply]
    rw [h0, MvPolynomial.monomial_zero', map_one, map_one]
    rfl
  | cons a l ih =>
    have hcons : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
    rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih]
    unfold genD
    rw [tlMono_mul_mono, zpowEquiv_one, shiftFrac_algebraMap, shiftPoly_monomial, ← map_mul]
    have hX : (MvPolynomial.X (0 : ℤ) : PolyR) ^ expIdx a =
        MvPolynomial.monomial (Finsupp.single (0 : ℤ) (expIdx a)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hX, MvPolynomial.monomial_mul, mul_one, ← wordFinsupp_cons, List.length_cons]
    congr 1
    push_cast
    ring

private theorem distinctProjPoints_genD :
    DistinctProjPoints (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) := by
  have hne : ∀ i : Fin 6, genD i ≠ 0 := by
    intro i h0
    have hc := congrArg (fun x : DivD => x.coeff 1) h0
    simp only [genD, tlMono, if_true] at hc
    change algebraMap PolyR FracF ((MvPolynomial.X (0 : ℤ) : PolyR) ^ expIdx i) = 0 at hc
    have hpoly : (MvPolynomial.X (0 : ℤ) : PolyR) ^ expIdx i = 0 :=
      IsFractionRing.injective PolyR FracF (by rw [hc, map_zero])
    have heval := congrArg (MvPolynomial.eval (fun _ : ℤ => (2 : ℚ))) hpoly
    simp at heval
  refine ⟨Or.inl (hne 0), Or.inl (hne 3), ?_⟩
  rintro ⟨c, hc3, hc4, _⟩
  have hg0_inv : genD 0 * tlMono (1 : FracF) (-1) = 1 := by
    simp only [genD, expIdx, Matrix.cons_val_zero, pow_zero, map_one]
    rw [tlMono_mul_mono]
    simp only [map_one, mul_one, add_neg_cancel]
    rfl
  have hc_eq : c = tlMono (algebraMap PolyR FracF ((MvPolynomial.X (0 : ℤ) : PolyR) ^ 3)) 0 := by
    have h1 := congrArg (· * tlMono (1 : FracF) (-1)) hc3
    rw [mul_assoc, hg0_inv, mul_one] at h1
    rw [← h1]
    simp only [genD, expIdx]
    rw [tlMono_mul_mono]
    simp
  rw [hc_eq] at hc4
  have hcoeff := congrArg (fun x : DivD => x.coeff 1) hc4
  rw [tlMono_mul] at hcoeff
  simp only [genD, expIdx, tlMono, sub_zero, if_true, zpowEquiv_zero, ← map_mul,
    Matrix.cons_val_one, Matrix.cons_val_four] at hcoeff
  have hpoly : (MvPolynomial.X (0 : ℤ) : PolyR) ^ 5 =
      (MvPolynomial.X (0 : ℤ) : PolyR) ^ 3 * (MvPolynomial.X (0 : ℤ) : PolyR) ^ 1 :=
    IsFractionRing.injective PolyR FracF hcoeff
  have heval := congrArg (MvPolynomial.eval (fun _ : ℤ => (2 : ℚ))) hpoly
  norm_num at heval

private theorem equivMA_ι (a : Fin 6) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := Fin 6) (FreeAlgebra.ι ℤ a) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ) := by
  change (FreeAlgebra.lift ℤ fun x : Fin 6 =>
    MonoidAlgebra.of ℤ (FreeMonoid (Fin 6)) (FreeMonoid.of x)) (FreeAlgebra.ι ℤ a) = _
  rw [FreeAlgebra.lift_ι_apply]
  rfl

private theorem evalFree6_genD_injective :
    Function.Injective (evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5)) := by
  let gvec : Fin 6 → DivD := ![genD 0, genD 1, genD 2, genD 3, genD 4, genD 5]
  have hgvec : gvec = genD := by
    funext i
    fin_cases i <;> rfl
  have hker : ∀ P : FreeAlgebra ℤ (Fin 6), evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) P = 0 → P = 0 := by
    intro P hP0
    unfold evalFree6 at hP0
    change FreeAlgebra.lift ℤ gvec P = 0 at hP0
    rw [hgvec] at hP0
    let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := Fin 6)
    let f : MonoidAlgebra ℤ (FreeMonoid (Fin 6)) := e P
    have hlift : FreeAlgebra.lift ℤ genD P =
        ∑ w ∈ f.coeff.support, (f.coeff w : DivD) * FreeMonoid.lift genD w := by
      have hPeq : P = e.symm f := (e.symm_apply_apply P).symm
      rw [hPeq]
      have hf_sum : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
        apply MonoidAlgebra.coeff_injective
        rw [MonoidAlgebra.coeff_sum]
        simpa only [MonoidAlgebra.coeff_single, Finsupp.sum] using (Finsupp.sum_single f.coeff).symm
      conv_lhs => rw [hf_sum, map_sum, map_sum]
      have hword : ∀ w : FreeMonoid (Fin 6),
          FreeAlgebra.lift ℤ genD (e.symm (MonoidAlgebra.single w (1 : ℤ))) =
            FreeMonoid.lift genD w := by
        intro w
        induction w using FreeMonoid.recOn with
        | one =>
          have h1 : (MonoidAlgebra.single (1 : FreeMonoid (Fin 6)) (1 : ℤ) :
              MonoidAlgebra ℤ (FreeMonoid (Fin 6))) = 1 := rfl
          rw [h1, map_one, map_one, map_one]
        | of_mul a u ihu =>
          have hmul : (MonoidAlgebra.single (FreeMonoid.of a * u) (1 : ℤ) :
              MonoidAlgebra ℤ (FreeMonoid (Fin 6))) =
              MonoidAlgebra.single (FreeMonoid.of a) 1 * MonoidAlgebra.single u 1 := by
            rw [MonoidAlgebra.single_mul_single, mul_one]
          rw [hmul, map_mul, map_mul, ihu, map_mul, FreeMonoid.lift_eval_of]
          congr 1
          have ha : e.symm (MonoidAlgebra.single (FreeMonoid.of a) 1) = FreeAlgebra.ι ℤ a := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact (equivMA_ι a).symm
          rw [ha, FreeAlgebra.lift_ι_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hsmul : MonoidAlgebra.single w (f.coeff w) =
          f.coeff w • MonoidAlgebra.single w (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [hsmul, map_smul, map_smul, hword w, zsmul_eq_mul]
    rw [hlift] at hP0
    have hf0 : f = 0 := by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_zero]
      ext w
      rw [Finsupp.zero_apply]
      let m : ℕ := (FreeMonoid.toList w).length
      have hcoeff0 : (∑ u ∈ f.coeff.support, (f.coeff u : DivD) * FreeMonoid.lift genD u).coeff (m : ℤ) = 0 := by
        rw [hP0]; rfl
      have hsum_coeff : (∑ u ∈ f.coeff.support, (f.coeff u : DivD) * FreeMonoid.lift genD u).coeff (m : ℤ) =
          ∑ u ∈ f.coeff.support, ((f.coeff u : DivD) * FreeMonoid.lift genD u).coeff (m : ℤ) := by
        induction f.coeff.support using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change ((f.coeff a : DivD) * FreeMonoid.lift genD a).coeff (m : ℤ) +
            (∑ x ∈ s, (f.coeff x : DivD) * FreeMonoid.lift genD x).coeff (m : ℤ) = _
          rw [ih]
      rw [hsum_coeff] at hcoeff0
      have hint_mul : ∀ (z : ℤ) (c : FracF) (k : ℤ),
          ((z : DivD) * tlMono c k) = tlMono ((z : FracF) * c) k := by
        intro z c k
        have hadd0 : ∀ a b : FracF,
            tlMono (σ := shiftFrac) a 0 + tlMono b 0 = tlMono (a + b) 0 := by
          intro a b
          apply TwistedLaurent.ext
          intro r
          change (if r = 0 then a else 0) + (if r = 0 then b else 0) = if r = 0 then a + b else 0
          by_cases hr : r = 0 <;> simp [hr]
        have hsub0 : ∀ a b : FracF,
            tlMono (σ := shiftFrac) a 0 - tlMono b 0 = tlMono (a - b) 0 := by
          intro a b
          rw [sub_eq_add_neg, sub_eq_add_neg]
          apply TwistedLaurent.ext
          intro r
          change (if r = 0 then a else 0) + -(if r = 0 then b else 0) = if r = 0 then a + -b else 0
          by_cases hr : r = 0 <;> simp [hr]
        have h1_0 : (1 : DivD) = tlMono (1 : FracF) 0 := rfl
        have hz : (z : DivD) = tlMono (z : FracF) 0 := by
          induction z using Int.induction_on with
          | zero =>
            apply TwistedLaurent.ext
            intro n
            change (0 : FracF) = if n = 0 then (0 : FracF) else 0
            simp
          | succ n ihn =>
            rw [Int.cast_add, Int.cast_one, Int.cast_add, Int.cast_one, ihn, h1_0, hadd0]
          | pred n ihn =>
            rw [Int.cast_sub, Int.cast_one, Int.cast_sub, Int.cast_one, ihn, h1_0, hsub0]
        rw [hz, tlMono_mul_mono, zpowEquiv_zero, zero_add]
      have hpoly_sum :
          ∑ u ∈ f.coeff.support, ((f.coeff u : DivD) * FreeMonoid.lift genD u).coeff (m : ℤ) =
          algebraMap PolyR FracF
            (∑ u ∈ f.coeff.support.filter (fun u => (FreeMonoid.toList u).length = m),
              MvPolynomial.monomial (wordFinsupp (FreeMonoid.toList u)) (f.coeff u : ℚ)) := by
        rw [map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu : FreeMonoid.ofList (FreeMonoid.toList u) = u := rfl
        conv_lhs => rw [← hu, evalWord_eq_mono, hint_mul]
        change (if (m : ℤ) = ((FreeMonoid.toList u).length : ℤ) then
            (f.coeff u : FracF) * algebraMap PolyR FracF (MvPolynomial.monomial (wordFinsupp (FreeMonoid.toList u)) 1)
          else 0) = _
        by_cases hlen : (FreeMonoid.toList u).length = m
        · have heq : (m : ℤ) = ((FreeMonoid.toList u).length : ℤ) := by omega
          rw [if_pos heq, if_pos hlen]
          have h1 : (f.coeff u : FracF) = algebraMap PolyR FracF (MvPolynomial.C (f.coeff u : ℚ)) := by
            simp
          rw [h1, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
        · have hne : (m : ℤ) ≠ ((FreeMonoid.toList u).length : ℤ) := by omega
          rw [if_neg hne, if_neg hlen]
      rw [hpoly_sum] at hcoeff0
      have hpoly0 :
          ∑ u ∈ f.coeff.support.filter (fun u => (FreeMonoid.toList u).length = m),
            MvPolynomial.monomial (wordFinsupp (FreeMonoid.toList u)) (f.coeff u : ℚ) = 0 :=
        IsFractionRing.injective PolyR FracF (by rw [hcoeff0, map_zero])
      have hcoeff_w := congrArg (MvPolynomial.coeff (wordFinsupp (FreeMonoid.toList w))) hpoly0
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff_w
      by_cases hw : w ∈ f.coeff.support
      · have hw_filt : w ∈ f.coeff.support.filter (fun u => (FreeMonoid.toList u).length = m) :=
          Finset.mem_filter.2 ⟨hw, rfl⟩
        rw [Finset.sum_eq_single w] at hcoeff_w
        · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff_w
          exact_mod_cast hcoeff_w
        · intro u hu hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro hfeq
          have hu_len : (FreeMonoid.toList u).length = m := (Finset.mem_filter.1 hu).2
          have hlist := wordFinsupp_inj hu_len hfeq
          exact hne hlist
        · intro hnot; exact absurd hw_filt hnot
      · exact Finsupp.notMem_support_iff.1 hw
    exact e.injective (by rw [map_zero]; exact hf0)
  intro P Q hPQ
  have hsub : evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) (P - Q) = 0 := by
    unfold evalFree6
    rw [map_sub]
    exact sub_eq_zero.2 hPQ
  exact sub_eq_zero.1 (hker (P - Q) hsub)

private theorem freeAlgebra_left_lin_indep {U V W : FreeAlgebra ℤ (Fin 6)}
    (h : FreeAlgebra.ι ℤ 0 * U + FreeAlgebra.ι ℤ 1 * V + FreeAlgebra.ι ℤ 2 * W = 0) :
    U = 0 ∧ V = 0 ∧ W = 0 := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := Fin 6)
  have he := congrArg e h
  simp only [map_add, map_mul, map_zero] at he
  rw [show e (FreeAlgebra.ι ℤ 0) = MonoidAlgebra.single (FreeMonoid.of (0 : Fin 6)) 1 from equivMA_ι 0,
      show e (FreeAlgebra.ι ℤ 1) = MonoidAlgebra.single (FreeMonoid.of (1 : Fin 6)) 1 from equivMA_ι 1,
      show e (FreeAlgebra.ι ℤ 2) = MonoidAlgebra.single (FreeMonoid.of (2 : Fin 6)) 1 from equivMA_ι 2] at he
  have hmul_inj : ∀ {x y : Fin 6} {u v : FreeMonoid (Fin 6)},
      FreeMonoid.of x * u = FreeMonoid.of y * v → x = y ∧ u = v := by
    intro x y u v h
    have hl := congrArg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hl
    exact ⟨hl.1, FreeMonoid.toList.injective hl.2⟩
  have hcoeff' : ∀ (a : Fin 6) (f : MonoidAlgebra ℤ (FreeMonoid (Fin 6))) (b : Fin 6)
      (w : FreeMonoid (Fin 6)),
      (MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ) * f).coeff (FreeMonoid.of b * w) =
        if a = b then f.coeff w else 0 := by
    intro a f b w
    classical
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    unfold Finsupp.sum
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      by_cases hw : w ∈ f.coeff.support
      · rw [Finset.sum_eq_single w]
        · simp
        · intro u _ hu
          have hne : FreeMonoid.of a * u ≠ FreeMonoid.of a * w := fun h => hu (hmul_inj h).2
          simp [hne]
        · intro hnot; exact absurd hw hnot
      · rw [Finsupp.notMem_support_iff.1 hw]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne : FreeMonoid.of a * u ≠ FreeMonoid.of a * w := fun h => hw ((hmul_inj h).2 ▸ hu)
        simp [hne]
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : FreeMonoid.of a * u ≠ FreeMonoid.of b * w := fun h => hab (hmul_inj h).1
      simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · apply e.injective
    rw [map_zero]
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_zero]
    ext w
    have h0 := congrArg (fun x : MonoidAlgebra ℤ (FreeMonoid (Fin 6)) => x.coeff (FreeMonoid.of 0 * w)) he
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, hcoeff'] at h0
    simpa using h0
  · apply e.injective
    rw [map_zero]
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_zero]
    ext w
    have h0 := congrArg (fun x : MonoidAlgebra ℤ (FreeMonoid (Fin 6)) => x.coeff (FreeMonoid.of 1 * w)) he
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, hcoeff'] at h0
    simpa using h0
  · apply e.injective
    rw [map_zero]
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_zero]
    ext w
    have h0 := congrArg (fun x : MonoidAlgebra ℤ (FreeMonoid (Fin 6)) => x.coeff (FreeMonoid.of 2 * w)) he
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, hcoeff'] at h0
    simpa using h0

private theorem part2a :
    ¬ ∃ U V W : FreeAlgebra ℤ (Fin 6),
      (¬ (U = 0 ∧ V = 0 ∧ W = 0)) ∧
      (∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
        DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂ →
        let u := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ U
        let v := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ V
        let w := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ W
        (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0) := by
  rintro ⟨U, V, W, hne, hprop⟩
  have hinj := evalFree6_genD_injective
  have hdef : evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) U ≠ 0 ∨
      evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) V ≠ 0 ∨
      evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5) W ≠ 0 := by
    by_contra hall
    push Not at hall
    have hU : U = 0 := hinj (by rw [hall.1, evalFree6, map_zero])
    have hV : V = 0 := hinj (by rw [hall.2.1, evalFree6, map_zero])
    have hW : W = 0 := hinj (by rw [hall.2.2, evalFree6, map_zero])
    exact hne ⟨hU, hV, hW⟩
  have hinc := (hprop DivD (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5)
    distinctProjPoints_genD hdef).1
  have hcomb : evalFree6 (genD 0) (genD 1) (genD 2) (genD 3) (genD 4) (genD 5)
      (FreeAlgebra.ι ℤ 0 * U + FreeAlgebra.ι ℤ 1 * V + FreeAlgebra.ι ℤ 2 * W) = 0 := by
    unfold evalFree6
    simp only [map_add, map_mul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    exact hinc
  have hfree : FreeAlgebra.ι ℤ 0 * U + FreeAlgebra.ι ℤ 1 * V + FreeAlgebra.ι ℤ 2 * W = 0 :=
    hinj (by rw [hcomb, evalFree6, map_zero])
  exact hne (freeAlgebra_left_lin_indep hfree)

private theorem part2b :
    ¬ ∃ U V W : FreeAlgebra ℤ (Fin 6),
      (∃ (K₀ : Type) (_ : DivisionRing K₀) (a₁ b₁ c₁ a₂ b₂ c₂ : K₀),
        DistinctProjPoints a₁ b₁ c₁ a₂ b₂ c₂ ∧
        (evalFree6 a₁ b₁ c₁ a₂ b₂ c₂ U ≠ 0 ∨
         evalFree6 a₁ b₁ c₁ a₂ b₂ c₂ V ≠ 0 ∨
         evalFree6 a₁ b₁ c₁ a₂ b₂ c₂ W ≠ 0)) ∧
      (∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
        DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂ →
        let u := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ U
        let v := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ V
        let w := evalFree6 x₁ y₁ z₁ x₂ y₂ z₂ W
        (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0) := by
  rintro ⟨U, V, W, ⟨K₀, instK₀, a₁, b₁, c₁, a₂, b₂, c₂, _, hdef0⟩, hprop⟩
  let _ : DivisionRing K₀ := instK₀
  have hne : ¬ (U = 0 ∧ V = 0 ∧ W = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    simp [evalFree6] at hdef0
  exact part2a ⟨U, V, W, hne, hprop⟩

private theorem part2c :
    ∃ (D : Type) (_ : DivisionRing D) (x₁ y₁ z₁ x₂ y₂ z₂ : D),
      DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂ ∧
      Function.Injective (evalFree6 x₁ y₁ z₁ x₂ y₂ z₂) :=
  ⟨DivD, inferInstance, genD 0, genD 1, genD 2, genD 3, genD 4, genD 5,
    distinctProjPoints_genD, evalFree6_genD_injective⟩

/-! ### Part 4: Complete projective line existence/uniqueness and field cross-product -/

private theorem line_of_x1_ne_zero {K : Type} [DivisionRing K]
    {x₁ y₁ z₁ x₂ y₂ z₂ : K} (hx₁ : x₁ ≠ 0)
    (hdist : DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂) :
    ∃ u v w : K,
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      (x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0) ∧
      (∀ u' v' w' : K,
        x₁ * u' + y₁ * v' + z₁ * w' = 0 →
        x₂ * u' + y₂ * v' + z₂ * w' = 0 →
        ∃ c : K, u' = u * c ∧ v' = v * c ∧ w' = w * c) := by
  let q : K := x₂ * x₁⁻¹
  let y₂' : K := y₂ - q * y₁
  let z₂' : K := z₂ - q * z₁
  have hqx : q * x₁ = x₂ := by simp [q, mul_assoc, inv_mul_cancel₀ hx₁]
  have hyz_ne : y₂' ≠ 0 ∨ z₂' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdist.2.2
    refine ⟨q, hqx.symm, ?_, ?_⟩
    · exact sub_eq_zero.1 hall.1
    · exact sub_eq_zero.1 hall.2
  have helim : ∀ u' v' w' : K,
      x₁ * u' + y₁ * v' + z₁ * w' = 0 →
      x₂ * u' + y₂ * v' + z₂ * w' = 0 →
      y₂' * v' + z₂' * w' = 0 := by
    intro u' v' w' h1 h2
    have hq1 := congrArg (q * ·) h1
    simp only [mul_add, mul_zero, ← mul_assoc, hqx] at hq1
    have hsub : (x₂ * u' + y₂ * v' + z₂ * w') - (x₂ * u' + q * y₁ * v' + q * z₁ * w') = 0 := by
      rw [h2, hq1, sub_self]
    simp only [y₂', z₂', sub_mul] at hsub ⊢
    linear_combination (norm := abel) hsub
  by_cases hy₂' : y₂' ≠ 0
  · let w : K := 1
    let v : K := -(y₂'⁻¹ * z₂')
    let u : K := -(x₁⁻¹ * (y₁ * v + z₁))
    have h1 : x₁ * u + y₁ * v + z₁ * w = 0 := by
      simp [u, w, ← mul_assoc, mul_inv_cancel₀ hx₁]
    have h2' : y₂' * v + z₂' * w = 0 := by
      simp [v, w, ← mul_assoc, mul_inv_cancel₀ hy₂']
    have h2 : x₂ * u + y₂ * v + z₂ * w = 0 := by
      have hq1 := congrArg (q * ·) h1
      simp only [mul_add, mul_zero, ← mul_assoc, hqx] at hq1
      have hsum : (y₂' * v + z₂' * w) + (x₂ * u + q * y₁ * v + q * z₁ * w) = 0 := by
        rw [h2', hq1, add_zero]
      simp only [y₂', z₂', sub_mul] at hsum
      linear_combination (norm := abel) hsum
    refine ⟨u, v, w, Or.inr (Or.inr one_ne_zero), ⟨h1, h2⟩, ?_⟩
    intro u' v' w' h1' h2'
    have he := helim u' v' w' h1' h2'
    have hv' : v' = v * w' := by
      have := congrArg (y₂'⁻¹ * ·) he
      simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ hy₂', one_mul] at this
      have : v' = -(y₂'⁻¹ * z₂' * w') := eq_neg_of_add_eq_zero_left this
      simp [v, this, mul_assoc]
    have hu' : u' = u * w' := by
      have := congrArg (x₁⁻¹ * ·) h1'
      simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ hx₁, one_mul] at this
      have hlin : u' + x₁⁻¹ * (y₁ * v' + z₁ * w') = 0 := by
        simp only [mul_add, ← mul_assoc]
        linear_combination (norm := abel) this
      have hu0 : u' = -(x₁⁻¹ * (y₁ * v' + z₁ * w')) := eq_neg_of_add_eq_zero_left hlin
      rw [hu0, hv']
      simp only [u, neg_mul, mul_add, add_mul, mul_assoc]
    exact ⟨w', hu', hv', (one_mul w').symm⟩
  · push Not at hy₂'
    have hz₂' : z₂' ≠ 0 := hyz_ne.resolve_left (not_not.2 hy₂')
    let w : K := 0
    let v : K := 1
    let u : K := -(x₁⁻¹ * y₁)
    have h1 : x₁ * u + y₁ * v + z₁ * w = 0 := by
      simp [u, v, w, ← mul_assoc, mul_inv_cancel₀ hx₁]
    have h2 : x₂ * u + y₂ * v + z₂ * w = 0 := by
      have hy2eq : y₂ = q * y₁ := sub_eq_zero.1 hy₂'
      have hq1 := congrArg (q * ·) h1
      simp only [mul_add, mul_zero, ← mul_assoc, hqx, w] at hq1
      simpa [v, w, hy2eq] using hq1
    refine ⟨u, v, w, Or.inr (Or.inl one_ne_zero), ⟨h1, h2⟩, ?_⟩
    intro u' v' w' h1' h2'
    have he := helim u' v' w' h1' h2'
    rw [hy₂', zero_mul, zero_add] at he
    have hw' : w' = 0 := (mul_eq_zero.1 he).resolve_left hz₂'
    have hu' : u' = u * v' := by
      rw [hw', mul_zero, add_zero] at h1'
      have := congrArg (x₁⁻¹ * ·) h1'
      simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ hx₁, one_mul] at this
      have : u' = -(x₁⁻¹ * y₁ * v') := eq_neg_of_add_eq_zero_left this
      simp [u, this]
    exact ⟨v', hu', (one_mul v').symm, by simp [w, hw']⟩

private theorem part3a :
    ∀ (K : Type) [DivisionRing K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
      DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂ →
      ∃ u v w : K,
        (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
        (x₁ * u + y₁ * v + z₁ * w = 0 ∧ x₂ * u + y₂ * v + z₂ * w = 0) ∧
        (∀ u' v' w' : K,
          x₁ * u' + y₁ * v' + z₁ * w' = 0 →
          x₂ * u' + y₂ * v' + z₂ * w' = 0 →
          ∃ c : K, u' = u * c ∧ v' = v * c ∧ w' = w * c) := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hdist
  rcases hdist.1 with hx₁ | hy₁ | hz₁
  · exact line_of_x1_ne_zero hx₁ hdist
  · have hdist' : DistinctProjPoints y₁ z₁ x₁ y₂ z₂ x₂ := by
      refine ⟨Or.inl hy₁, ?_, ?_⟩
      · rcases hdist.2.1 with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro ⟨c, h1, h2, h3⟩
        exact hdist.2.2 ⟨c, h3, h1, h2⟩
    obtain ⟨v, w, u, hne, ⟨h1, h2⟩, huniq⟩ := line_of_x1_ne_zero hy₁ hdist'
    refine ⟨u, v, w, ?_, ⟨?_, ?_⟩, ?_⟩
    · rcases hne with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · linear_combination (norm := abel) h1
    · linear_combination (norm := abel) h2
    · intro u' v' w' h1' h2'
      obtain ⟨c, hv', hw', hu'⟩ := huniq v' w' u'
        (by linear_combination (norm := abel) h1')
        (by linear_combination (norm := abel) h2')
      exact ⟨c, hu', hv', hw'⟩
  · have hdist' : DistinctProjPoints z₁ x₁ y₁ z₂ x₂ y₂ := by
      refine ⟨Or.inl hz₁, ?_, ?_⟩
      · rcases hdist.2.1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rintro ⟨c, h1, h2, h3⟩
        exact hdist.2.2 ⟨c, h2, h3, h1⟩
    obtain ⟨w, u, v, hne, ⟨h1, h2⟩, huniq⟩ := line_of_x1_ne_zero hz₁ hdist'
    refine ⟨u, v, w, ?_, ⟨?_, ?_⟩, ?_⟩
    · rcases hne with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · linear_combination (norm := abel) h1
    · linear_combination (norm := abel) h2
    · intro u' v' w' h1' h2'
      obtain ⟨c, hw', hu', hv'⟩ := huniq w' u' v'
        (by linear_combination (norm := abel) h1')
        (by linear_combination (norm := abel) h2')
      exact ⟨c, hu', hv', hw'⟩

private theorem part3b :
    ∀ (K : Type) [Field K] (x₁ y₁ z₁ x₂ y₂ z₂ : K),
      DistinctProjPoints x₁ y₁ z₁ x₂ y₂ z₂ →
      let u := y₁ * z₂ - z₁ * y₂
      let v := z₁ * x₂ - x₁ * z₂
      let w := x₁ * y₂ - y₁ * x₂
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      x₁ * u + y₁ * v + z₁ * w = 0 ∧
      x₂ * u + y₂ * v + z₂ * w = 0 := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hdist u v w
  refine ⟨?_, by dsimp [u, v, w]; ring, by dsimp [u, v, w]; ring⟩
  by_contra hall
  push Not at hall
  rcases hall with ⟨hu, hv, hw⟩
  dsimp only [u, v, w] at hu hv hw
  apply hdist.2.2
  rcases hdist.1 with hx₁ | hy₁ | hz₁
  · refine ⟨x₂ * x₁⁻¹, ?_, ?_, ?_⟩
    · field_simp [hx₁]
    · field_simp [hx₁]; linear_combination hw
    · field_simp [hx₁]; linear_combination -hv
  · refine ⟨y₂ * y₁⁻¹, ?_, ?_, ?_⟩
    · field_simp [hy₁]; linear_combination -hw
    · field_simp [hy₁]
    · field_simp [hy₁]; linear_combination hu
  · refine ⟨z₂ * z₁⁻¹, ?_, ?_, ?_⟩
    · field_simp [hz₁]; linear_combination hv
    · field_simp [hz₁]; linear_combination -hu
    · field_simp [hz₁]

end OMA.S_mo_471711_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_471711_c2.main :=
  ⟨OMA.S_mo_471711_c2.Proof.part1,
   ⟨OMA.S_mo_471711_c2.Proof.part2a,
    OMA.S_mo_471711_c2.Proof.part2b,
    OMA.S_mo_471711_c2.Proof.part2c⟩,
   ⟨OMA.S_mo_471711_c2.Proof.part3a,
    OMA.S_mo_471711_c2.Proof.part3b⟩⟩
