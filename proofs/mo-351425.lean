import OMAStatements.S_mo_351425
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_351425_Proof

open OMA.S_mo_351425

private lemma frobGL_apply_val {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (frobGL R p s n A).1 i j = (A.1 i j) ^ (p ^ s) := by
  change (iterateFrobenius R p s) (A.1 i j) = (A.1 i j) ^ (p ^ s)
  exact iterateFrobenius_def p s (A.1 i j)

private lemma frobGL_mapGL {R S : Type} [CommRing R] [CommRing S]
    (p : ℕ) [Fact p.Prime] [CharP R p] [CharP S p] (φ : R →+* S) (s n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    frobGL S p s n (mapGL φ n A) = mapGL φ n (frobGL R p s n A) := by
  ext i j
  change iterateFrobenius S p s (φ (A.1 i j)) = φ (iterateFrobenius R p s (A.1 i j))
  rw [iterateFrobenius_def, iterateFrobenius_def, map_pow]

private lemma gl1_comm {R : Type} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 1) R) : A * B = B * A := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma gl1_pow_val {R : Type} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 1) R) (k : ℕ) :
    (A ^ k).1 0 0 = (A.1 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    exact congrArg (· * A.1 0 0) ih

private lemma frobGL_one_eq_pow {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : ℕ) (A : Matrix.GeneralLinearGroup (Fin 1) R) :
    frobGL R p s 1 A = A ^ (p ^ s) := by
  ext i j
  fin_cases i
  fin_cases j
  change (frobGL R p s 1 A).1 0 0 = (A ^ (p ^ s)).1 0 0
  rw [frobGL_apply_val, gl1_pow_val]

private lemma part1a (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (ι : Type) (s n : ℕ) (g g₁ g₂ : ι → ι → Matrix.GeneralLinearGroup (Fin n) R) :
    (IsCocycle g → IsCocycle (fun i j => frobGL R p s n (g i j))) ∧
    (Cohomologous g₁ g₂ →
      Cohomologous (fun i j => frobGL R p s n (g₁ i j))
        (fun i j => frobGL R p s n (g₂ i j))) := by
  constructor
  · intro hg i j k
    rw [← map_mul, hg i j k]
  · rintro ⟨h, hh⟩
    refine ⟨fun i => frobGL R p s n (h i), fun i j => ?_⟩
    dsimp only
    rw [hh i j, map_mul, map_mul, map_inv]

private lemma part1b (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (ι : Type) (s : ℕ) (g : ι → ι → Matrix.GeneralLinearGroup (Fin 1) R) :
    Cohomologous g (fun i j => frobGL R p s 1 (g i j)) ↔
      IsTrivialCocycle (fun i j => (g i j) ^ (p ^ s - 1)) := by
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (Fact.out : p.Prime).pos
  have hpow : ∀ A : Matrix.GeneralLinearGroup (Fin 1) R,
      frobGL R p s 1 A = A ^ (p ^ s - 1) * A := by
    intro A
    rw [frobGL_one_eq_pow, ← pow_succ, Nat.sub_add_cancel hps]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun i j => ?_⟩
    have h1 := hh i j
    dsimp only at h1 ⊢
    rw [hpow] at h1
    have h2 : (g i j) ^ (p ^ s - 1) * g i j = h i * (h j)⁻¹ * g i j := by
      rw [h1, mul_assoc, gl1_comm (g i j) (h j)⁻¹, ← mul_assoc]
    exact mul_right_cancel h2
  · rintro ⟨h, hh⟩
    refine ⟨h, fun i j => ?_⟩
    have h1 := hh i j
    dsimp only at h1 ⊢
    rw [hpow, h1, mul_assoc, gl1_comm (h j)⁻¹ (g i j), ← mul_assoc]

private lemma part2a (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CharP R p]
    [CommRing S] [CharP S p] (φ : R →+* S) (ι : Type) (s n : ℕ)
    (g : ι → ι → Matrix.GeneralLinearGroup (Fin n) R)
    (h : ι → Matrix.GeneralLinearGroup (Fin n) R)
    (hg : IsCocycle g)
    (hh : ∀ i j : ι, frobGL R p s n (g i j) = h i * g i j * (h j)⁻¹) :
    (∀ (i j : ι) (Ai : Matrix.GeneralLinearGroup (Fin n) S),
      frobGL S p s n Ai = mapGL φ n (h i) * Ai →
      frobGL S p s n ((mapGL φ n (g i j))⁻¹ * Ai) =
        mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * Ai)) ∧
    ((∃ (i₀ : ι) (A₀ : Matrix.GeneralLinearGroup (Fin n) S),
        frobGL S p s n A₀ = mapGL φ n (h i₀) * A₀) →
      ∃ A : ι → Matrix.GeneralLinearGroup (Fin n) S,
        (∀ i j : ι, mapGL φ n (g i j) = A i * (A j)⁻¹) ∧
        (∀ j : ι, frobGL S p s n (A j) = mapGL φ n (h j) * A j)) := by
  have hstep : ∀ (i j : ι) (Ai : Matrix.GeneralLinearGroup (Fin n) S),
      frobGL S p s n Ai = mapGL φ n (h i) * Ai →
      frobGL S p s n ((mapGL φ n (g i j))⁻¹ * Ai) =
        mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * Ai) := by
    intro i j Ai hAi
    rw [map_mul, map_inv, frobGL_mapGL p φ s n (g i j), hh i j, hAi]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
    simp only [← mul_assoc (mapGL φ n (h i))⁻¹, inv_mul_cancel, one_mul]
  refine ⟨hstep, ?_⟩
  rintro ⟨i₀, A₀, hA₀⟩
  refine ⟨fun j => (mapGL φ n (g i₀ j))⁻¹ * A₀, ?_, fun j => hstep i₀ j A₀ hA₀⟩
  intro i j
  have hcoc : (g i₀ i)⁻¹ * g i₀ j = g i j := by
    rw [← hg i₀ i j, inv_mul_cancel_left]
  calc
    mapGL φ n (g i j) = mapGL φ n ((g i₀ i)⁻¹ * g i₀ j) := by rw [hcoc]
    _ = (mapGL φ n (g i₀ i))⁻¹ * mapGL φ n (g i₀ j) := by rw [map_mul, map_inv]
    _ = ((mapGL φ n (g i₀ i))⁻¹ * A₀) * ((mapGL φ n (g i₀ j))⁻¹ * A₀)⁻¹ := by
      simp [mul_assoc]

private lemma part2b (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S] [CharP S p]
    (s n : ℕ) (hs : 0 < s) (h A B : Matrix.GeneralLinearGroup (Fin n) S)
    (hA : frobGL S p s n A = h * A) (hB : frobGL S p s n B = h * B) :
    frobGL S p s n (A⁻¹ * B) = A⁻¹ * B ∧
    (∀ i j : Fin n, (A⁻¹ * B).1 i j ∈ frobFixSet S p s) ∧
    (frobFixSet S p s).Finite ∧ Set.ncard (frobFixSet S p s) ≤ p ^ s := by
  classical
  have hfix : frobGL S p s n (A⁻¹ * B) = A⁻¹ * B := by
    rw [map_mul, map_inv, hA, hB]
    simp [mul_assoc]
  have hentry : ∀ i j : Fin n, (A⁻¹ * B).1 i j ∈ frobFixSet S p s := by
    intro i j
    change ((A⁻¹ * B).1 i j) ^ (p ^ s) = (A⁻¹ * B).1 i j
    rw [← frobGL_apply_val p s n (A⁻¹ * B) i j, hfix]
  let P : Polynomial S := Polynomial.X ^ (p ^ s) - Polynomial.X
  have hp2 : 2 ≤ p ^ s := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc
      2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hs
  have hdeg : P.natDegree = p ^ s := by
    have hlt : (Polynomial.X : Polynomial S).natDegree < (Polynomial.X ^ (p ^ s) : Polynomial S).natDegree := by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : frobFixSet S p s ⊆ (P.roots.toFinset : Set S) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hx
  have hfin : (frobFixSet S p s).Finite := (P.roots.toFinset.finite_toSet).subset hsub
  have hcard : Set.ncard (frobFixSet S p s) ≤ p ^ s := by
    calc
      Set.ncard (frobFixSet S p s) ≤ Set.ncard (P.roots.toFinset : Set S) :=
        Set.ncard_le_ncard hsub P.roots.toFinset.finite_toSet
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ s := hdeg
  exact ⟨hfix, hentry, hfin, hcard⟩

private lemma part2c (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (s : ℕ) (hs : 0 < s) (a : Rˣ) :
    Polynomial.derivative
      (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X) =
      - Polynomial.C (a : R) ∧
    IsUnit (Polynomial.derivative
      (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X)) := by
  have hps0 : ((p ^ s : ℕ) : R) = 0 := by
    have hdvd : p ∣ p ^ s := dvd_pow_self p (Nat.ne_of_gt hs)
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul]
  have hderiv : Polynomial.derivative
      (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X) =
      - Polynomial.C (a : R) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, hps0, Polynomial.C_0, zero_mul, zero_sub]
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  exact (a.isUnit.map Polynomial.C).neg

private lemma pow_prime_pow_mul {K : Type} [CommRing K] {p d : ℕ} {x : K}
    (hx : x ^ (p ^ d) = x) (k : ℕ) (hk : 0 < k) :
    x ^ (p ^ (d * k)) = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

private lemma exists_frob_period {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] (x : K) :
    ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x := by
  let L : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) ({x} : Set K)
  have hfin : Module.Finite (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  haveI : Finite L := Module.finite_of_finite (ZMod p)
  letI : Fintype L := Fintype.ofFinite L
  let d := Module.finrank (ZMod p) L
  have hd_pos : 0 < d := Module.finrank_pos
  have hcard : Fintype.card L = p ^ d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
    rw [ZMod.card p] at h1
    exact h1
  let y : L := ⟨x, IntermediateField.subset_adjoin (ZMod p) {x} (Set.mem_singleton x)⟩
  have hy : y ^ (Fintype.card L) = y := FiniteField.pow_card y
  rw [hcard] at hy
  refine ⟨d, hd_pos, ?_⟩
  have hval := congrArg Subtype.val hy
  simpa [y] using hval

private lemma part3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (G : Type) [Group G] [Finite G] (n : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ s : ℕ, 0 < s ∧ ∀ g : G, frobGL K p s n (ρ g) = ρ g := by
  letI : Fintype G := Fintype.ofFinite G
  choose d hd_pos hd_fix using fun (t : G × Fin n × Fin n) =>
    exists_frob_period (p := p) ((ρ t.1).1 t.2.1 t.2.2)
  let s : ℕ := ∏ t : G × Fin n × Fin n, d t
  have hs_pos : 0 < s := Finset.prod_pos (fun t _ => hd_pos t)
  refine ⟨s, hs_pos, fun g => ?_⟩
  ext i j
  rw [frobGL_apply_val]
  let t : G × Fin n × Fin n := (g, i, j)
  have hdvd : d t ∣ s := Finset.dvd_prod_of_mem d (Finset.mem_univ t)
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', mul_zero] at hk
    omega
  rw [hk]
  exact pow_prime_pow_mul (hd_fix t) k hk_pos

private lemma part4a (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (ι : Type) (s n : ℕ) (g : ι → ι → Matrix.GeneralLinearGroup (Fin n) R)
    (hcoh : Cohomologous g (fun i j => frobGL R p s n (g i j))) :
    ∃ d : ι → Rˣ, ∀ i j : ι,
      (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) = d i * (d j)⁻¹ := by
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (Fact.out : p.Prime).pos
  have hdet_frob : ∀ A : Matrix.GeneralLinearGroup (Fin n) R,
      Matrix.GeneralLinearGroup.det (frobGL R p s n A) =
        (Matrix.GeneralLinearGroup.det A) ^ (p ^ s) := by
    intro A
    ext
    change Matrix.det ((iterateFrobenius R p s).mapMatrix A.1) = (Matrix.det A.1) ^ (p ^ s)
    rw [← RingHom.map_det, iterateFrobenius_def]
  rcases hcoh with ⟨h, hh⟩
  refine ⟨fun i => Matrix.GeneralLinearGroup.det (h i), fun i j => ?_⟩
  have h1 := congrArg Matrix.GeneralLinearGroup.det (hh i j)
  rw [hdet_frob, map_mul, map_mul, map_inv] at h1
  have hpow : (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s) =
      (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) *
        Matrix.GeneralLinearGroup.det (g i j) := by
    rw [← pow_succ, Nat.sub_add_cancel hps]
  rw [hpow] at h1
  have h2 : (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) *
        Matrix.GeneralLinearGroup.det (g i j) =
      Matrix.GeneralLinearGroup.det (h i) * (Matrix.GeneralLinearGroup.det (h j))⁻¹ *
        Matrix.GeneralLinearGroup.det (g i j) := by
    rw [h1, mul_assoc, mul_comm (Matrix.GeneralLinearGroup.det (g i j)) _, ← mul_assoc]
  exact mul_right_cancel h2

private lemma part4b (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) :
    (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ s) ≠ Polynomial.X := by
  intro h
  have hdeg := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
  have hp2 : 2 ≤ p ^ s := by
    calc
      2 ≤ p ^ 1 := by simpa using (Fact.out : p.Prime).two_le
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hs
  omega

end OMA.S_mo_351425_Proof

theorem OMA.solution : type_of% @OMA.S_mo_351425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro p _ R _ _ ι s n g g₁ g₂
    exact OMA.S_mo_351425_Proof.part1a p R ι s n g g₁ g₂
  · intro p _ R _ _ ι s g
    exact OMA.S_mo_351425_Proof.part1b p R ι s g
  · intro p _ R S _ _ _ _ φ ι s n g h hg hh
    exact OMA.S_mo_351425_Proof.part2a p R S φ ι s n g h hg hh
  · intro p _ S _ _ _ s n hs h A B hA hB
    exact OMA.S_mo_351425_Proof.part2b p S s n hs h A B hA hB
  · intro p _ R _ _ s hs a
    exact OMA.S_mo_351425_Proof.part2c p R s hs a
  · intro p _ K _ _ _ _ G _ _ n ρ
    exact OMA.S_mo_351425_Proof.part3 p K G n ρ
  · intro p _ R _ _ ι s n g hcoh
    exact OMA.S_mo_351425_Proof.part4a p R ι s n g hcoh
  · intro p _ s hs
    exact OMA.S_mo_351425_Proof.part4b p s hs
