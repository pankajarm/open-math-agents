import OMAStatements.S_mo_484430
import Mathlib

open Polynomial

namespace W279

def Good {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommRing T]
    (e : (ι → ℤ) ≃ₗ[ℤ] T) (A : Matrix ι ι ℤ) (t : T) : Prop :=
  ∀ v, e (A.mulVec v) = t * e v

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommRing T] {e : (ι → ℤ) ≃ₗ[ℤ] T}

lemma good_one : Good e 1 1 := by intro v; simp

lemma good_add {A B : Matrix ι ι ℤ} {s t : T} (hA : Good e A s) (hB : Good e B t) :
    Good e (A + B) (s + t) := by
  intro v; rw [Matrix.add_mulVec, map_add, hA, hB, add_mul]

lemma good_sub {A B : Matrix ι ι ℤ} {s t : T} (hA : Good e A s) (hB : Good e B t) :
    Good e (A - B) (s - t) := by
  intro v; rw [Matrix.sub_mulVec, map_sub, hA, hB, sub_mul]

lemma good_mul {A B : Matrix ι ι ℤ} {s t : T} (hA : Good e A s) (hB : Good e B t) :
    Good e (A * B) (s * t) := by
  intro v; rw [← Matrix.mulVec_mulVec, hA, hB, mul_assoc]

lemma good_pow {A : Matrix ι ι ℤ} {s : T} (hA : Good e A s) (k : ℕ) :
    Good e (A ^ k) (s ^ k) := by
  induction k with
  | zero => simpa using (good_one (e := e))
  | succ k ih => rw [pow_succ, pow_succ]; exact good_mul ih hA

lemma good_smul {A : Matrix ι ι ℤ} {s : T} (hA : Good e A s) (c : ℤ) :
    Good e (c • A) (c • s) := by
  intro v; rw [Matrix.smul_mulVec, map_smul, hA, smul_mul_assoc]

lemma good_sum {α : Type*} (S : Finset α) (A : α → Matrix ι ι ℤ) (s : α → T)
    (h : ∀ a ∈ S, Good e (A a) (s a)) : Good e (∑ a ∈ S, A a) (∑ a ∈ S, s a) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro v; simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self _ _))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
end

lemma key {ι : Type*} [Fintype ι] [DecidableEq ι] (g f : ℤ[X])
    (e : (ι → ℤ) ≃ₗ[ℤ] (ℤ[X] ⧸ Ideal.span {g})) (A : Matrix ι ι ℤ) (t : ℤ[X] ⧸ Ideal.span {g})
    (hA : Good e A t) (ht : Ideal.span {t} = Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) f}) :
    Nonempty (((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) ≃+
      (ℤ[X] ⧸ (Ideal.span {g} ⊔ Ideal.span {f}))) := by
  have h1 : (LinearMap.range A.mulVecLin).map (e : (ι → ℤ) →ₗ[ℤ] (ℤ[X] ⧸ Ideal.span {g})) =
      (Ideal.span {t}).restrictScalars ℤ := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨e v, by rw [Matrix.mulVecLin_apply]; simp [hA v, mul_comm]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨A.mulVec (e.symm a), ⟨e.symm a, rfl⟩, ?_⟩
      simp [hA (e.symm a), mul_comm]
  let E1 := Submodule.Quotient.equiv _ _ e h1
  let E3 := Submodule.Quotient.restrictScalarsEquiv ℤ (Ideal.span {t})
  have hmap : Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) f} =
      (Ideal.span {f}).map (Ideal.Quotient.mk (Ideal.span {g})) := by
    rw [Ideal.map_span, Set.image_singleton]
  let E4 := Ideal.quotEquivOfEq (ht.trans hmap)
  let E5 := DoubleQuot.quotQuotEquivQuotSup (Ideal.span {g}) (Ideal.span {f})
  exact ⟨E1.toAddEquiv.trans (E3.toAddEquiv.trans (E4.toAddEquiv.trans E5.toAddEquiv))⟩


open OMA.S_mo_484430 in
lemma sideT (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrn : 2 * r < n)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel (laplacian n S) ≃+
      (ℤ[X] ⧸ (Ideal.span {(X ^ n - 1 : ℤ[X])} ⊔ Ideal.span {jumpPolynomial r S}))) := by
  have hn : n ≠ 0 := by omega
  set g : ℤ[X] := X ^ n - 1 with hgdef
  have hg : g.Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hn
  have hdeg : g.natDegree = n := by simpa using natDegree_X_pow_sub_C (n := n) (r := (1:ℤ))
  let b := (AdjoinRoot.powerBasis' hg).basis.reindex (finCongr hdeg)
  set ρ := AdjoinRoot.root g with hρdef
  have hb : ∀ i, b i = ρ ^ (i : ℕ) := by
    intro i; simp [b, ρ]; rfl
  let e := b.equivFun.symm
  have hρn : ρ ^ n = 1 := by
    have : AdjoinRoot.mk g (X ^ n - 1) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at this
    exact this
  have hρmod : ∀ m, ρ ^ (m % n) = ρ ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hρn, one_pow, one_mul]
  have hshift : Good e (shift n) ρ := by
    have : (e : (Fin n → ℤ) →ₗ[ℤ] AdjoinRoot g) ∘ₗ (shift n).mulVecLin =
        (LinearMap.mulLeft ℤ ρ) ∘ₗ (e : (Fin n → ℤ) →ₗ[ℤ] AdjoinRoot g) := by
      ext j
      simp [e, Module.Basis.equivFun_symm_apply, hb, shift]
      rw [Finset.sum_eq_single ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩]
      · rw [if_pos rfl, Finset.sum_eq_single j]
        · rw [hρmod]; simp; ring
        · intro b _ hb; simp [hb]
        · simp
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
      · simp
    intro v; exact LinearMap.congr_fun this v
  set tT : AdjoinRoot g := (2 * (S.card : ℤ)) • 1 - ∑ j ∈ S, (ρ ^ j + ρ ^ (n - j)) with htT
  have hL : Good e (laplacian n S) tT :=
    good_sub (good_smul good_one _) (good_sum _ _ _ fun j _ =>
      good_add (good_pow hshift j) (good_pow hshift (n - j)))
  have hterm : ∀ j ∈ S, ρ ^ r * (ρ ^ j + ρ ^ (n - j)) = ρ ^ (r + j) + ρ ^ (r - j) := by
    intro j hj
    have h1 := hS j hj
    rw [mul_add, ← pow_add, ← pow_add]
    congr 1
    rw [show r + (n - j) = (r - j) + n by omega, pow_add, hρn, mul_one]
  have hp : AdjoinRoot.mk g (jumpPolynomial r S) = -(ρ ^ r * tT) := by
    rw [htT, mul_sub, Finset.mul_sum, Finset.sum_congr rfl hterm]
    have h2 : AdjoinRoot.mk g 2 = 2 := map_ofNat _ 2
    simp [jumpPolynomial, ρ, h2]
    ring
  have hI : Ideal.span {tT} = Ideal.span {AdjoinRoot.mk g (jumpPolynomial r S)} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨-(ρ ^ (n - r)), ?_⟩
      rw [hp]
      have : ρ ^ (n - r) * ρ ^ r = 1 := by
        rw [← pow_add, show n - r + r = n by omega, hρn]
      linear_combination (-tT) * this
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨-(ρ ^ r), by rw [hp]; ring⟩
  exact key g (jumpPolynomial r S) e (laplacian n S) tT hL hI

open OMA.S_mo_484430 in
lemma sideR (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel ((recurrenceMatrix r S) ^ n - 1) ≃+
      (ℤ[X] ⧸ (Ideal.span {jumpPolynomial r S} ⊔ Ideal.span {(X ^ n - 1 : ℤ[X])}))) := by
  set p := jumpPolynomial r S with hpdef
  have hc : ∀ m, 2 * r ≤ m → p.coeff m = if m = 2 * r then 1 else 0 := by
    intro m hm
    simp only [hpdef, jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_X_pow,
      coeff_C_mul]
    rw [if_neg (by omega), mul_zero, sub_zero, Finset.sum_eq_single r]
    · split_ifs <;> omega
    · intro j hj hjr
      have := hS j hj
      split_ifs <;> omega
    · intro h; exact absurd hrS h
  have hdeg : p.natDegree = 2 * r := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hm' : 2 * r < m := by exact_mod_cast hm
      rw [hc m hm'.le, if_neg (by omega)]
    · rw [hc _ le_rfl, if_pos rfl]; exact one_ne_zero
  have hp : p.Monic := by
    rw [Monic, leadingCoeff, hdeg, hc _ le_rfl, if_pos rfl]
  let b := (AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hdeg)
  set ρ := AdjoinRoot.root p with hρdef
  have hb : ∀ i, b i = ρ ^ (i : ℕ) := by
    intro i; simp [b, ρ]; rfl
  let e := b.equivFun.symm
  have hρ : ρ ^ (2 * r) = -∑ i : Fin (2 * r), p.coeff i • ρ ^ (i : ℕ) := by
    have h0 : aeval ρ p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hc _ le_rfl, if_pos rfl,
      one_smul] at h0
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • ρ ^ i)]
    linear_combination h0
  have hC : Good e (recurrenceMatrix r S) ρ := by
    have : (e : (Fin (2 * r) → ℤ) →ₗ[ℤ] AdjoinRoot p) ∘ₗ (recurrenceMatrix r S).mulVecLin =
        (LinearMap.mulLeft ℤ ρ) ∘ₗ (e : (Fin (2 * r) → ℤ) →ₗ[ℤ] AdjoinRoot p) := by
      ext j
      simp [e, Module.Basis.equivFun_symm_apply, hb, recurrenceMatrix]
      conv_rhs => rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp only [Pi.single_eq_same, Int.cast_one, one_mul]
      have hj := j.isLt
      split_ifs with h
      · rw [← pow_succ', h, hρ]; simp [zsmul_eq_mul, hpdef]
      · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · rw [if_pos rfl, pow_succ']
        · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
        · simp
    intro v; exact LinearMap.congr_fun this v
  have hM : Good e ((recurrenceMatrix r S) ^ n - 1) (ρ ^ n - 1) :=
    good_sub (good_pow hC n) good_one
  have hI : Ideal.span {ρ ^ n - 1} = Ideal.span {AdjoinRoot.mk p (X ^ n - 1)} := by
    simp [ρ]
  exact key p (X ^ n - 1) e _ _ hM hI

open OMA.S_mo_484430 in
theorem part1 : ∀ (n r : ℕ) (S : Finset ℕ), 0 < r → 2 * r < n →
      r ∈ S → (∀ j ∈ S, 0 < j ∧ j ≤ r) →
      Nonempty (Cokernel (laplacian n S) ≃ₗ[ℤ]
        Cokernel ((recurrenceMatrix r S) ^ n - 1)) := by
  intro n r S hr hrn hrS hS
  obtain ⟨E1⟩ := sideT n r S hr hrn hS
  obtain ⟨E2⟩ := sideR n r S hr hrS hS
  let E3 := (Ideal.quotEquivOfEq (sup_comm (Ideal.span {(X ^ n - 1 : ℤ[X])})
    (Ideal.span {jumpPolynomial r S}))).toAddEquiv
  exact ⟨(E1.trans (E3.trans E2.symm)).toIntLinearEquiv⟩

open OMA.S_mo_484430 in
theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  obtain ⟨E1⟩ := part1 n 1 {1} (by norm_num) (by omega) (by simp) (by simp)
  have hC : recurrenceMatrix 1 {1} = !![0, -1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [recurrenceMatrix, jumpPolynomial, coeff_X_pow, coeff_one]
  have hpow : ∀ k : ℕ, (!![0, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ^ k =
      !![1 - (k : ℤ), -(k : ℤ); (k : ℤ), 1 + (k : ℤ)] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hM : (recurrenceMatrix 1 {1}) ^ n - 1 = !![-(n : ℤ), -(n : ℤ); (n : ℤ), (n : ℤ)] := by
    rw [hC, hpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have : NeZero n := ⟨by omega⟩
  let Ψ : (Fin 2 → ℤ) →ₗ[ℤ] ℤ × ZMod n :=
    LinearMap.prod (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) (0 : Fin 2) +
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) (1 : Fin 2))
      ((Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) (1 : Fin 2))
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨a, z⟩
    refine ⟨![a - (z.val : ℤ), (z.val : ℤ)], ?_⟩
    simp [Ψ]
  have hker : LinearMap.range ((recurrenceMatrix 1 {1}) ^ n - 1).mulVecLin =
      LinearMap.ker Ψ := by
    rw [hM]
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      simp [Ψ, dotProduct, Fin.sum_univ_two]
      ring
    · intro hw
      simp [Ψ] at hw
      obtain ⟨h1, h2⟩ := hw
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      obtain ⟨k, hk⟩ := h2
      refine ⟨![0, k], ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  exact ⟨E1.trans ((Submodule.quotEquivOfEq _ _ hker).trans
    (Ψ.quotKerEquivOfSurjective hsurj))⟩

end W279

theorem OMA.solution : type_of% @OMA.S_mo_484430.main :=
  ⟨W279.part1, W279.part2⟩
