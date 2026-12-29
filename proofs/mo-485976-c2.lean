import OMAStatements.S_mo_485976_c2
import Mathlib

/-!
Proof of the corrected edition of mo-485976 (the reduced trace of a semisimple group algebra).

Plan. For a splitting φ of the group algebra LG into matrix blocks of sizes n_i:

1. The trace of left multiplication by x on LG is |G| times the coefficient of 1 in x, and on a
   product of matrix algebras it is the sum of n_i tr(X_i). Since φ is an isomorphism,
   |G| ⟨x, 1⟩ = ∑ n_i tr(φ(x)_i) (lemma `reg`).
2. The form ⟨ , ⟩ is non-degenerate, so every n_i ≠ 0 is not zero in L (`natCast_ne_zero`), and
   the element ζ with coefficients ∑_i tr(φ(g⁻¹)_i) is mapped by φ to the scalars |G| / n_i
   (`zeta_split`).
3. Two splittings over the same field give the same sum of traces (`trS_indep`): an isomorphism
   between two products of matrix algebras matches the blocks, because the image of a central
   idempotent of one block is 0 or 1 in every block of the other side, and matched blocks have
   the same size by a dimension count (`match_blocks`).
4. A splitting can be moved along a field homomorphism (`base_change`), so the sum of traces is
   compatible with field homomorphisms (`trS_cross`).
5. Over the algebraic closure of a perfect field F a splitting exists (Maschke and
   Wedderburn-Artin, from Mathlib), and by 3 and 4 the traces of the group elements are fixed by
   the Galois group, so they lie in F (`rational`). Taking for F the prime field of K gives a
   K-valued map which agrees with every splitting over every field over K (`exists_of_perfect`,
   `exists_reduced`). Uniqueness is clear from one splitting.
6. The theorem follows from 2 and the non-degeneracy of ⟨ , ⟩.
-/

open MonoidAlgebra
namespace OMA.P_mo_485976_c2
open OMA.S_mo_485976_c2

variable {L : Type} [Field L]

/-- A product of matrix algebras. -/
abbrev Blocks (L : Type) [Field L] {r : ℕ} (n : Fin r → ℕ) : Type :=
  (i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L

lemma idem_scalar {k : ℕ} (hk : k ≠ 0) (p : Matrix (Fin k) (Fin k) L)
    (hc : ∀ N, p * N = N * p) (hp : p * p = p) : p = 0 ∨ p = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  obtain ⟨a, rfl⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => (hc _).symm)
  rw [← map_mul, Matrix.scalar_inj] at hp
  have h0 : a * (a - 1) = 0 := by linear_combination hp
  rcases mul_eq_zero.mp h0 with h | h
  · left; simp [h]
  · right; rw [sub_eq_zero.mp h]; simp

variable {r s : ℕ} {n : Fin r → ℕ} {m : Fin s → ℕ}

lemma central_idem (θ : Blocks L n ≃ₐ[L] Blocks L m) (j : Fin s) (hj : m j ≠ 0) :
    ∃ i0, θ (Pi.single i0 1) j = 1 ∧ ∀ i, i ≠ i0 → θ (Pi.single i 1) j = 0 := by
  classical
  have : Nonempty (Fin (m j)) := ⟨⟨0, Nat.pos_of_ne_zero hj⟩⟩
  have hcomm : ∀ (i : Fin r) (X : Blocks L n), Pi.single i 1 * X = X * Pi.single i 1 := by
    intro i X
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hc : ∀ (i : Fin r) (N : Matrix (Fin (m j)) (Fin (m j)) L),
      θ (Pi.single i 1) j * N = N * θ (Pi.single i 1) j := by
    intro i N
    have h1 : θ (Pi.single i 1) * θ (θ.symm (Pi.single j N))
        = θ (θ.symm (Pi.single j N)) * θ (Pi.single i 1) := by
      rw [← map_mul, ← map_mul, hcomm]
    have h2 := congrFun h1 j
    simpa using h2
  have hid : ∀ i : Fin r, θ (Pi.single i 1) j * θ (Pi.single i 1) j = θ (Pi.single i 1) j := by
    intro i
    have h1 : θ (Pi.single i 1) * θ (Pi.single i 1) = θ (Pi.single i 1) := by
      rw [← map_mul, ← Pi.single_mul, one_mul]
    exact congrFun h1 j
  have h01 : ∀ i : Fin r, θ (Pi.single i 1) j = 0 ∨ θ (Pi.single i 1) j = 1 :=
    fun i => idem_scalar hj _ (hc i) (hid i)
  have hsum : ∑ i, θ (Pi.single i 1) j = 1 := by
    have h1 : ∑ i, θ (Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) L)) = 1 := by
      have h0 : (∑ i, Pi.single i (1 : Matrix (Fin (n i)) (Fin (n i)) L) : Blocks L n) = 1 := by
        funext k
        simp [Finset.sum_apply]
      rw [← map_sum, h0, map_one]
    have h2 := congrFun h1 j
    simpa [Finset.sum_apply] using h2
  have hex : ∃ i0, θ (Pi.single i0 1) j = 1 := by
    by_contra hne
    push Not at hne
    have : ∑ i, θ (Pi.single i 1) j = 0 :=
      Finset.sum_eq_zero fun i _ => (h01 i).resolve_right (hne i)
    rw [hsum] at this
    exact one_ne_zero this
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨i0, hi0, fun i hi => ?_⟩
  have h1 : θ (Pi.single i 1) * θ (Pi.single i0 1) = 0 := by
    have h0 : (Pi.single i 1 * Pi.single i0 1 : Blocks L n) = 0 := by
      funext k
      by_cases h : k = i
      · subst h; simp [Pi.single_eq_of_ne hi]
      · simp [Pi.single_eq_of_ne h]
    rw [← map_mul, h0, map_zero]
  have h2 := congrFun h1 j
  simpa [hi0] using h2

lemma corner_le (θ : Blocks L n ≃ₐ[L] Blocks L m) (i0 : Fin r) (j : Fin s)
    (H : ∀ j', j' ≠ j → θ.symm (Pi.single j' 1) i0 = 0) : n i0 ≤ m j := by
  classical
  let g : Matrix (Fin (n i0)) (Fin (n i0)) L →ₗ[L] Matrix (Fin (m j)) (Fin (m j)) L :=
    (LinearMap.proj j) ∘ₗ θ.toLinearMap ∘ₗ (LinearMap.single L (fun i => Matrix (Fin (n i)) (Fin (n i)) L) i0)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have hM' : θ (Pi.single i0 M) j = 0 := hM
    set Y := θ (Pi.single i0 M) with hY
    have h1 : M = θ.symm Y i0 := by simp [hY]
    have h2 : Y = ∑ j', Pi.single j' (Y j') := (Finset.univ_sum_single Y).symm
    rw [h1, h2, map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j' _
    by_cases hj' : j' = j
    · subst hj'; simp [hM']
    · have h3 : (Pi.single j' (Y j') : Blocks L m) = Pi.single j' 1 * Pi.single j' (Y j') := by
        rw [← Pi.single_mul, one_mul]
      rw [h3, map_mul, Pi.mul_apply, H j' hj', zero_mul]
  have h := LinearMap.finrank_le_finrank_of_injective hg
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
  exact Nat.mul_self_le_mul_self_iff.mp h

lemma match_blocks (θ : Blocks L n ≃ₐ[L] Blocks L m) (j : Fin s) (hj : m j ≠ 0) :
    ∃ i, n i = m j ∧ ∀ c : Fin r → L,
      θ (fun i => c i • (1 : Matrix (Fin (n i)) (Fin (n i)) L)) j = c i • 1 := by
  classical
  have : Nonempty (Fin (m j)) := ⟨⟨0, Nat.pos_of_ne_zero hj⟩⟩
  obtain ⟨i0, h1, h0⟩ := central_idem θ j hj
  have hn : n i0 ≠ 0 := by
    intro h
    have : IsEmpty (Fin (n i0)) := by rw [h]; infer_instance
    have hz : (Pi.single i0 1 : Blocks L n) = 0 := by
      funext k
      by_cases hk : k = i0
      · subst hk; exact Subsingleton.elim _ _
      · simp [Pi.single_eq_of_ne hk]
    rw [hz, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨j0, g1, g0⟩ := central_idem θ.symm i0 hn
  have hj0 : j0 = j := by
    by_contra hne
    have h2 := g0 j (Ne.symm hne)
    have h3 : (Pi.single i0 1 : Blocks L n) * θ.symm (Pi.single j 1) = 0 := by
      funext k
      by_cases hk : k = i0
      · subst hk; simp [h2]
      · simp [Pi.single_eq_of_ne hk]
    have h4 := congrArg θ h3
    rw [map_mul, map_zero] at h4
    have h5 := congrFun h4 j
    simp [h1] at h5
  subst hj0
  refine ⟨i0, le_antisymm (corner_le θ i0 j0 g0)
    (corner_le θ.symm j0 i0 (fun i h => by simpa using h0 i h)), ?_⟩
  intro c
  have hc : (fun i => c i • (1 : Matrix (Fin (n i)) (Fin (n i)) L))
      = ∑ i, c i • (Pi.single i 1 : Blocks L n) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne' hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc, map_sum, Finset.sum_apply, Finset.sum_eq_single i0]
  · simp [h1]
  · intro i _ hi; simp [h0 i hi]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
lemma eq_zero_of_form (y : MonoidAlgebra L G)
    (h : ∀ x : MonoidAlgebra L G, (x * y).coeff 1 = 0) : y = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext g
  have := h (single g⁻¹ 1)
  simpa using this

noncomputable def zetaOf (T : MonoidAlgebra L G →ₗ[L] L) : MonoidAlgebra L G :=
  ∑ g : G, single g (T (single g⁻¹ 1))

lemma zetaOf_coeff (T : MonoidAlgebra L G →ₗ[L] L) (g : G) :
    (zetaOf T).coeff g = T (single g⁻¹ 1) := by
  classical
  simp [zetaOf, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

lemma form_zetaOf (T : MonoidAlgebra L G →ₗ[L] L) (x : MonoidAlgebra L G) :
    (x * zetaOf T).coeff 1 = T x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single h c =>
    rw [coeff_single_mul_apply, zetaOf_coeff]
    have : (single h c : MonoidAlgebra L G) = c • single h 1 := by simp
    rw [this, map_smul]; simp

lemma trace_mulLeft_group (x : MonoidAlgebra L G) :
    LinearMap.trace L _ (LinearMap.mulLeft L x) = (Fintype.card G : L) * x.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace L (MonoidAlgebra.basis G L)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  have : ∀ g : G, ((MonoidAlgebra.basis G L).repr (x * single g 1)) g = x.coeff 1 := by
    intro g
    simp [MonoidAlgebra.basis]
  simp [this]

omit [Group G] [Fintype G] in
lemma stdBasis_repr {m : ℕ} (M : Matrix (Fin m) (Fin m) L) (a b : Fin m) :
    (Matrix.stdBasis L (Fin m) (Fin m)).repr M (a, b) = M a b := by
  simp [Matrix.stdBasis]

lemma trace_mulLeft_pi {r : ℕ} (n : Fin r → ℕ)
    (X : (i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L) :
    LinearMap.trace L _ (LinearMap.mulLeft L X) = ∑ i, (n i : L) * Matrix.trace (X i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace L
    (Pi.basis (fun i => Matrix.stdBasis L (Fin (n i)) (Fin (n i))))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    Pi.basis_repr, Pi.basis_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have key : ∀ a b : Fin (n i),
      ((Matrix.stdBasis L (Fin (n i)) (Fin (n i))).repr
        (X i * (Matrix.stdBasis L (Fin (n i)) (Fin (n i))) (a, b))) (a, b) = X i a a := by
    intro a b
    rw [stdBasis_repr, Matrix.stdBasis_eq_single]; simp
  simp only [Pi.mul_apply, Pi.single_eq_same, key]
  simp [Finset.mul_sum]

section split
variable {r : ℕ} {n : Fin r → ℕ}
  (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n)

/-- The sum of the traces of the blocks. -/
noncomputable def trS : MonoidAlgebra L G →ₗ[L] L where
  toFun x := ∑ i, Matrix.trace (φ x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

omit [Fintype G] in
lemma trS_apply (x : MonoidAlgebra L G) : trS φ x = ∑ i, Matrix.trace (φ x i) := rfl

lemma reg (x : MonoidAlgebra L G) :
    (Fintype.card G : L) * x.coeff 1 = ∑ i, (n i : L) * Matrix.trace (φ x i) := by
  rw [← trace_mulLeft_group, ← trace_mulLeft_pi, ← LinearMap.trace_conj' _ φ.toLinearEquiv]
  congr 1
  apply LinearMap.ext
  intro y
  simp [LinearEquiv.conj_apply]

lemma natCast_ne_zero
    (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n)
    (hG : (Fintype.card G : L) ≠ 0) (i : Fin r) (hi : n i ≠ 0) :
    (n i : L) ≠ 0 := by
  classical
  intro h0
  let a : Fin (n i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  let E : MonoidAlgebra L G := φ.symm (Pi.single i (Matrix.single a a 1))
  have hE : E = 0 := by
    apply eq_zero_of_form
    intro x
    have h1 := reg φ (x * E)
    have h2 : ∑ j, (n j : L) * Matrix.trace (φ (x * E) j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = i
      · subst hj; simp [h0]
      · simp [E, Pi.single_eq_of_ne hj]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left hG
  have h3 : φ E = 0 := by rw [hE]; simp
  have h4 := congrFun (congrFun (congrFun h3 i) a) a
  simp [E] at h4

lemma zeta_split (hG : (Fintype.card G : L) ≠ 0) :
    φ (zetaOf (trS φ)) =
      fun i => ((Fintype.card G : L) / (n i : L)) • (1 : Matrix (Fin (n i)) (Fin (n i)) L) := by
  classical
  set w : (i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L :=
    fun i => ((Fintype.card G : L) / (n i : L)) • (1 : Matrix (Fin (n i)) (Fin (n i)) L) with hw
  have hz : zetaOf (trS φ) = φ.symm w := by
    rw [← sub_eq_zero]
    apply eq_zero_of_form
    intro x
    rw [mul_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, form_zetaOf, sub_eq_zero]
    have h1 := reg φ (x * φ.symm w)
    have h2 : ∑ j, (n j : L) * Matrix.trace (φ (x * φ.symm w) j)
        = (Fintype.card G : L) * trS φ x := by
      rw [trS_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : n j = 0
      · have : IsEmpty (Fin (n j)) := by rw [hj]; infer_instance
        simp [Matrix.trace]
      · have := natCast_ne_zero φ hG j hj
        simp [hw]
        field_simp
    rw [h2] at h1
    exact (mul_left_cancel₀ hG h1).symm
  rw [hz]; simp
end split

lemma trS_indep (hG : (Fintype.card G : L) ≠ 0) {r s : ℕ} {n : Fin r → ℕ} {m : Fin s → ℕ}
    (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n) (ψ : MonoidAlgebra L G ≃ₐ[L] Blocks L m) :
    trS φ = trS ψ := by
  have hz : zetaOf (trS φ) = zetaOf (trS ψ) := by
    apply ψ.injective
    rw [zeta_split ψ hG]
    funext j
    by_cases hj : m j = 0
    · have : IsEmpty (Fin (m j)) := by rw [hj]; infer_instance
      exact Subsingleton.elim _ _
    · obtain ⟨i, hi, hc⟩ := match_blocks (φ.symm.trans ψ) j hj
      have h1 := hc (fun i => (Fintype.card G : L) / (n i : L))
      have h2 : zetaOf (trS φ) = φ.symm (fun i => ((Fintype.card G : L) / (n i : L)) •
          (1 : Matrix (Fin (n i)) (Fin (n i)) L)) := by
        rw [← zeta_split φ hG]; simp
      rw [h2]
      simpa [hi] using h1
  apply LinearMap.ext
  intro x
  rw [← form_zetaOf (trS φ) x, hz, form_zetaOf]

section basechange
variable {Ω : Type} [Field Ω] (σ : L →+* Ω)

/-- Entrywise base change of a product of matrix algebras. -/
def mapB {r : ℕ} (n : Fin r → ℕ) : Blocks L n →+* Blocks Ω n :=
  RingHom.pi (fun i => (σ.mapMatrix).comp (Pi.evalRingHom _ i))

omit [Group G] [Fintype G] in
lemma mapB_apply {r : ℕ} (n : Fin r → ℕ) (X : Blocks L n) (i : Fin r) (a b : Fin (n i)) :
    mapB σ n X i a b = σ (X i a b) := rfl

omit [Fintype G] in
lemma base_change_hom {r : ℕ} {n : Fin r → ℕ} (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n) :
    ∃ Φ : MonoidAlgebra Ω G →ₐ[Ω] Blocks Ω n,
      ∀ x : MonoidAlgebra L G, Φ (MonoidAlgebra.mapRingHom G σ x) = mapB σ n (φ x) := by
  let ρ : G →* Blocks Ω n :=
    (((mapB σ n).comp φ.toRingEquiv.toRingHom) : MonoidAlgebra L G →* Blocks Ω n).comp
      (MonoidAlgebra.of L G)
  refine ⟨MonoidAlgebra.lift Ω (Blocks Ω n) G ρ, fun x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c =>
    rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.lift_single]
    have h1 : (single g c : MonoidAlgebra L G) = c • single g 1 := by simp
    rw [h1, map_smul]
    funext i
    ext a b
    simp [ρ, mapB_apply]

lemma base_change {r : ℕ} {n : Fin r → ℕ} (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n) :
    ∃ ψ : MonoidAlgebra Ω G ≃ₐ[Ω] Blocks Ω n,
      ∀ x : MonoidAlgebra L G, trS ψ (MonoidAlgebra.mapRingHom G σ x) = σ (trS φ x) := by
  classical
  obtain ⟨Φ, hΦ⟩ := base_change_hom σ φ
  have hsurj : Function.Surjective Φ.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro Y _
    have h1 : ∀ (i : Fin r) (a b : Fin (n i)),
        (Pi.single i (Matrix.single a b (1 : Ω)) : Blocks Ω n) ∈ LinearMap.range Φ.toLinearMap := by
      intro i a b
      refine ⟨MonoidAlgebra.mapRingHom G σ (φ.symm (Pi.single i (Matrix.single a b 1))), ?_⟩
      show Φ _ = _
      rw [hΦ]
      funext k
      by_cases hk : k = i
      · subst hk; ext c d; simp [mapB_apply, Matrix.single_apply]
      · ext c d; simp [mapB_apply, Pi.single_eq_of_ne hk]
    have h2 : Y = ∑ i, ∑ a, ∑ b, Y i a b • (Pi.single i (Matrix.single a b (1 : Ω)) : Blocks Ω n) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · conv_lhs => rw [Matrix.matrix_eq_sum_single (Y k)]
        simp [Finset.sum_apply, Matrix.smul_single]
      · intro i _ hi
        simp [Finset.sum_apply, Pi.single_eq_of_ne' hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (h1 i a b)
  have hfin : Module.finrank Ω (MonoidAlgebra Ω G) = Module.finrank Ω (Blocks Ω n) := by
    have e1 := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G L)] at e1
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G Ω), e1]
    simp [Module.finrank_pi_fintype, Module.finrank_matrix]
  have hinj : Function.Injective Φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  refine ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun x => ?_⟩
  rw [trS_apply, trS_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩) (MonoidAlgebra.mapRingHom G σ x) = mapB σ n (φ x) := hΦ x
  rw [this]
  simp [mapB_apply, Matrix.trace]
end basechange

lemma trS_cross {Ω : Type} [Field Ω] (hG : (Fintype.card G : Ω) ≠ 0) (σ : L →+* Ω)
    {r s : ℕ} {n : Fin r → ℕ} {m : Fin s → ℕ}
    (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n) (ψ : MonoidAlgebra Ω G ≃ₐ[Ω] Blocks Ω m)
    (x : MonoidAlgebra L G) :
    trS ψ (MonoidAlgebra.mapRingHom G σ x) = σ (trS φ x) := by
  obtain ⟨ψ', h⟩ := base_change σ φ
  rw [trS_indep hG ψ ψ', h]

lemma exists_split [IsAlgClosed L] (hG : (Fintype.card G : L) ≠ 0) :
    ∃ (r : ℕ) (n : Fin r → ℕ), Nonempty (MonoidAlgebra L G ≃ₐ[L] Blocks L n) := by
  have : NeZero (Nat.card G : L) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  obtain ⟨r, n, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (MonoidAlgebra L G)
  exact ⟨r, n, ⟨e⟩⟩

lemma rational (F : Type) [Field F] [PerfectField F] (hG : (Fintype.card G : F) ≠ 0)
    {r : ℕ} {n : Fin r → ℕ}
    (ψ : MonoidAlgebra (AlgebraicClosure F) G ≃ₐ[AlgebraicClosure F] Blocks (AlgebraicClosure F) n)
    (g : G) : ∃ τ : F, algebraMap F (AlgebraicClosure F) τ = trS ψ (single g 1) := by
  have hG' : (Fintype.card G : AlgebraicClosure F) ≠ 0 := by
    intro h
    apply hG
    apply (algebraMap F (AlgebraicClosure F)).injective
    simpa using h
  rw [← Set.mem_range, InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have h := trS_cross hG' (σ : AlgebraicClosure F →+* AlgebraicClosure F) ψ ψ (single g 1)
  rw [MonoidAlgebra.mapRingHom_single] at h
  simpa using h.symm

omit [Group G] in
lemma card_ne_zero_of_algebra {K : Type} [Field K] (hG : (Fintype.card G : K) ≠ 0)
    (L : Type) [Field L] [Algebra K L] : (Fintype.card G : L) ≠ 0 := by
  intro h
  apply hG
  apply (algebraMap K L).injective
  simpa using h

lemma exists_of_perfect (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K]
    (hG : (Fintype.card G : K) ≠ 0) :
    ∃ t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t := by
  classical
  have hGF : (Fintype.card G : F) ≠ 0 := by
    intro h
    apply hG
    have := congrArg (algebraMap F K) h
    simpa using this
  obtain ⟨r0, n0, ⟨ψ0⟩⟩ := exists_split (L := AlgebraicClosure F) (G := G)
    (card_ne_zero_of_algebra hGF _)
  choose τ hτ using fun g => rational F hGF ψ0 g
  let t : MonoidAlgebra K G →ₗ[K] K :=
    (Finsupp.linearCombination K (fun g => algebraMap F K (τ g))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have ht : ∀ (g : G) (c : K), t (single g c) = c * algebraMap F K (τ g) := by
    intro g c
    simp [t]
  refine ⟨t, ?_⟩
  intro L _ _ r n φ a
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have hGΩ : (Fintype.card G : AlgebraicClosure L) ≠ 0 :=
    card_ne_zero_of_algebra (card_ne_zero_of_algebra hG L) _
  obtain ⟨r1, n1, ⟨ψ1⟩⟩ := exists_split (L := AlgebraicClosure L) (G := G) hGΩ
  let j1 : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  have key : ∀ g : G, algebraMap K L (algebraMap F K (τ g)) = trS φ (single g 1) := by
    intro g
    apply (algebraMap L (AlgebraicClosure L)).injective
    have h1 := trS_cross hGΩ (algebraMap L (AlgebraicClosure L)) φ ψ1 (single g 1)
    have h2 := trS_cross hGΩ (j1 : AlgebraicClosure F →+* AlgebraicClosure L) ψ0 ψ1 (single g 1)
    rw [MonoidAlgebra.mapRingHom_single, map_one] at h1 h2
    rw [← h1, h2, ← hτ g]
    have h3 : (j1 : AlgebraicClosure F →+* AlgebraicClosure L)
        (algebraMap F (AlgebraicClosure F) (τ g)) = algebraMap F (AlgebraicClosure L) (τ g) :=
      j1.commutes (τ g)
    rw [h3, IsScalarTower.algebraMap_apply F L (AlgebraicClosure L)]
    rfl
  show algebraMap K L (t a) = trS φ (MonoidAlgebra.mapRingHom G (algebraMap K L) a)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c =>
    rw [ht, MonoidAlgebra.mapRingHom_single, map_mul, key]
    have h1 : (single g (algebraMap K L c) : MonoidAlgebra L G)
        = (algebraMap K L c) • single g 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_eq_mul]

lemma exists_reduced (K : Type) [Field K] (hG : (Fintype.card G : K) ≠ 0) :
    ∃ t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | h
  · have : Fact p.Prime := ⟨h⟩
    let := ZMod.algebra K p
    exact exists_of_perfect (ZMod p) K hG
  · subst h
    have : CharZero K := CharP.charP_to_charZero K
    exact exists_of_perfect ℚ K hG

theorem solution_aux : ∀ (K G : Type) [Field K] [Group G] [Fintype G], (Fintype.card G : K) ≠ 0 →
    (∃! t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t) ∧
    ∀ t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t →
      ∃ ζ : MonoidAlgebra K G,
        (∀ g : G, ζ.coeff g = t (MonoidAlgebra.single g⁻¹ 1)) ∧
        (∀ a : MonoidAlgebra K G, ζ * a = a * ζ) ∧
        IsUnit ζ ∧
        (∀ a b : MonoidAlgebra K G, t (a * b) = (a * (b * ζ)).coeff 1) ∧
        (∀ ζ' : MonoidAlgebra K G,
          (∀ a b : MonoidAlgebra K G, t (a * b) = (a * (b * ζ')).coeff 1) → ζ' = ζ) ∧
        ∀ (L : Type) [Field L] [Algebra K L] (r : ℕ) (n : Fin r → ℕ)
          (φ : MonoidAlgebra L G ≃ₐ[L] ((i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L))
          (i : Fin r), n i ≠ 0 →
          (n i : L) ≠ 0 ∧
          φ (MonoidAlgebra.mapRingHom G (algebraMap K L) ζ) i =
            ((Fintype.card G : L) / (n i : L)) • (1 : Matrix (Fin (n i)) (Fin (n i)) L) := by
  intro K G _ _ _ hG
  classical
  -- a splitting over the algebraic closure
  have hGc : (Fintype.card G : AlgebraicClosure K) ≠ 0 := card_ne_zero_of_algebra hG _
  obtain ⟨rc, nc, ⟨φc⟩⟩ := exists_split (L := AlgebraicClosure K) (G := G) hGc
  have hmapinj : ∀ (L : Type) [Field L] [Algebra K L],
      Function.Injective (MonoidAlgebra.mapRingHom G (algebraMap K L)) := by
    intro L _ _ x y hxy
    apply MonoidAlgebra.coeff_injective
    ext g
    have := congrArg (fun z => z.coeff g) hxy
    simp only [MonoidAlgebra.coeff_mapRingHom] at this
    exact (algebraMap K L).injective this
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_reduced (G := G) K hG
    refine ⟨t, ht, fun t' ht' => ?_⟩
    apply LinearMap.ext
    intro a
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [ht' _ rc nc φc a, ht _ rc nc φc a]
  · intro t ht
    -- the image of ζ in a splitting
    have hζL : ∀ (L : Type) [Field L] [Algebra K L] (r : ℕ) (n : Fin r → ℕ)
        (φ : MonoidAlgebra L G ≃ₐ[L] Blocks L n),
        MonoidAlgebra.mapRingHom G (algebraMap K L) (zetaOf t) = zetaOf (trS φ) := by
      intro L _ _ r n φ
      apply MonoidAlgebra.coeff_injective
      ext g
      rw [MonoidAlgebra.coeff_mapRingHom, zetaOf_coeff, zetaOf_coeff, ht L r n φ,
        MonoidAlgebra.mapRingHom_single, map_one]
      rfl
    have hcomm : ∀ a : MonoidAlgebra K G, zetaOf t * a = a * zetaOf t := by
      intro a
      apply hmapinj (AlgebraicClosure K)
      apply φc.injective
      rw [map_mul, map_mul, map_mul, map_mul, hζL _ rc nc φc, zeta_split φc hGc]
      funext i
      simp
    have hform : ∀ x : MonoidAlgebra K G, (x * zetaOf t).coeff 1 = t x := form_zetaOf t
    refine ⟨zetaOf t, zetaOf_coeff t, hcomm, ?_, ?_, ?_, ?_⟩
    · -- unit
      have hinj : Function.Injective (LinearMap.mulLeft K (zetaOf t)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro a ha
        have ha' : zetaOf t * a = 0 := ha
        apply hmapinj (AlgebraicClosure K)
        apply φc.injective
        have h1 := congrArg (fun z => φc (MonoidAlgebra.mapRingHom G
          (algebraMap K (AlgebraicClosure K)) z)) ha'
        simp only [map_mul, map_zero] at h1
        rw [hζL _ rc nc φc, zeta_split φc hGc] at h1
        rw [map_zero, map_zero]
        funext i
        have h2 := congrFun h1 i
        by_cases hi : nc i = 0
        · have : IsEmpty (Fin (nc i)) := by rw [hi]; infer_instance
          exact Subsingleton.elim _ _
        · have hne := natCast_ne_zero φc hGc i hi
          simp only [Pi.mul_apply, Pi.zero_apply, smul_mul_assoc, one_mul] at h2
          exact (smul_eq_zero.mp h2).resolve_left (div_ne_zero hGc hne)
      obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
      have hb' : zetaOf t * b = 1 := hb
      exact isUnit_iff_exists.mpr ⟨b, hb', by rw [← hcomm b]; exact hb'⟩
    · intro a b
      rw [← mul_assoc, hform]
    · intro ζ' h
      rw [← sub_eq_zero]
      apply eq_zero_of_form
      intro x
      have h1 := h x 1
      rw [one_mul, mul_one] at h1
      rw [mul_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← h1, hform, sub_self]
    · intro L _ _ r n φ i hi
      have hGL : (Fintype.card G : L) ≠ 0 := card_ne_zero_of_algebra hG L
      refine ⟨natCast_ne_zero φ hGL i hi, ?_⟩
      rw [hζL L r n φ, zeta_split φ hGL]

end OMA.P_mo_485976_c2

theorem OMA.solution : type_of% @OMA.S_mo_485976_c2.main :=
  OMA.P_mo_485976_c2.solution_aux
