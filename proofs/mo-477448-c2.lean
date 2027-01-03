import OMAStatements.S_mo_477448_c2
import Mathlib

/-
Corrected edition of mo-477448 (https://mathoverflow.net/questions/477448),
proving both Question 1 (existence of a polynomial upper unitriangular embedding)
and Question 2 (the explicit algorithmic construction via comultiplication,
coordSpan, canonicalFlag, flag-adapted basis, and linear coordinate recovery).

Credit: @pankajarm; extending @momiji555 (parent statement PR 156271), @ddanila
(first proof PR 207461), and @xor2k (shortener and current proof on main, whose
representation-theoretic triangularization lemmas are adapted below).
-/

/-!
Right translations preserve the finite-dimensional span of the translated coordinates.
The upper central series forces every irreducible polynomial representation to be trivial,
so a basis adapted to a filtration by trivial quotients gives upper unitriangular matrices.
Evaluating a translated coordinate at the group identity is a linear function of the matrix entries.
-/

open scoped Polynomial commutatorElement
open MvPolynomial Module

namespace OMA.Aux_mo_477448_c2

private def Affine (n : ℕ) := Fin n → ℝ

private def IsPoly {n : ℕ} (f : Affine n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, ∀ (x : Affine n), eval x p = f x

private lemma isPoly_const {n : ℕ} (r : ℝ) : IsPoly (n := n) (fun _ => r) :=
  ⟨C r, fun _ => eval_C _⟩

private lemma isPoly_add {n : ℕ} {f g : Affine n → ℝ}
    (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by rw [map_add, hp, hq]⟩

private lemma isPoly_smul {n : ℕ} {f : Affine n → ℝ}
    (r : ℝ) (hf : IsPoly f) : IsPoly (fun x => r * f x) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨C r * p, fun x => ?_⟩
  rw [map_mul, hp x, show eval x (C r) = r from eval_C r]

private lemma isPoly_subst {n : ℕ} {ι : Type*} (p : MvPolynomial ι ℝ)
    (f : Affine n → ι → ℝ) (hf : ∀ i, IsPoly (fun x => f x i)) :
    IsPoly (fun x => eval (f x) p) := by
  choose q hq using hf
  refine ⟨aeval q p, fun x => ?_⟩
  change aeval x (aeval q p) = aeval (f x) p
  rw [comp_aeval_apply q (aeval x)]
  apply congrArg (fun y => aeval y p)
  funext i
  exact hq i x

private lemma isPoly_comp {n : ℕ} {f : Affine n → ℝ}
    (hf : IsPoly f) (g : Affine n → Affine n)
    (hg : ∀ i, IsPoly (fun x => g x i)) : IsPoly (f ∘ g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := isPoly_subst p g hg
  exact ⟨q, fun x => (hq x).trans (hp (g x))⟩

private lemma isPoly_line {n : ℕ} {f : Affine n → ℝ} (hf : IsPoly f)
    (a b : Fin n → ℝ) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (fun i => a i + t * (b i - a i)) := by
  obtain ⟨p, hp⟩ := hf
  let q (i : Fin n) : ℝ[X] := Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  refine ⟨aeval q p, fun t => ?_⟩
  refine Eq.trans ?_ (hp (fun i => a i + t * (b i - a i)))
  change Polynomial.aeval t (aeval q p) = aeval (fun i => a i + t * (b i - a i)) p
  rw [comp_aeval_apply q (Polynomial.aeval t)]
  simp [q]

section PolynomialAlgebra

variable {E : Type*} [Ring E] [Algebra ℝ E]

private noncomputable def evalCentral (t : ℝ) : E[X] →+* E :=
  Polynomial.eval₂RingHom' (RingHom.id E) (algebraMap ℝ E t)
    (fun a => (Algebra.commute_algebraMap_left t a).symm)

private lemma evalCentral_sum (P : E[X]) {N : ℕ} (hN : P.natDegree < N) (t : ℝ) :
    evalCentral t P = ∑ k ∈ Finset.range N, t ^ k • P.coeff k := by
  change Polynomial.eval₂ (RingHom.id E) _ P = _
  rw [Polynomial.eval₂_eq_sum_range' _ hN]
  simp only [RingHom.id_apply, Algebra.smul_def, map_pow]
  exact Finset.sum_congr rfl fun k _ => (Algebra.commute_algebraMap_left _ _).pow_left _ |>.eq.symm

omit [Algebra ℝ E] in
private lemma coeff_sum_monomial_range (c : ℕ → E) (N k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (c j)).coeff k =
      if k < N then c k else 0 := by
  classical
  simp [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

private lemma linear_coeff_eq_zero (P : E[X]) (l : E →ₗ[ℝ] ℝ)
    (h : ∀ t : ℝ, l (evalCentral t P) = 0) : ∀ k, l (P.coeff k) = 0 := by
  let N := P.natDegree + 1
  let q : ℝ[X] := ∑ j ∈ Finset.range N, Polynomial.monomial j (l (P.coeff j))
  have hq : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    convert (Set.infinite_univ : (Set.univ : Set ℝ).Infinite) using 1
    ext t
    have hh := h t
    rw [evalCentral_sum P (N := N) (by exact Nat.lt_succ_self _) t] at hh
    simpa [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm, smul_eq_mul] using hh
  intro k
  by_cases hk : k < N
  · have hh := congrArg (fun q : ℝ[X] => q.coeff k) hq
    change q.coeff k = (0 : ℝ[X]).coeff k at hh
    rw [Polynomial.coeff_zero, show q.coeff k = _ from coeff_sum_monomial_range _ _ _ , if_pos hk] at hh
    exact hh
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k), map_zero]

end PolynomialAlgebra

section Representation

variable {n : ℕ} {V : Type} [Group (Affine n)] [AddCommGroup V] [Module ℝ V]

private def PolyRep (ρ : Representation ℝ (Affine n) V) : Prop :=
  ∀ (v : V) (l : V →ₗ[ℝ] ℝ), IsPoly (fun x => l (ρ x v))

private noncomputable def endCoord {d : ℕ} (b : Basis (Fin d) ℝ V)
    (i j : Fin d) : Module.End ℝ V →ₗ[ℝ] ℝ :=
  (b.coord i).comp (LinearMap.applyₗ (R := ℝ) (b j))

private lemma endCoord_injective {d : ℕ} (b : Basis (Fin d) ℝ V) {A B : Module.End ℝ V}
    (h : ∀ i j, endCoord b i j A = endCoord b i j B) : A = B := by
  apply b.ext
  intro j
  apply b.equivFun.injective
  funext i
  exact h i j

private lemma endPoly_of_entries {d : ℕ} (b : Basis (Fin d) ℝ V) (f : ℝ → Module.End ℝ V)
    (h : ∀ i j, ∃ p : ℝ[X], ∀ t, p.eval t = endCoord b i j (f t)) :
    ∃ p : (Module.End ℝ V)[X], ∀ t, evalCentral t p = f t := by
  classical
  choose q hq using h
  let N := (Finset.univ : Finset (Fin d × Fin d)).sup (fun ij => (q ij.1 ij.2).natDegree) + 1
  have hN (i j : Fin d) : (q i j).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : Fin d × Fin d => (q ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j)))
  let A (k : ℕ) : Module.End ℝ V := b.constr ℝ fun j => b.equivFun.symm fun i => (q i j).coeff k
  have hA (i j : Fin d) (k : ℕ) : endCoord b i j (A k) = (q i j).coeff k := by
    change b.equivFun (A k (b j)) i = _
    rw [show A k (b j) = b.equivFun.symm (fun i => (q i j).coeff k) from b.constr_basis ℝ _ _]
    rw [LinearEquiv.apply_symm_apply]
  let p : (Module.End ℝ V)[X] := ∑ k ∈ Finset.range N, Polynomial.monomial k (A k)
  have hp : p.natDegree < N := by
    have hpos : 0 < N := Nat.zero_lt_succ _
    suffices p.natDegree ≤ N - 1 by omega
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have : ¬ k < N := by omega
    change (∑ j ∈ Finset.range N, Polynomial.monomial j (A j)).coeff k = 0
    rw [coeff_sum_monomial_range, if_neg this]
  refine ⟨p, fun t => endCoord_injective b (fun i j => ?_)⟩
  rw [evalCentral_sum p hp, ← hq]
  rw [Polynomial.eval_eq_sum_range' (hN i j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpk : p.coeff k = A k :=
    (coeff_sum_monomial_range A N k).trans (if_pos (Finset.mem_range.mp hk))
  rw [hpk, hA, mul_comm]

private lemma endPoly_ext {d : ℕ} (b : Basis (Fin d) ℝ V) {P Q : (Module.End ℝ V)[X]}
    (h : ∀ t, evalCentral t P = evalCentral t Q) : P = Q := by
  apply Polynomial.ext
  intro k
  apply endCoord_injective b
  intro i j
  have hz : ∀ t, endCoord b i j (evalCentral t (P - Q)) = 0 := by
    intro t
    rw [map_sub, h, sub_self, map_zero]
  have hk := linear_coeff_eq_zero (P - Q) (endCoord b i j) hz k
  simpa only [Polynomial.coeff_sub, map_sub, sub_eq_zero] using hk

end Representation

open OMA.S_mo_477448_c2

section GroupLaw

variable {n : ℕ} [law : Group (Affine n)]

private def PolyMap (f : Affine n → Affine n) : Prop := ∀ i, IsPoly (fun x => f x i)

omit law in
private lemma polyMap_id : PolyMap (id : Affine n → Affine n) :=
  fun i => ⟨X i, fun _ => eval_X i⟩

omit law in
private lemma polyMap_const (y : Affine n) : PolyMap (fun _ => y) :=
  fun i => isPoly_const (y i)

private lemma polyMap_mul (h : PolynomialGroupLaw n law) {f g : Affine n → Affine n}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun x => f x * g x) := by
  obtain ⟨p, _, hp, _⟩ := h
  intro i
  have H (j : Fin n ⊕ Fin n) : IsPoly (fun x => Sum.elim (f x) (g x) j) := by
    cases j with
    | inl j => exact hf j
    | inr j => exact hg j
  obtain ⟨q, hq⟩ := isPoly_subst (p i) _ H
  exact ⟨q, fun x => (hq x).trans (hp (f x) (g x) i)⟩

private lemma polyMap_inv (h : PolynomialGroupLaw n law) {f : Affine n → Affine n}
    (hf : PolyMap f) : PolyMap (fun x => (f x)⁻¹) := by
  obtain ⟨_, p, _, hp⟩ := h
  intro i
  obtain ⟨q, hq⟩ := isPoly_subst (p i) f hf
  exact ⟨q, fun x => (hq x).trans (hp (f x) i)⟩

private lemma polyMap_commutator (h : PolynomialGroupLaw n law) (x : Affine n) :
    PolyMap (fun y : Affine n => ⁅x, y⁆) := by
  simp only [commutatorElement_def]
  exact polyMap_mul h (polyMap_mul h (polyMap_mul h (polyMap_const x) polyMap_id)
    (polyMap_const x⁻¹)) (polyMap_inv h polyMap_id)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private def Invariant (ρ : Representation ℝ (Affine n) V) (W : Submodule ℝ V) : Prop :=
  ∀ g, W ≤ W.comap (ρ g)

private lemma commuting_injective (ρ : Representation ℝ (Affine n) V)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    {A : Module.End ℝ V} (hA : ∀ g, Commute A (ρ g)) (hne : A ≠ 0) : Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  by_contra hk
  have hi : Invariant ρ (LinearMap.ker A) := by
    intro g v hv
    change A v = 0 at hv
    change A (ρ g v) = 0
    have H := LinearMap.congr_fun (hA g).eq v
    change A (ρ g v) = ρ g (A v) at H
    rw [H, hv, map_zero]
  have ht := hs _ hi hk
  apply hne
  ext v
  have hv : v ∈ LinearMap.ker A := ht.symm ▸ Submodule.mem_top
  exact hv

/-- A polynomial curve of invertible operators in the commutant of an irreducible
representation is constant when its inverse is polynomial. -/
private lemma commuting_curve_constant [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (f g : ℝ → Module.End ℝ V) (hfg : ∀ t, f t * g t = 1)
    (hc : ∀ t x, Commute (f t) (ρ x))
    (hf : ∀ v (l : V →ₗ[ℝ] ℝ), ∃ p : ℝ[X], ∀ t, p.eval t = l (f t v))
    (hg : ∀ v (l : V →ₗ[ℝ] ℝ), ∃ p : ℝ[X], ∀ t, p.eval t = l (g t v)) :
    ∀ t, f t = f 0 := by
  let b := Module.finBasis ℝ V
  obtain ⟨P, hP⟩ := endPoly_of_entries b f (fun i j => hf (b j) (b.coord i))
  obtain ⟨Q, hQ⟩ := endPoly_of_entries b g (fun i j => hg (b j) (b.coord i))
  have hPQ : P * Q = 1 :=
    endPoly_ext b fun t => by simpa only [map_mul, map_one, hP, hQ] using hfg t
  have hcomm (x : Affine n) : Commute P (Polynomial.C (ρ x)) := by
    apply endPoly_ext b
    intro t
    change evalCentral t (P * Polynomial.C (ρ x)) = evalCentral t (Polynomial.C (ρ x) * P)
    have hC : evalCentral t (Polynomial.C (ρ x)) = ρ x := Polynomial.eval₂_C _ _
    simpa only [map_mul, hC, hP] using (hc t x).eq
  have hc' (x : Affine n) : Commute P.leadingCoeff (ρ x) := by
    have hh := congrArg (fun p : (Module.End ℝ V)[X] => p.coeff P.natDegree) (hcomm x).eq
    change _ = _
    simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree] using hh
  have hinj := commuting_injective ρ hs hc'
    (Polynomial.leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hPQ))
  have hlead : P.leadingCoeff * Q.leadingCoeff ≠ 0 := by
    intro hh
    apply Polynomial.leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hPQ)
    ext v
    apply hinj
    simpa only [Module.End.mul_apply, LinearMap.zero_apply, map_zero] using LinearMap.congr_fun hh v
  have hd := Polynomial.natDegree_mul' hlead
  rw [hPQ, Polynomial.natDegree_one] at hd
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
  intro t
  have hC (s : ℝ) : evalCentral s (Polynomial.C (P.coeff 0)) = P.coeff 0 :=
    Polynomial.eval₂_C _ _
  rw [← hP t, ← hP 0, hconst]
  exact (hC t).trans (hC 0).symm

private lemma commuting_polyMap_constant [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (h : PolynomialGroupLaw n law) {f : Affine n → Affine n} (hf : PolyMap f)
    (hc : ∀ x y, Commute (ρ (f x)) (ρ y)) (a b : Affine n) : ρ (f b) = ρ (f a) := by
  let line (t : ℝ) : Affine n := fun i => a i + t * (b i - a i)
  have hl (v : V) (l : V →ₗ[ℝ] ℝ) {k : Affine n → Affine n} (hk : PolyMap k) :
      ∃ p : ℝ[X], ∀ t, p.eval t = l (ρ (k (line t)) v) :=
    isPoly_line (isPoly_comp (hρ v l) k hk) a b
  have H := commuting_curve_constant ρ hs (fun t => ρ (f (line t)))
    (fun t => ρ (f (line t))⁻¹) (fun t => by rw [← map_mul, mul_inv_cancel, map_one])
    (fun t => hc (line t)) (fun v l => hl v l hf)
    (fun v l => hl v l (polyMap_inv h hf)) 1
  have h0 : line 0 = a := by
    funext i
    simp [line]
  have h1 : line 1 = b := by
    funext i
    simp [line]
  simpa only [h0, h1] using H

/-- At each step of the upper central series, a commutator has image in the commutant.
Varying its second argument along a line from the identity makes that image constant. -/
private lemma irreducible_trivial [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (hs : ∀ W, Invariant ρ W → W ≠ ⊥ → W = ⊤)
    (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n)) : ∀ x, ρ x = 1 := by
  have hc (k : ℕ) : ∀ x ∈ Subgroup.upperCentralSeries (Affine n) k, ∀ y, Commute (ρ x) (ρ y) := by
    induction k with
    | zero =>
      intro x hx y
      have : x = 1 := by simpa only [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] using hx
      simp [this]
    | succ k ih =>
      intro x hx y
      have hm := Subgroup.mem_upperCentralSeries_succ_iff.mp hx
      have H := commuting_polyMap_constant ρ hρ hs h (polyMap_commutator h x)
        (fun z => ih _ (hm z)) 1 y
      simp only [commutatorElement_one_right, map_one] at H
      calc
        ρ x * ρ y = ρ (x * y) := (map_mul ρ _ _).symm
        _ = ρ (⁅x, y⁆ * (y * x)) := by simp [commutatorElement_def, mul_assoc]
        _ = ρ y * ρ x := by rw [map_mul, H, one_mul, map_mul]
  obtain ⟨k, hk⟩ := hn.nilpotent'
  have ht (x : Affine n) : x ∈ Subgroup.upperCentralSeries (Affine n) k := hk.symm ▸ Subgroup.mem_top x
  intro x
  simpa only [id_eq, map_one] using
    commuting_polyMap_constant ρ hρ hs h polyMap_id (fun a => hc k a (ht a)) 1 x

end GroupLaw

section Triangularization

variable {n : ℕ} [law : Group (Affine n)]
  {V : Type} [AddCommGroup V] [Module ℝ V]

private lemma polyRep_subrepresentation (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : PolyRep (ρ.subrepresentation W hW) := by
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  intro v l
  have H := hρ (v : V) (l.comp (W.projectionOnto Q hQ))
  obtain ⟨p, hp⟩ := H
  refine ⟨p, fun x => (hp x).trans ?_⟩
  exact congrArg l (W.projectionOnto_apply_left hQ ((ρ.subrepresentation W hW) x v))

private lemma polyRep_quotient (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (W : Submodule ℝ V) (hW : Invariant ρ W) : PolyRep (ρ.quotient W hW) := by
  intro v l
  obtain ⟨u, rfl⟩ := W.mkQ_surjective v
  exact hρ u (l.comp W.mkQ)

private lemma exists_trivial_submodule [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : Representation ℝ (Affine n) V) (hρ : PolyRep ρ)
    (h : PolynomialGroupLaw n law) (hn : Group.IsNilpotent (Affine n)) :
    ∃ W : Submodule ℝ V, (∃ v : W, v ≠ 0) ∧ ∀ x (v : W), ρ x v = (v : V) := by
  let S : Set (Submodule ℝ V) := {W | Invariant ρ W ∧ W ≠ ⊥}
  obtain ⟨W, ⟨hW, hne⟩, hmin⟩ := IsArtinian.set_has_minimal S
    ⟨⊤, fun _ _ _ => Submodule.mem_top, top_ne_bot⟩
  obtain ⟨v, hv, hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw : (⟨v, hv⟩ : W) ≠ 0 := fun hh => hnv (congrArg Subtype.val hh)
  let : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, hw⟩⟩
  let τ := ρ.subrepresentation W hW
  have hs : ∀ U, Invariant τ U → U ≠ ⊥ → U = ⊤ := by
    intro U hU hUn
    by_contra ht
    apply hmin (U.map W.subtype)
    · refine ⟨?_, ?_⟩
      · intro x u hu
        obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.mp hu
        exact Submodule.mem_map.mpr ⟨τ x w, hU x hw', rfl⟩
      · intro hh
        apply hUn
        apply Submodule.map_injective_of_injective W.subtype_injective
        simpa using hh
    · have hlt : U.map W.subtype < (⊤ : Submodule ℝ W).map W.subtype :=
        (Submodule.map_lt_map_iff_of_injective W.subtype_injective).mpr (lt_top_iff_ne_top.mpr ht)
      simpa using hlt
  have ht := irreducible_trivial τ (polyRep_subrepresentation ρ hρ W hW) hs h hn
  exact ⟨W, ⟨⟨v, hv⟩, hw⟩, fun x u => congrArg Subtype.val (LinearMap.congr_fun (ht x) u)⟩


end Triangularization

section ExplicitConstruction

variable {n : ℕ} [law : Group (Affine n)]

private noncomputable def evalRight (x : Fin n → ℝ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) →+* MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂Hom (RingHom.id (MvPolynomial (Fin n) ℝ)) (fun t => MvPolynomial.C (x t))

omit law in
private lemma evalRight_C (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    evalRight x (MvPolynomial.C p) = p := by
  simp [evalRight]

omit law in
private lemma evalRight_monomial (x : Fin n → ℝ) (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℝ) :
    evalRight x (MvPolynomial.monomial α p) = (α.prod fun t e => x t ^ e) • p := by
  simp only [evalRight, MvPolynomial.eval₂Hom_monomial, RingHom.id_apply]
  have hprod : (α.prod fun t e => (MvPolynomial.C (x t) : MvPolynomial (Fin n) ℝ) ^ e) =
      MvPolynomial.C (α.prod fun t e => x t ^ e) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hprod, mul_comm, MvPolynomial.C_mul']

private lemma eval_comulPoly
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (p : MvPolynomial (Fin n) ℝ) (x y : Affine n) :
    MvPolynomial.eval y (evalRight x (comulPoly mulPoly p)) =
      MvPolynomial.eval (y * x) p := by
  let x' : Fin n → ℝ := x
  let y' : Fin n → ℝ := y
  let yx' : Fin n → ℝ := y * x
  have h1 : (MvPolynomial.eval y').comp
      ((evalRight x').comp (comulPoly mulPoly).toRingHom) =
      MvPolynomial.eval yx' := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [comulPoly, evalRight]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comulPoly,
        MvPolynomial.aeval_X]
      have hswap : (MvPolynomial.eval y').comp
          ((evalRight x').comp
            ((MvPolynomial.sumRingEquiv ℝ (Fin n) (Fin n)).toRingHom.comp
              (MvPolynomial.rename Sum.swap).toRingHom)) =
          MvPolynomial.eval (Sum.elim y' x') := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [evalRight]
        · intro j; cases j <;> simp [evalRight]
      have hh := RingHom.congr_fun hswap (mulPoly i)
      exact (hh.trans (hmul y' x' i)).trans (MvPolynomial.eval_X (f := yx') i).symm
  exact RingHom.congr_fun h1 p

omit law in
private lemma eval₂_mem_iff_coeff_mem
    (U : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ)) :
    (∀ x : Fin n → ℝ, evalRight x f ∈ U) ↔
      (∀ α : Fin n →₀ ℕ, f.coeff α ∈ U) := by
  classical
  constructor
  · intro h α
    obtain ⟨Q, hQ⟩ := U.exists_isCompl
    let eUQ := U.prodEquivOfIsCompl Q hQ
    let π : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Q :=
      (LinearMap.snd ℝ U Q).comp eUQ.symm.toLinearMap
    have hπ_zero : ∀ p ∈ U, (π p : MvPolynomial (Fin n) ℝ) = 0 := by
      intro p hp
      have h1 : eUQ (⟨p, hp⟩, 0) = p := by simp [eUQ]
      rw [← h1]
      simp [π]
    have hπ_eq_zero : ∀ p, (π p : MvPolynomial (Fin n) ℝ) = 0 → p ∈ U := by
      intro p hp
      have h1 : (eUQ.symm p).1.1 + (eUQ.symm p).2.1 = p := eUQ.apply_symm_apply p
      change (eUQ.symm p).2.1 = 0 at hp
      rw [hp, add_zero] at h1
      rw [← h1]
      exact (eUQ.symm p).1.2
    apply hπ_eq_zero
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    let ly : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
      (MvPolynomial.aeval y).toLinearMap.comp (Q.subtype.comp π)
    let P : MvPolynomial (Fin n) ℝ := ∑ β ∈ f.support, MvPolynomial.monomial β (ly (f.coeff β))
    have hP0 : P = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      have heval : MvPolynomial.eval x P = ly (evalRight x f) := by
        conv_rhs => rw [f.as_sum, map_sum, map_sum]
        simp only [P, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [MvPolynomial.eval_monomial, evalRight_monomial, map_smul, smul_eq_mul, mul_comm]
      rw [heval]
      change MvPolynomial.eval y (π (evalRight x f) : MvPolynomial (Fin n) ℝ) = 0
      rw [hπ_zero _ (h x), map_zero]
    have hcoeff := congrArg (MvPolynomial.coeff α) hP0
    dsimp only [P] at hcoeff
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    simp only [MvPolynomial.coeff_monomial] at hcoeff
    by_cases hα : α ∈ f.support
    · rw [Finset.sum_ite_eq' f.support α, if_pos hα] at hcoeff
      exact hcoeff
    · have h0 : f.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [h0, map_zero, Submodule.coe_zero, map_zero]
  · intro h x
    rw [f.as_sum, map_sum]
    apply U.sum_mem
    intro α _
    rw [evalRight_monomial]
    exact U.smul_mem _ (h α)

private noncomputable def polyTranslate
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i) :
    Representation ℝ (Affine n) (MvPolynomial (Fin n) ℝ) where
  toFun x :=
    { toFun := fun p => evalRight x (comulPoly mulPoly p)
      map_add' := fun p q => by simp
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
        let x' : Fin n → ℝ := x
        change evalRight x' (MvPolynomial.C (MvPolynomial.C r)) * _ = _
        rw [evalRight_C]
        rfl }
  map_one' := LinearMap.ext fun p => by
    apply MvPolynomial.funext
    intro y
    let y' : Affine n := y
    exact (eval_comulPoly mulPoly hmul p (1 : Affine n) y').trans (by rw [mul_one]; rfl)
  map_mul' x z := LinearMap.ext fun p => by
    apply MvPolynomial.funext
    intro y
    let y' : Affine n := y
    have hL := eval_comulPoly mulPoly hmul p (x * z) y'
    have hR1 := eval_comulPoly mulPoly hmul (evalRight z (comulPoly mulPoly p)) x y'
    have hR2 := eval_comulPoly mulPoly hmul p z (y' * x)
    exact hL.trans (by rw [← mul_assoc]; exact (hR1.trans hR2).symm)

omit law in
private lemma coordSpan_finiteDimensional
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    FiniteDimensional ℝ (coordSpan mulPoly) := by
  classical
  let S : Finset (MvPolynomial (Fin n) ℝ) :=
    insert 1 (Finset.univ.biUnion fun i : Fin n =>
      (comulPoly mulPoly (MvPolynomial.X i)).support.image
        (fun α => (comulPoly mulPoly (MvPolynomial.X i)).coeff α))
  have hS : (S : Set (MvPolynomial (Fin n) ℝ)) =
      {1} ∪ ⋃ i : Fin n,
        (fun α => (comulPoly mulPoly (MvPolynomial.X i)).coeff α) ''
          ((comulPoly mulPoly (MvPolynomial.X i)).support : Set (Fin n →₀ ℕ)) := by
    ext p
    simp [S]
  have hle : coordSpan mulPoly ≤ Submodule.span ℝ (S : Set (MvPolynomial (Fin n) ℝ)) := by
    rw [hS]
    exact le_rfl
  have := FiniteDimensional.span_finset (K := ℝ) (s := S)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

omit law in
private lemma one_mem_coordSpan (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    (1 : MvPolynomial (Fin n) ℝ) ∈ coordSpan mulPoly :=
  Submodule.subset_span (Set.mem_union_left _ rfl)

omit law in
private lemma coordSpan_finrank_pos (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    0 < finrank ℝ (coordSpan mulPoly) := by
  have := coordSpan_finiteDimensional mulPoly
  have : Nontrivial (coordSpan mulPoly) :=
    ⟨⟨⟨1, one_mem_coordSpan mulPoly⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

private lemma polyTranslate_X_mem_coordSpan
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (x : Affine n) (i : Fin n) :
    polyTranslate mulPoly hmul x (MvPolynomial.X i) ∈ coordSpan mulPoly := by
  let x' : Fin n → ℝ := x
  change evalRight x' (comulPoly mulPoly (MvPolynomial.X i)) ∈ coordSpan mulPoly
  rw [(comulPoly mulPoly (MvPolynomial.X i)).as_sum, map_sum]
  apply (coordSpan mulPoly).sum_mem
  intro α hα
  rw [evalRight_monomial]
  apply (coordSpan mulPoly).smul_mem
  apply Submodule.subset_span
  exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, ⟨α, hα, rfl⟩⟩)

private lemma X_mem_coordSpan
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (i : Fin n) :
    MvPolynomial.X i ∈ coordSpan mulPoly := by
  have h := polyTranslate_X_mem_coordSpan mulPoly hmul 1 i
  rwa [map_one, Module.End.one_apply] at h

private lemma coordSpan_invariant
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i) :
    Invariant (polyTranslate mulPoly hmul) (coordSpan mulPoly) := by
  intro z
  apply Submodule.span_le.mpr
  rintro p (rfl | hp)
  · change polyTranslate mulPoly hmul z 1 ∈ coordSpan mulPoly
    have h1 : polyTranslate mulPoly hmul z 1 = 1 := by
      change evalRight z (comulPoly mulPoly 1) = 1
      simp
    rw [h1]
    exact one_mem_coordSpan mulPoly
  · rcases Set.mem_iUnion.mp hp with ⟨i, α, _, rfl⟩
    have hcoeff_all : ∀ β : Fin n →₀ ℕ,
        polyTranslate mulPoly hmul z ((comulPoly mulPoly (MvPolynomial.X i)).coeff β) ∈
          coordSpan mulPoly := by
      let g : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) :=
        ∑ β ∈ (comulPoly mulPoly (MvPolynomial.X i)).support,
          MvPolynomial.monomial β
            (polyTranslate mulPoly hmul z ((comulPoly mulPoly (MvPolynomial.X i)).coeff β))
      have hg_mem : ∀ x : Fin n → ℝ,
          evalRight x g ∈ coordSpan mulPoly := by
        intro x
        let x' : Affine n := x
        have hg_eq : evalRight x g =
            polyTranslate mulPoly hmul (z * x') (MvPolynomial.X i) := by
          rw [map_mul, Module.End.mul_apply]
          change evalRight x g =
            polyTranslate mulPoly hmul z (evalRight x (comulPoly mulPoly (MvPolynomial.X i)))
          conv_rhs => rw [(comulPoly mulPoly (MvPolynomial.X i)).as_sum, map_sum, map_sum]
          simp only [g, map_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [evalRight_monomial, evalRight_monomial, map_smul]
        rw [hg_eq]
        exact polyTranslate_X_mem_coordSpan mulPoly hmul (z * x') i
      intro β
      have hβ := (eval₂_mem_iff_coeff_mem (coordSpan mulPoly) g).mp hg_mem β
      by_cases hmem : β ∈ (comulPoly mulPoly (MvPolynomial.X i)).support
      · have hc : g.coeff β =
            polyTranslate mulPoly hmul z ((comulPoly mulPoly (MvPolynomial.X i)).coeff β) := by
          classical
          dsimp only [g]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hmem, ↓reduceIte]
        rwa [hc] at hβ
      · have h0 : (comulPoly mulPoly (MvPolynomial.X i)).coeff β = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [h0, map_zero]
        exact (coordSpan mulPoly).zero_mem
    exact hcoeff_all α

private lemma comulPoly_coeff_mem_coordSpan
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ coordSpan mulPoly) (α : Fin n →₀ ℕ) :
    (comulPoly mulPoly p).coeff α ∈ coordSpan mulPoly := by
  refine (eval₂_mem_iff_coeff_mem (coordSpan mulPoly) (comulPoly mulPoly p)).mp ?_ α
  intro x
  exact coordSpan_invariant mulPoly hmul x hp

private lemma polyRep_coordSpan
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i) :
    PolyRep ((polyTranslate mulPoly hmul).subrepresentation
      (coordSpan mulPoly) (coordSpan_invariant mulPoly hmul)) := by
  intro v l
  let f := comulPoly mulPoly v.1
  refine ⟨∑ α ∈ f.support, MvPolynomial.monomial α
    (l ⟨f.coeff α, comulPoly_coeff_mem_coordSpan mulPoly hmul v.2 α⟩), fun x => ?_⟩
  let x' : Fin n → ℝ := x
  have hvx : (polyTranslate mulPoly hmul).subrepresentation
      (coordSpan mulPoly) (coordSpan_invariant mulPoly hmul) x v =
      ∑ α ∈ f.support, (α.prod fun j e => x' j ^ e) •
        (⟨f.coeff α, comulPoly_coeff_mem_coordSpan mulPoly hmul v.2 α⟩ : coordSpan mulPoly) := by
    apply Subtype.ext
    change evalRight x' f = _
    conv_lhs => rw [f.as_sum, map_sum]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact evalRight_monomial x' α (f.coeff α)
  change MvPolynomial.eval x' _ = l _
  rw [hvx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]

omit law in
private lemma canonicalFlag_le_coordSpan
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∀ k, canonicalFlag mulPoly k ≤ coordSpan mulPoly
  | 0 => bot_le
  | _ + 1 => fun _ hp => hp.1

omit law in
private lemma canonicalFlag_mono
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Monotone (canonicalFlag mulPoly) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro p hp
    exact ⟨hp.1, fun α => ih (hp.2 α)⟩

private lemma mem_canonicalFlag_succ_iff
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    p ∈ canonicalFlag mulPoly (k + 1) ↔
      p ∈ coordSpan mulPoly ∧
        ∀ x : Affine n, polyTranslate mulPoly hmul x p - p ∈ canonicalFlag mulPoly k := by
  change (p ∈ coordSpan mulPoly ∧
      ∀ α, (comulPoly mulPoly p - MvPolynomial.C p).coeff α ∈ canonicalFlag mulPoly k) ↔ _
  refine and_congr_right fun _ => ?_
  rw [← eval₂_mem_iff_coeff_mem (canonicalFlag mulPoly k) (comulPoly mulPoly p - MvPolynomial.C p)]
  refine forall_congr' fun x => ?_
  simp only [map_sub, evalRight_C]
  rfl

private lemma canonicalFlag_invariant
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (k : ℕ) :
    Invariant (polyTranslate mulPoly hmul) (canonicalFlag mulPoly k) := by
  cases k with
  | zero =>
    intro x p hp
    change polyTranslate mulPoly hmul x p ∈ (⊥ : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    rw [(Submodule.mem_bot ℝ).mp hp, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    intro x p hp
    change polyTranslate mulPoly hmul x p ∈ canonicalFlag mulPoly (k + 1)
    rw [mem_canonicalFlag_succ_iff mulPoly hmul] at hp ⊢
    refine ⟨coordSpan_invariant mulPoly hmul x hp.1, fun y => ?_⟩
    have hdiff : polyTranslate mulPoly hmul y (polyTranslate mulPoly hmul x p) -
        polyTranslate mulPoly hmul x p =
        (polyTranslate mulPoly hmul (y * x) p - p) - (polyTranslate mulPoly hmul x p - p) := by
      rw [map_mul, Module.End.mul_apply]
      abel
    rw [hdiff]
    exact (canonicalFlag mulPoly k).sub_mem (hp.2 (y * x)) (hp.2 x)

private lemma canonicalFlag_reaches_top
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (invPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (hinv : ∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval x (invPoly i) = (law.inv x) i)
    (hn : Group.IsNilpotent (Affine n)) :
    canonicalFlag mulPoly (finrank ℝ (coordSpan mulPoly)) = coordSpan mulPoly := by
  have := coordSpan_finiteDimensional mulPoly
  have hpoly : PolynomialGroupLaw n law := ⟨mulPoly, invPoly, hmul, hinv⟩
  let W := coordSpan mulPoly
  let ρ := (polyTranslate mulPoly hmul).subrepresentation W (coordSpan_invariant mulPoly hmul)
  have hρ : PolyRep ρ := polyRep_coordSpan mulPoly hmul
  let F (k : ℕ) : Submodule ℝ W := (canonicalFlag mulPoly k).comap W.subtype
  have hF_step : ∀ k, F k ≠ ⊤ → finrank ℝ (F k) < finrank ℝ (F (k + 1)) := by
    intro k hne
    have hFk_inv : Invariant ρ (F k) := fun x v hv => canonicalFlag_invariant mulPoly hmul k x hv
    have : Nontrivial (W ⧸ F k) := Submodule.Quotient.nontrivial_iff.mpr hne
    let τ := ρ.quotient (F k) hFk_inv
    obtain ⟨U, ⟨⟨u, huU⟩, hu0⟩, hfix⟩ :=
      exists_trivial_submodule τ (polyRep_quotient ρ hρ (F k) hFk_inv) hpoly hn
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (F k) u
    have hv_not : v ∉ F k := fun hv => hu0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero (F k)).mpr hv))
    have hv_next : v ∈ F (k + 1) := by
      change v.1 ∈ canonicalFlag mulPoly (k + 1)
      rw [mem_canonicalFlag_succ_iff mulPoly hmul]
      refine ⟨v.2, fun x => ?_⟩
      have hx := hfix x ⟨Submodule.Quotient.mk v, huU⟩
      change Submodule.Quotient.mk (ρ x v) = Submodule.Quotient.mk v at hx
      exact (Submodule.Quotient.eq (F k)).mp hx
    have hlt : F k < F (k + 1) := by
      refine lt_of_le_of_ne (fun w hw => canonicalFlag_mono mulPoly (Nat.le_succ k) hw) ?_
      intro heq
      exact hv_not (heq ▸ hv_next)
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hbound : ∀ k, F k = ⊤ ∨ k ≤ finrank ℝ (F k) := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with htop | hle
      · left
        exact eq_top_iff.mpr (htop ▸ fun w hw => canonicalFlag_mono mulPoly (Nat.le_succ k) hw)
      · by_cases htop' : F (k + 1) = ⊤
        · exact Or.inl htop'
        · have hne : F k ≠ ⊤ := fun h => htop' (eq_top_iff.mpr
            (h ▸ fun w hw => canonicalFlag_mono mulPoly (Nat.le_succ k) hw))
          have hlt := hF_step k hne
          exact Or.inr (by omega)
  have htop_F : F (finrank ℝ W) = ⊤ := by
    rcases hbound (finrank ℝ W) with htop | hle
    · exact htop
    · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
  apply le_antisymm (canonicalFlag_le_coordSpan mulPoly _)
  intro p hp
  have : (⟨p, hp⟩ : W) ∈ F (finrank ℝ W) := by rw [htop_F]; trivial
  exact this

private lemma exists_flag_adapted_basis_step
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFmono : Monotone F) :
    ∀ k : ℕ, ∃ (b : Basis (Fin (finrank ℝ (F k))) ℝ (F k)),
      ∀ j ≤ k, ∃ r ≤ finrank ℝ (F k),
        Submodule.span ℝ {b i | (i : Fin (finrank ℝ (F k))) (_ : (i : ℕ) < r)} =
          (F j).comap (F k).subtype := by
  intro k
  induction k with
  | zero =>
    refine ⟨Module.finBasis ℝ (F 0), fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hbot : (F 0).comap (F 0).subtype = ⊥ := by
      ext x
      rcases x with ⟨v, hv⟩
      constructor
      · intro _
        rw [hF0] at hv
        exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((Submodule.mem_bot ℝ).mp hv))
      · intro h
        rw [(Submodule.mem_bot ℝ).mp h]
        exact Submodule.zero_mem _
    rw [hbot, Submodule.span_eq_bot]
    rintro _ ⟨i, hi, _⟩
    omega
  | succ k ih =>
    obtain ⟨bk, hbk⟩ := ih
    let Sk : Submodule ℝ (F (k + 1)) := (F k).comap (F (k + 1)).subtype
    obtain ⟨Q, hQ⟩ := Sk.exists_isCompl
    let eSk : F k ≃ₗ[ℝ] Sk :=
      { toFun := fun x => ⟨⟨x.1, hFmono (Nat.le_succ k) x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let bSk : Basis (Fin (finrank ℝ (F k))) ℝ Sk := bk.map eSk
    let bQ : Basis (Fin (finrank ℝ Q)) ℝ Q := Module.finBasis ℝ Q
    let eProd : (Sk × Q) ≃ₗ[ℝ] F (k + 1) := Sk.prodEquivOfIsCompl Q hQ
    have hdim : finrank ℝ (F k) + finrank ℝ Q = finrank ℝ (F (k + 1)) := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hQ
      have h2 : finrank ℝ Sk = finrank ℝ (F k) := eSk.symm.finrank_eq
      omega
    let b0 : Basis (Fin (finrank ℝ (F k)) ⊕ Fin (finrank ℝ Q)) ℝ (F (k + 1)) :=
      (bSk.prod bQ).map eProd
    let b : Basis (Fin (finrank ℝ (F (k + 1)))) ℝ (F (k + 1)) :=
      b0.reindex (finSumFinEquiv.trans (finCongr hdim))
    refine ⟨b, fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · refine ⟨finrank ℝ (F (k + 1)), le_rfl, ?_⟩
      have hset : {b i | (i : Fin (finrank ℝ (F (k + 1)))) (_ : (i : ℕ) < finrank ℝ (F (k + 1)))} =
          Set.range b := by
        ext x; simp
      rw [hset, b.span_eq]
      ext x; simp
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨r, hr_le, hr_span⟩ := hbk j hjk
      refine ⟨r, hr_le.trans (by omega), ?_⟩
      have hmap_span : Submodule.span ℝ {b i | (i : Fin (finrank ℝ (F (k + 1)))) (_ : (i : ℕ) < r)} =
          (Submodule.span ℝ {bk i | (i : Fin (finrank ℝ (F k))) (_ : (i : ℕ) < r)}).map
            (Sk.subtype.comp eSk.toLinearMap) := by
        rw [Submodule.map_span]
        congr 1
        ext x
        constructor
        · rintro ⟨i, hi_lt, rfl⟩
          have hi_k : (i : ℕ) < finrank ℝ (F k) := lt_of_lt_of_le hi_lt hr_le
          refine ⟨bk ⟨i.1, hi_k⟩, ⟨⟨i.1, hi_k⟩, hi_lt, rfl⟩, ?_⟩
          have heq : (finSumFinEquiv.trans (finCongr hdim)).symm i = Sum.inl ⟨i.1, hi_k⟩ := by
            apply (finSumFinEquiv.trans (finCongr hdim)).injective
            simp
          change (eSk (bk ⟨i.1, hi_k⟩)).1 = b i
          dsimp only [b]
          rw [Basis.reindex_apply, heq]
          simp [b0, bSk, eProd]
        · rintro ⟨_, ⟨i, hi_lt, rfl⟩, rfl⟩
          have hi_next : (i : ℕ) < finrank ℝ (F (k + 1)) := lt_of_lt_of_le hi_lt (hr_le.trans (by omega))
          refine ⟨⟨i.1, hi_next⟩, hi_lt, ?_⟩
          have heq : (finSumFinEquiv.trans (finCongr hdim)).symm ⟨i.1, hi_next⟩ = Sum.inl i := by
            apply (finSumFinEquiv.trans (finCongr hdim)).injective
            apply Fin.ext
            simp
          change b ⟨i.1, hi_next⟩ = (eSk (bk i)).1
          dsimp only [b]
          rw [Basis.reindex_apply, heq]
          simp [b0, bSk, eProd]
      rw [hmap_span, hr_span]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hxFk : x.1 ∈ F k := hFmono hjk hx
        exact ⟨⟨x.1, hxFk⟩, hx, rfl⟩

private lemma exists_flag_adapted_basis
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (invPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (hinv : ∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval x (invPoly i) = (law.inv x) i)
    (hn : Group.IsNilpotent (Affine n)) :
    ∃ b : Basis (Fin (finrank ℝ (coordSpan mulPoly))) ℝ (coordSpan mulPoly),
      IsFlagAdapted mulPoly b := by
  have := coordSpan_finiteDimensional mulPoly
  let W := coordSpan mulPoly
  let F (k : ℕ) : Submodule ℝ W := (canonicalFlag mulPoly k).comap W.subtype
  have hF0 : F 0 = ⊥ := by
    ext x
    change x.1 ∈ (⊥ : Submodule ℝ (MvPolynomial (Fin n) ℝ)) ↔ x = 0
    rw [Submodule.mem_bot, Subtype.ext_iff]
    rfl
  have hFmono : Monotone F := fun _ _ h x hx => canonicalFlag_mono mulPoly h hx
  have hFtop : F (finrank ℝ W) = ⊤ := by
    have htop := canonicalFlag_reaches_top mulPoly invPoly hmul hinv hn
    ext x
    simp only [F, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
    rw [htop]
    exact x.2
  obtain ⟨bF, hbF⟩ := exists_flag_adapted_basis_step F hF0 hFmono (finrank ℝ W)
  let eTop : F (finrank ℝ W) ≃ₗ[ℝ] W := LinearEquiv.ofTop (F (finrank ℝ W)) hFtop
  have hdim : finrank ℝ (F (finrank ℝ W)) = finrank ℝ W := eTop.finrank_eq
  let b : Basis (Fin (finrank ℝ W)) ℝ W := (bF.map eTop).reindex (finCongr hdim)
  refine ⟨b, fun k => ?_⟩
  by_cases hk : k ≤ finrank ℝ W
  · obtain ⟨r, hr_le, hr_span⟩ := hbF k hk
    refine ⟨r, hr_le.trans (le_of_eq hdim), ?_⟩
    have hmap : Submodule.span ℝ {b i | (i : Fin (finrank ℝ W)) (_ : (i : ℕ) < r)} =
        (Submodule.span ℝ {bF i | (i : Fin (finrank ℝ (F (finrank ℝ W)))) (_ : (i : ℕ) < r)}).map
          eTop.toLinearMap := by
      rw [Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨i, hi_lt, rfl⟩
        exact ⟨bF ((finCongr hdim).symm i), ⟨(finCongr hdim).symm i, by simpa using hi_lt, rfl⟩,
          by simp [b]⟩
      · rintro ⟨_, ⟨i, hi_lt, rfl⟩, rfl⟩
        exact ⟨finCongr hdim i, by simpa using hi_lt, by simp [b]⟩
    rw [hmap, hr_span]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hFtop ▸ Submodule.mem_top⟩, hx, rfl⟩
  · refine ⟨finrank ℝ W, le_rfl, ?_⟩
    have hset : {b i | (i : Fin (finrank ℝ W)) (_ : (i : ℕ) < finrank ℝ W)} = Set.range b := by
      ext x; simp
    rw [hset, b.span_eq]
    have hFk_top : F k = ⊤ := eq_top_iff.mpr (hFtop ▸ hFmono (le_of_not_ge hk))
    exact hFk_top.symm

private lemma explicit_embedding_valid
    (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (invPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (hmul : ∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (law.mul x y) i)
    (hinv : ∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval x (invPoly i) = (law.inv x) i)
    (hn : Group.IsNilpotent (Affine n))
    (m : ℕ) (b : Basis (Fin m) ℝ (coordSpan mulPoly))
    (hb : IsFlagAdapted mulPoly b) :
    (∀ x : Fin n → ℝ, IsUnitriangular (matrixMap (explicitEntry mulPoly b) x)) ∧
    matrixMap (explicitEntry mulPoly b) law.one = 1 ∧
    (∀ x y : Fin n → ℝ,
      matrixMap (explicitEntry mulPoly b) (law.mul x y) =
        matrixMap (explicitEntry mulPoly b) x * matrixMap (explicitEntry mulPoly b) y) ∧
    (∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval
        (fun ij : Fin m × Fin m => matrixMap (explicitEntry mulPoly b) x ij.1 ij.2)
        (explicitRecover mulPoly law.one b i) = x i) := by
  classical
  have := coordSpan_finiteDimensional mulPoly
  let W := coordSpan mulPoly
  let ρ := (polyTranslate mulPoly hmul).subrepresentation W (coordSpan_invariant mulPoly hmul)
  let A (x : Affine n) : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrixAlgEquiv b (ρ x)
  have hA (x : Affine n) (i j : Fin m) : A x i j = b.repr (ρ x (b j)) i :=
    LinearMap.toMatrixAlgEquiv_apply b (ρ x) i j
  have hmap_eq : ∀ x : Fin n → ℝ, matrixMap (explicitEntry mulPoly b) x = A x := by
    intro x
    ext i j
    rw [hA (x : Affine n) i j]
    change MvPolynomial.eval x (explicitEntry mulPoly b i j) = b.repr (ρ x (b j)) i
    simp only [explicitEntry, map_sum]
    have hρj : ρ x (b j) = ∑ α ∈ (comulPoly mulPoly (b j).1).support,
        (α.prod fun t e => x t ^ e) •
          (⟨(comulPoly mulPoly (b j).1).coeff α,
            comulPoly_coeff_mem_coordSpan mulPoly hmul (b j).2 α⟩ : W) := by
      apply Subtype.ext
      change evalRight x (comulPoly mulPoly (b j).1) = _
      conv_lhs => rw [(comulPoly mulPoly (b j).1).as_sum, map_sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [evalRight_monomial]
    rw [hρj, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα := comulPoly_coeff_mem_coordSpan mulPoly hmul (b j).2 α
    rw [dif_pos hα, MvPolynomial.eval_monomial, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have htop := canonicalFlag_reaches_top mulPoly invPoly hmul hinv hn
  have htri : ∀ (x : Affine n) (i j : Fin m), j ≤ i → A x i j = if i = j then 1 else 0 := by
    intro x i j hij
    rw [hA]
    have hex_k : ∃ k : ℕ, (b j).1 ∈ canonicalFlag mulPoly k :=
      ⟨finrank ℝ W, htop.symm ▸ (b j).2⟩
    let k := Nat.find hex_k
    have hk_mem : (b j).1 ∈ canonicalFlag mulPoly k := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_mem
      have hb0 : b j = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp hk_mem)
      exact b.ne_zero j hb0
    have hk_min : (b j).1 ∉ canonicalFlag mulPoly (k - 1) :=
      Nat.find_min hex_k (by omega : k - 1 < k)
    obtain ⟨r, hr_le, hr_span⟩ := hb (k - 1)
    have hr_le_j : r ≤ (j : ℕ) := by
      by_contra hlt
      have hj_lt : (j : ℕ) < r := by omega
      have hbj_span : b j ∈ Submodule.span ℝ {b t | (t : Fin m) (_ : (t : ℕ) < r)} :=
        Submodule.subset_span ⟨j, hj_lt, rfl⟩
      rw [hr_span] at hbj_span
      exact hk_min hbj_span
    have hdiff_mem : ρ x (b j) - b j ∈ (canonicalFlag mulPoly (k - 1)).comap W.subtype := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, mem_canonicalFlag_succ_iff mulPoly hmul] at hk_mem
      exact hk_mem.2 x
    rw [← hr_span] at hdiff_mem
    have hdiff_i : b.repr (ρ x (b j) - b j) i = 0 := by
      refine Submodule.span_induction
        (p := fun w _ => b.repr w i = 0) ?_ ?_ ?_ ?_ hdiff_mem
      · rintro _ ⟨t, ht_lt, rfl⟩
        rw [Basis.repr_self, Finsupp.single_apply, if_neg]
        intro hti
        have : (t : ℕ) = (i : ℕ) := congrArg Fin.val hti
        have : (j : ℕ) ≤ (i : ℕ) := hij
        omega
      · simp
      · intro u v _ _ hu hv; rw [map_add, Finsupp.add_apply, hu, hv, add_zero]
      · intro c u _ hu; rw [map_smul, Finsupp.smul_apply, hu, smul_zero]
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at hdiff_i
    rw [hdiff_i, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hmap_eq x]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change j < i at hij
      rw [htri x i j (le_of_lt hij), if_neg (ne_of_gt hij)]
    · rw [htri x i i le_rfl, if_pos rfl]
  · exact (hmap_eq law.one).trans (by change A (1 : Affine n) = 1; simp [A])
  · intro x y
    exact (hmap_eq (law.mul x y)).trans (by
      rw [hmap_eq x, hmap_eq y]
      let x' : Affine n := x
      let y' : Affine n := y
      change (LinearMap.toMatrixAlgEquiv b) (ρ (x' * y')) =
        (LinearMap.toMatrixAlgEquiv b) (ρ x') * (LinearMap.toMatrixAlgEquiv b) (ρ y')
      rw [map_mul, map_mul])
  · intro x i
    have hi : MvPolynomial.X i ∈ coordSpan mulPoly := X_mem_coordSpan mulPoly hmul i
    simp only [explicitRecover, dif_pos hi, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hmap_eq (x : Affine n)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    let l : W →ₗ[ℝ] ℝ := (MvPolynomial.aeval (1 : Affine n)).toLinearMap.comp W.subtype
    let vi : W := ⟨MvPolynomial.X i, hi⟩
    have hv : l (ρ (x : Affine n) vi) = x i := by
      let x' : Affine n := x
      have h1 := eval_comulPoly mulPoly hmul (MvPolynomial.X i) x' (1 : Affine n)
      rw [one_mul] at h1
      exact h1.trans (MvPolynomial.eval_X _)
    rw [← hv]
    conv_rhs => rw [← b.sum_repr vi]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← b.sum_repr (ρ (x : Affine n) (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA (x : Affine n) k j]
    change MvPolynomial.eval (1 : Affine n) (b k).1 * b.repr vi j * b.repr (ρ (x : Affine n) (b j)) k =
      b.repr vi j * (b.repr (ρ (x : Affine n) (b j)) k * MvPolynomial.eval (1 : Affine n) (b k).1)
    ring

end ExplicitConstruction

end OMA.Aux_mo_477448_c2

theorem OMA.solution : type_of% @OMA.S_mo_477448_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n groupLaw hp hn
    let : Group (OMA.Aux_mo_477448_c2.Affine n) := groupLaw
    obtain ⟨mulPoly, invPoly, hmul, hinv⟩ := hp
    have := OMA.Aux_mo_477448_c2.coordSpan_finiteDimensional mulPoly
    have hm := OMA.Aux_mo_477448_c2.coordSpan_finrank_pos mulPoly
    obtain ⟨b, hb⟩ := OMA.Aux_mo_477448_c2.exists_flag_adapted_basis mulPoly invPoly hmul hinv hn
    have hvalid := OMA.Aux_mo_477448_c2.explicit_embedding_valid mulPoly invPoly hmul hinv hn _ b hb
    exact ⟨Module.finrank ℝ (OMA.S_mo_477448_c2.coordSpan mulPoly), hm,
      OMA.S_mo_477448_c2.explicitEntry mulPoly b,
      OMA.S_mo_477448_c2.explicitRecover mulPoly groupLaw.one b, hvalid⟩
  · intro n groupLaw mulPoly invPoly hmul hinv hn
    let : Group (OMA.Aux_mo_477448_c2.Affine n) := groupLaw
    exact ⟨OMA.Aux_mo_477448_c2.coordSpan_finiteDimensional mulPoly,
      OMA.Aux_mo_477448_c2.coordSpan_finrank_pos mulPoly,
      OMA.Aux_mo_477448_c2.canonicalFlag_reaches_top mulPoly invPoly hmul hinv hn,
      OMA.Aux_mo_477448_c2.exists_flag_adapted_basis mulPoly invPoly hmul hinv hn,
      fun m b hb =>
        OMA.Aux_mo_477448_c2.explicit_embedding_valid mulPoly invPoly hmul hinv hn m b hb⟩
