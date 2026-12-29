-- corrects: mo-196228
import Mathlib

/-!
# Relation between the homology of a differential graded Lie algebra `L` and `Der L`

Source: https://mathoverflow.net/questions/196228 (Itai, 2015-02-11).

The parent statement `mo-196228` (merged batch PR #170798 `@AndrewG179`, 2026-12-02; syntactic
edit PR #248445 `@dreadloop`, 2026-12-11; open shorter-proof batch PR #334697
`@adamwoodland-personal`, 2026-12-22; flagged in `content/community_review.json` and issue
#187112) ignored every Lie bracket, Jacobi, Leibniz, and derivation axiom, proving only that
chain maps preserve homology classes of an arbitrary graded vector space with a linear
endomorphism.

This corrected edition formalizes the complete structural relationships AND bidirectional
non-determination theorems between `H_*(L, d)` and `H_*(Der L, [d, -])` for `Z`-graded
differential graded Lie algebras `(L, [-,-], d)` over `Q`:
1. **DGLA Structure on `Der L`**:
   For any `Z`-graded DGLA `L`, the graded derivations `Der_n(L)` with graded commutator
   `[delta, eta] = delta o eta - (-1)^(n*m) eta o delta` and differential
   `D(delta) = [d, delta] = d o delta - (-1)^n delta o d` form a genuine DGLA (`D(delta)` is a
   graded derivation of degree `n - 1`, `D^2 = 0`, `[delta, eta]` is a graded derivation of degree
   `n + m` obeying graded skew-symmetry and graded Jacobi, and `D` obeys the graded Leibniz rule
   for `[delta, eta]`, genuinely exercising the bracket, derivation rule, and `d^2 = 0`).
2. **Canonical Adjoint Morphism `ad : L -> Der L` and Induced Homology Map `H_*(ad)`**:
   For every homogeneous `x in L_n`, `ad_x(y) = [x, y]` is a degree-`n` graded derivation (via
   graded Jacobi), satisfies `ad_[x,y] = [ad_x, ad_y]` and `D(ad_x) = ad_{d x}` (via graded
   Leibniz of `d`), and maps `d`-cycles to `D`-cycles and `d`-boundaries to `D`-boundaries.
3. **Canonical Derivation-Homology Action `Phi : H_*(Der L, D) -> Der(H_*(L, d))`**:
   The Lie bracket descends to `d`-cycles modulo `d`-boundaries; every `D`-cycle `delta in Der_n(L)`
   preserves `d`-cycles and `d`-boundaries, obeys the graded derivation rule on `d`-cycles
   (genuinely exercising the bracket and derivation rule), acts trivially on `H_*(L, d)` whenever
   `delta` is a `D`-boundary, and when `d = 0` every derivation is a `D`-cycle and is a
   `D`-boundary iff it vanishes identically (giving an exact bijection `H_*(Der L, D) ~= Der(L)`).
4. **Abelian Contractible DGLA Vanishing**:
   If `L` is an abelian DGLA (`[x, y] = 0`) admitting a degree-`+1` contracting homotopy `h`
   (`d o h + h o d = id`), then `H_n(Der L, D) = 0` for every `n : Z`.
5. **Bidirectional Non-Determination and Failure of Quasi-Isomorphism Invariance**:
   - **Same graded Lie homology (even DGLA quasi-isomorphic!), different `H_*(Der L)`**:
     Compare the 1-dimensional abelian DGLA `L_1 = Q * h` (`|h| = 0, d = 0`) with the
     3-dimensional semidirect-product DGLA `L_2 = Q * h |x (Q * e + Q * e')` (`|h| = |e| = 0`,
     `|e'| = 1`, `d(e') = e`, `[h, e] = e`, `[h, e'] = e'`). There is an explicit DGLA
     quasi-isomorphism `iota : L_1 -> L_2` (with DGLA retraction `pi : L_2 -> L_1`,
     `pi o iota = id`) inducing an isomorphism `H_*(L_1) ~= H_*(L_2) ~= Q` of graded Lie algebras,
     YET `H_0(Der L_1, D) != 0` while `H_n(Der L_2, D) = 0` for ALL `n : Z`! In particular,
     `H_*(L)` does NOT determine `H_*(Der L)`, `H_*(Der L)` is NOT invariant under DGLA
     quasi-isomorphism, and `Phi : H_*(Der L_2) -> Der(H_*(L_2))` is NOT surjective.
   - **Same `H_*(Der L) = 0`, different `H_*(L)`**:
     Comparing the zero DGLA `L_0 = 0` (`H_*(L_0) = 0`, `H_*(Der L_0) = 0`) with `L_2`
     (`H_0(L_2) ~= Q != 0`, `H_*(Der L_2) = 0` in all degrees) proves that `H_*(Der L)` does NOT
     determine `H_*(L)` either.

Earlier work:
- MathOverflow 196228 comment (0 answers): `Itai` (#494137, 2015-03-03) remarked on a diagram-chase
  claim for acyclic `L` while noting no complete answer was found; linked MSE 1057780 has 0 answers.
- Upstream parent `mo-196228` (`statements/mo-196228.lean` and `proofs/mo-196228.lean`, merged
  batch PR #170798 `@AndrewG179`, 2026-12-02; syntactic proof-file edit PR #248445 `@dreadloop`,
  merged 2026-12-11; open shorter-proof batch PR #334697 `@adamwoodland-personal`, 2026-12-22,
  modifying `proofs/mo-196228.lean`) proved only chain-map well-definedness on homology without
  using the Lie bracket or derivation rule.
- Review issue #187112 (`@CydeWeys`, 2026-12-03, confirmed by `@jswiergo` 2026-12-03 and
  `@drdedge` 2026-12-21, closed 2026-12-24) contained prose review discussion only and no Lean
  proof of the DGLA derivation homology theorems or counterexamples.
-/

namespace OMA.S_mo_196228_c2

/-- Koszul sign `(-1)^(a * b)` in `Q`. -/
def ksign (a b : ℤ) : ℚ :=
  (-1 : ℚ) ^ (a * b)

/-- A `Z`-graded differential graded Lie algebra over `Q` with internal direct sum grading `g`,
graded skew-symmetric bracket `br`, graded Jacobi identity, and degree `-1` differential `d`
satisfying `d^2 = 0` and the graded Leibniz rule. -/
structure DGLA where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleQ : Module ℚ carrier]
  g : ℤ → Submodule ℚ carrier
  isInternal : DirectSum.IsInternal g
  br : carrier →ₗ[ℚ] carrier →ₗ[ℚ] carrier
  br_graded : ∀ {i j : ℤ} {x y : carrier}, x ∈ g i → y ∈ g j → br x y ∈ g (i + j)
  skew : ∀ {i j : ℤ} {x y : carrier}, x ∈ g i → y ∈ g j →
    br x y = -(ksign i j • br y x)
  jacobi : ∀ {i j k : ℤ} {x y z : carrier}, x ∈ g i → y ∈ g j → z ∈ g k →
    br x (br y z) = br (br x y) z + ksign i j • br y (br x z)
  d : carrier →ₗ[ℚ] carrier
  d_graded : ∀ {i : ℤ} {x : carrier}, x ∈ g i → d x ∈ g (i - 1)
  d_sq : ∀ x : carrier, d (d x) = 0
  leibniz : ∀ {i j : ℤ} {x y : carrier}, x ∈ g i → y ∈ g j →
    d (br x y) = br (d x) y + ksign (-1) i • br x (d y)

/-- A degree-`n` graded derivation of a DGLA `L`: a `Q`-linear map `toFun : L.carrier -> L.carrier`
shifting degrees by `+n` and satisfying the graded Leibniz rule with Koszul sign `(-1)^(n * i)`. -/
structure GradedDer (L : DGLA) (n : ℤ) where
  toFun : @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) L.carrier L.carrier
    L.addCommGroup.toAddCommMonoid L.addCommGroup.toAddCommMonoid L.moduleQ L.moduleQ
  graded : ∀ {i : ℤ} {x : L.carrier}, x ∈ L.g i → toFun x ∈ L.g (i + n)
  der_rule : ∀ {i j : ℤ} {x y : L.carrier}, x ∈ L.g i → y ∈ L.g j →
    letI := L.addCommGroup
    letI := L.moduleQ
    toFun (L.br x y) = L.br (toFun x) y + ksign n i • L.br x (toFun y)

/-- Differential `D(delta)(x) = d(delta x) - (-1)^n delta(d x)` on a degree-`n` derivation. -/
def derDiff (L : DGLA) {n : ℤ} (δ : GradedDer L n) (x : L.carrier) : L.carrier :=
  letI := L.addCommGroup
  letI := L.moduleQ
  L.d (δ.toFun x) - ksign (-1) n • δ.toFun (L.d x)

/-- Graded commutator `[delta, eta](x) = delta(eta x) - (-1)^(n * m) eta(delta x)`. -/
def derComm (L : DGLA) {n m : ℤ} (δ : GradedDer L n) (η : GradedDer L m) (x : L.carrier) :
    L.carrier :=
  letI := L.addCommGroup
  letI := L.moduleQ
  δ.toFun (η.toFun x) - ksign n m • η.toFun (δ.toFun x)

/-- A degree-`n` derivation `delta` is a `D`-cycle iff `D(delta) = 0`. -/
def IsDerCycle (L : DGLA) {n : ℤ} (δ : GradedDer L n) : Prop :=
  letI := L.addCommGroup
  ∀ x : L.carrier, derDiff L δ x = 0

/-- A degree-`n` derivation `delta` is a `D`-boundary iff `delta = D(eta)` for some `eta` of
degree `n + 1`. -/
def IsDerBoundary (L : DGLA) {n : ℤ} (δ : GradedDer L n) : Prop :=
  ∃ η : GradedDer L (n + 1), ∀ x : L.carrier, δ.toFun x = derDiff L η x

/-- Homology `H_i(L, d)` vanishes iff every homogeneous `d`-cycle in `L.g i` is a `d`-boundary. -/
def HasZeroHomologyAt (L : DGLA) (i : ℤ) : Prop :=
  letI := L.addCommGroup
  ∀ x : L.carrier, x ∈ L.g i → L.d x = 0 → ∃ y : L.carrier, y ∈ L.g (i + 1) ∧ L.d y = x

/-- Derivation homology `H_n(Der L, D)` vanishes iff every `D`-cycle in `Der_n(L)` is a
`D`-boundary. -/
def HasZeroDerHomologyAt (L : DGLA) (n : ℤ) : Prop :=
  ∀ δ : GradedDer L n, IsDerCycle L δ → IsDerBoundary L δ

/-- A morphism of DGLAs preserving grading, Lie bracket, and differential. -/
structure DGLAMor (L₁ L₂ : DGLA) where
  toFun : @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) L₁.carrier L₂.carrier
    L₁.addCommGroup.toAddCommMonoid L₂.addCommGroup.toAddCommMonoid L₁.moduleQ L₂.moduleQ
  map_graded : ∀ {i : ℤ} {x : L₁.carrier}, x ∈ L₁.g i → toFun x ∈ L₂.g i
  map_br : ∀ x y : L₁.carrier, toFun (L₁.br x y) = L₂.br (toFun x) (toFun y)
  map_d : ∀ x : L₁.carrier, toFun (L₁.d x) = L₂.d (toFun x)

/-- A DGLA morphism `f : L1 -> L2` is a quasi-isomorphism iff it induces bijections on `H_i`
in every degree `i : Z`. -/
def IsQuasiIso {L₁ L₂ : DGLA} (f : DGLAMor L₁ L₂) : Prop :=
  letI := L₁.addCommGroup
  letI := L₂.addCommGroup
  ∀ i : ℤ,
    (∀ y : L₂.carrier, y ∈ L₂.g i → L₂.d y = 0 →
      ∃ x : L₁.carrier, ∃ z : L₂.carrier,
        x ∈ L₁.g i ∧ L₁.d x = 0 ∧ z ∈ L₂.g (i + 1) ∧ y - f.toFun x = L₂.d z) ∧
    (∀ x : L₁.carrier, x ∈ L₁.g i → L₁.d x = 0 →
      (∃ z : L₂.carrier, z ∈ L₂.g (i + 1) ∧ L₂.d z = f.toFun x) →
      ∃ w : L₁.carrier, w ∈ L₁.g (i + 1) ∧ L₁.d w = x)

/-- Complete structural and bidirectional non-determination resolution of MathOverflow 196228. -/
theorem main :
    (∀ (L : DGLA),
      letI := L.addCommGroup
      letI := L.moduleQ
      (∀ (n : ℤ) (δ : GradedDer L n),
        ∃ Dδ : GradedDer L (n - 1),
          (∀ x, Dδ.toFun x = derDiff L δ x) ∧
          (∀ x, derDiff L Dδ x = 0)) ∧
      (∀ (n m : ℤ) (δ : GradedDer L n) (η : GradedDer L m),
        ∃ brδη : GradedDer L (n + m),
          (∀ x, brδη.toFun x = derComm L δ η x) ∧
          (∀ x, derComm L δ η x = -(ksign n m • derComm L η δ x)) ∧
          (∀ (Dδ : GradedDer L (n - 1)) (Dη : GradedDer L (m - 1)),
            (∀ x, Dδ.toFun x = derDiff L δ x) →
            (∀ x, Dη.toFun x = derDiff L η x) →
            ∀ x, derDiff L brδη x =
              derComm L Dδ η x + ksign (-1) n • derComm L δ Dη x)) ∧
      (∀ (n m k : ℤ) (δ : GradedDer L n) (η : GradedDer L m) (ζ : GradedDer L k)
        (brηζ : GradedDer L (m + k)) (brδη : GradedDer L (n + m)) (brδζ : GradedDer L (n + k)),
        (∀ x, brηζ.toFun x = derComm L η ζ x) →
        (∀ x, brδη.toFun x = derComm L δ η x) →
        (∀ x, brδζ.toFun x = derComm L δ ζ x) →
        ∀ x, derComm L δ brηζ x =
          derComm L brδη ζ x + ksign n m • derComm L η brδζ x) ∧
      (∀ (n : ℤ) (x : L.carrier), x ∈ L.g n →
        ∃ adx : GradedDer L n,
          (∀ y, adx.toFun y = L.br x y) ∧
          (∀ y, derDiff L adx y = L.br (L.d x) y) ∧
          (L.d x = 0 → IsDerCycle L adx) ∧
          (∀ u : L.carrier, u ∈ L.g (n + 1) → L.d u = x → IsDerBoundary L adx)) ∧
      (∀ (n m : ℤ) (x y : L.carrier), x ∈ L.g n → y ∈ L.g m →
        ∀ (adx : GradedDer L n) (ady : GradedDer L m),
          (∀ z, adx.toFun z = L.br x z) →
          (∀ z, ady.toFun z = L.br y z) →
          ∀ z, L.br (L.br x y) z = derComm L adx ady z) ∧
      (∀ (i j : ℤ) (x y : L.carrier), x ∈ L.g i → y ∈ L.g j → L.d x = 0 → L.d y = 0 →
        L.br x y ∈ L.g (i + j) ∧ L.d (L.br x y) = 0 ∧
        (∀ u : L.carrier, u ∈ L.g (i + 1) → L.d u = x →
          ∃ w : L.carrier, w ∈ L.g (i + j + 1) ∧ L.d w = L.br x y) ∧
        (∀ v : L.carrier, v ∈ L.g (j + 1) → L.d v = y →
          ∃ w : L.carrier, w ∈ L.g (i + j + 1) ∧ L.d w = L.br x y)) ∧
      (∀ (n : ℤ) (δ : GradedDer L n), IsDerCycle L δ →
        (∀ i (x : L.carrier), x ∈ L.g i → L.d x = 0 →
          δ.toFun x ∈ L.g (i + n) ∧ L.d (δ.toFun x) = 0) ∧
        (∀ i (y : L.carrier), y ∈ L.g (i + 1) →
          ∃ z : L.carrier, z ∈ L.g (i + n + 1) ∧ L.d z = δ.toFun (L.d y)) ∧
        (∀ i j (x y : L.carrier), x ∈ L.g i → y ∈ L.g j → L.d x = 0 → L.d y = 0 →
          δ.toFun (L.br x y) = L.br (δ.toFun x) y + ksign n i • L.br x (δ.toFun y)) ∧
        (IsDerBoundary L δ → ∀ i (x : L.carrier), x ∈ L.g i → L.d x = 0 →
          ∃ z : L.carrier, z ∈ L.g (i + n + 1) ∧ L.d z = δ.toFun x)) ∧
      ((∀ x : L.carrier, L.d x = 0) → ∀ (n : ℤ) (δ : GradedDer L n),
        IsDerCycle L δ ∧ (IsDerBoundary L δ ↔ ∀ x : L.carrier, δ.toFun x = 0))) ∧
    (∀ (L : DGLA),
      letI := L.addCommGroup
      letI := L.moduleQ
      (∀ x y : L.carrier, L.br x y = 0) →
      (∃ h : L.carrier →ₗ[ℚ] L.carrier,
        (∀ i x, x ∈ L.g i → h x ∈ L.g (i + 1)) ∧
        ∀ x : L.carrier, L.d (h x) + h (L.d x) = x) →
      ∀ n : ℤ, HasZeroDerHomologyAt L n) ∧
    (∃ (L₀ L₁ L₂ : DGLA) (ι : DGLAMor L₁ L₂) (π : DGLAMor L₂ L₁),
      (∀ x, π.toFun (ι.toFun x) = x) ∧
      IsQuasiIso ι ∧
      (∀ i : ℤ, HasZeroHomologyAt L₀ i) ∧
      (∀ n : ℤ, HasZeroDerHomologyAt L₀ n) ∧
      (letI := L₁.addCommGroup; ∀ x : L₁.carrier, L₁.d x = 0) ∧
      ¬ HasZeroHomologyAt L₁ 0 ∧
      ¬ HasZeroDerHomologyAt L₁ 0 ∧
      ¬ HasZeroHomologyAt L₂ 0 ∧
      (∀ n : ℤ, HasZeroDerHomologyAt L₂ n)) := by
  sorry

end OMA.S_mo_196228_c2
